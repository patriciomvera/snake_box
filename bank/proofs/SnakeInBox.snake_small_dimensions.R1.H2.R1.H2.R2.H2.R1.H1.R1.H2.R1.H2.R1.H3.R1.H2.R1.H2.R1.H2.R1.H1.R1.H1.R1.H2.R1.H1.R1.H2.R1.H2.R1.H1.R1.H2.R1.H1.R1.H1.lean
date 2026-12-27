import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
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
namespace Replay.Compact

def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)

def revLow : Nat → Nat → Nat → Nat
 | 0,_,acc => acc
 | n+1,v,acc => revLow n (v/2) (2*acc+v%2)
def heapKey (i : Nat) : Nat := 2^(i.log2) + revLow (i.log2) i 0

def runHeap : Nat → Replay.Store → Nat → Nat → Replay.Store
 | 0,s,_,_ => s
 | n+1,s,i,c =>
   let w := word i c
   let a := Replay.get s (heapKey (w%32768))
   let b := Replay.get s (heapKey ((w/32768)%32768))
   runHeap n (Replay.put 15 s (heapKey i) (Replay.combine a b)) (i+1) (tailCode c)

theorem runHeap_sound {f : Nat → Bool} (n : Nat) {s : Replay.Store} (h : Replay.Good f s) (i c : Nat) :
    Replay.Good f (runHeap n s i c) := by
  induction n generalizing s i c with
  | zero => exact h
  | succ n ih => exact ih (Replay.insert 15 h (heapKey i) (Replay.sound (h _) (h _))) _ _

def run (s : Replay.Store) (i c n k : Nat) : Nat := Replay.get (runHeap n s i c) (heapKey k)
theorem run_sound (f : Nat → Bool) (s : Replay.Store) (i c n k : Nat) (h : Replay.Claims f s) :
    Replay.Sat f (run s i c n k) :=
  (runHeap_sound n (Replay.init h) i c) (heapKey k)
end Replay.Compact

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


namespace CertH5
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
end CertH5
namespace Q7.OrbitH5
open Wedge
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat + (adjacent 60 z).toNat
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def allowance : Nat := 1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) +
      (l.filter w.contains).countP (adjacent 60) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 12 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      rcases Bool.eq_false_or_eq_true (adjacent 60 z) with e|e <;>

      simp only [a,b,c,e,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 5 w d)
    (sub : [0, 12, 48, 60] ⊆ d) (b : Bool) : PoolCut w b := by
  have nine : missing w (columns true) ≤ 9 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 17 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0, 12, 48, 60]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 12 (by decide)
  have h2 := bound 48 (by decide)
  have h3 := bound 60 (by decide)

  unfold PoolCut
  omega
end Q7.OrbitH5

namespace CertH5
open Wedge Q7.OrbitH5
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 12, 31, 48, 60]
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

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (f (endpoint x s) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x s i, x < 64 → s < 2 → i < 6 → f (endpoint x s) = true → f (digit x s i) = true
  conflict : ∀ k, k < 12 → f (257+2*k) = true → f (258+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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

namespace Model
variable {f : Assignment} (m : Model f)
include m
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| pos (endpoint x s) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with b|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
theorem bitC (x s i : Nat) (h : x < 64 ∧ s < 2 ∧ i < 6) : Valid f (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : f (endpoint x s)
  · exact right (posOk (m.bit x s i h.1 h.2.1 h.2.2 a))
  exact left (negOk a)
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : f (257+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end CertH5
open Wedge
namespace Q7.OrbitH5
open Wedge CertH5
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
structure Physical (t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t ports
  ne : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {t : List Nat}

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
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))

  have a : i.val+1=j.val ∨ j.val+1=i.val := (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩)
  apply (h.sh.ports _).mpr
  rcases a with a|a
  · exact ⟨i,j,a,rfl,eq.symm,dif⟩
  · exact ⟨j,i,a,eq.symm,rfl,Ne.symm dif⟩


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by
  unfold layer; exact if_neg (Ne.symm h.ne)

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
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 1000000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 1000000 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 1000000 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    assign p (endpoint x s) = true ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li]; simpa [layer,endCol] using ci))
  by_cases hi : i = 51
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li,h.endLayer]; simpa [endCol] using ci))
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := Wedge.close h.ord eq
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertH5.near at edge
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

set_option maxHeartbeats 1000000 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad t x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 1000000 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut t b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : t.contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly t x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad t) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.OrbitH5

namespace CertH5.Sinz
open Wedge Q7.OrbitH5 CertH5
def badCols : List Nat := [3, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 39, 40, 43, 45, 46, 51, 53, 54, 57, 58]
def kCap : Nat := 5
def holeVar (i : Nat) : Nat := 281 + i
def sVar (i j : Nat) : Nat := 303 + 5 * i + j
def multE1 (z : Nat) : Nat := (adjacent 31 z).toNat

theorem chargeE1 (w l : List Nat) :
    l.countP (fun z => decide (0 < multE1 z)) +
    l.countP (fun z => !w.contains z && decide (multE1 z = 0)) ≤
      missing w l + (l.filter w.contains).countP (adjacent 31) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,multE1,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 31 z) with a|a <;>
      simp only [a,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

theorem badCols_bound {p : Path} {w d} (h : Sheet p 5 w d) (hp0 : 31 ∈ d) :
    badCols.countP (fun x => !w.contains x) ≤ kCap := by
  have nine : missing w (columns false) ≤ 9 := by
    have a := (h.capacity.2 false).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns; rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := chargeE1 w (columns false)
  have cov : (columns false).countP (fun z => decide (0 < multE1 z)) = 6 := by decide +kernel
  have deg : ((columns false).filter w.contains).countP (adjacent 31) ≤ 2 :=
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
  have sub : badCols.filter (fun x => !w.contains x) ⊆
      (columns false).filter (fun z => !w.contains z && decide (multE1 z = 0)) := by
    intro x hx
    simp only [List.mem_filter, Bool.and_eq_true] at hx ⊢
    have hm : x ∈ columns false ∧ multE1 x = 0 := by
      have : ∀ y ∈ badCols, y ∈ columns false ∧ multE1 y = 0 := by decide
      exact this x hx.1
    exact ⟨hm.1, hx.2, decide_eq_true hm.2⟩
  have nd : (badCols.filter (fun x => !w.contains x)).Nodup :=
    (show badCols.Nodup by decide).sublist List.filter_sublist
  have le1 := List.Nodup.length_le_of_subset nd sub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at le1
  unfold kCap; omega

def prefCount (w : List Nat) (i : Nat) : Nat :=
  (badCols.take (i + 1)).countP (fun x => !w.contains x)

theorem prefCount_succ (w : List Nat) (i : Nat) (hi : i + 1 < badCols.length) :
    prefCount w (i + 1) = prefCount w i + (if !w.contains (badCols.getD (i + 1) 0) then 1 else 0) := by
  unfold prefCount
  rw [List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  have hg : badCols.getD (i + 1) 0 = badCols[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

noncomputable def extAssign (p : Path) (w : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n
  else if n < 303 then !w.contains (badCols.getD (n - 281) 0)
  else decide (((n - 303) % 5) + 1 ≤ prefCount w ((n - 303) / 5))

theorem ext_hole (p : Path) (w : List Nat) (i : Nat) (hi : i < 22) :
    extAssign p w (holeVar i) = !w.contains (badCols.getD i 0) := by
  unfold extAssign holeVar; rw [if_neg (by omega), if_pos (by omega), show 281 + i - 281 = i by omega]

theorem ext_s (p : Path) (w : List Nat) (i j : Nat) (hj : j < 5) :
    extAssign p w (sVar i j) = decide (j + 1 ≤ prefCount w i) := by
  unfold extAssign sVar
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (303 + 5 * i + j - 303) % 5 = j := by omega
  have h2 : (303 + 5 * i + j - 303) / 5 = i := by omega
  rw [h1, h2]

structure SinzModel (p : Path) (w : List Nat) : Prop where
  ph : Physical w p
  bound : badCols.countP (fun x => !w.contains x) ≤ kCap

namespace SinzModel
variable {p : Path} {w : List Nat} (sz : SinzModel p w)
include sz

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
  refine ⟨k, tk, ?_⟩
  unfold extAssign; rw [if_pos (by omega)]; exact ek

theorem holeEC (i : Nat) (hi : i < 22) :
    Valid (extAssign p w) (pos (slot (badCols.getD i 0) 0) ||| pos (slot (badCols.getD i 0) 1) ||| pos (holeVar i)) := by
  by_cases hw : w.contains (badCols.getD i 0) = true
  · have hlt : badCols.getD i 0 < 64 := by
      have : ∀ idx < 22, badCols.getD idx 0 < 64 := by decide
      exact this i hi
    have hpr : present (assign p) (badCols.getD i 0) :=
      (sz.ph.present_iff hlt).mpr (List.contains_iff_mem.mp hw)
    rcases hpr with h0 | h1
    · apply left; apply left; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h0
    · apply left; apply right; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h1
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply posOk; rw [ext_s p w i 0 (by decide)]
    have hs := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hs
    simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scPropC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ j < 5) :
    Valid (extAssign p w) (neg (sVar (i - 1) j) ||| pos (sVar i j)) := by
  by_cases hs : j + 1 ≤ prefCount w (i - 1)
  · apply right; apply posOk; rw [ext_s p w i j h.2.2]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    simp; omega
  · apply left; apply negOk; rw [ext_s p w (i - 1) j h.2.2]; simp [hs]

theorem scIncC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ 1 ≤ j ∧ j < 5) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) (j - 1)) ||| pos (sVar i j)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · by_cases hs : j ≤ prefCount w (i - 1)
    · apply right; apply posOk; rw [ext_s p w i j h.2.2.2]
      have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
      rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
      simp; omega
    · apply left; apply right; apply negOk; rw [ext_s p w (i - 1) (j - 1) (by omega)]
      rw [show j - 1 + 1 = j by omega]; simp [hs]
  · apply left; apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scCapC (i : Nat) (hi : 1 ≤ i ∧ i < 22) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) 4)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Format
theorem layer0_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 0 ↔ (s i == s 0) = true := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
theorem layer1_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 1 ↔ (s i == s 0) = false := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
end C5Format

namespace C5SharedInput
def rootMap (g : Nat → Nat) : Replay.Store → Replay.Store
  | .tip i => .tip (g i)
  | .fork l r => .fork (rootMap g l) (rootMap g r)

theorem rootMap_claims {f : Nat → Bool} {bank : Replay.Store}
    (h : Replay.Good f bank) (s : Replay.Store) :
    Replay.Claims f (rootMap (Replay.get bank) s) := by
  induction s with
  | tip i => exact h i
  | fork a b ha hb => exact ⟨ha, hb⟩

def unpackIndex : Nat → Nat → Replay.Store × Nat
  | 0, _ => (.tip 0, 0)
  | d+1, x =>
    if x % 2 = 0 then (.tip ((x >>> 1) &&& 32767), x >>> 16)
    else
      let a := unpackIndex d (x >>> 1)
      let b := unpackIndex d a.2
      (.fork a.1 b.1, b.2)
end C5SharedInput


namespace Packed32Bank.R0

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(47,true,true),(35,false,true),(31,true,true),(35,true,false),(42,false,true),(3,false,false),(27,false,false),(41,false,true),(41,true,false),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(47,true,false),(35,false,true),(31,true,true),(35,true,false),(42,false,true),(3,false,false),(27,false,false),(41,false,true),(41,true,false),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R0


namespace Packed32Bank.R1

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,false,true),(47,true,true),(35,false,true),(31,true,true),(35,true,false),(42,false,true),(3,false,false),(27,false,false),(41,false,true),(41,true,false),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,false,false),(47,true,true),(35,false,true),(31,true,true),(35,true,false),(42,false,true),(3,false,false),(27,false,false),(41,false,true),(41,true,false),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R1


namespace Packed32Bank.R2

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(51,false,true),(31,false,true),(47,true,true),(35,false,true),(31,true,true),(35,true,false),(42,false,true),(3,false,false),(27,false,false),(41,false,true),(41,true,false),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(51,false,false),(31,false,true),(47,true,true),(35,false,true),(31,true,true),(35,true,false),(42,false,true),(3,false,false),(27,false,false),(41,false,true),(41,true,false),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R2

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 4496351235) (leaf 1275158531))) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 37935634358277))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 22541666164741) (leaf 79791760533807327459983364))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 1138699) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 1155085)))) (.fork (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 119691183188135269071143044) (leaf 1171471))) (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647))))) (.fork (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 114910844559503) (.fork (leaf 114910844559501) (leaf 120899075936032527735685256))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 29139004465157)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711))) (.fork (leaf 118209782145159) (.fork (leaf 1253401) (leaf 48929945346069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 48929945329673)) (.fork (leaf 48932092846101) (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 2080595979) (leaf 3959644179))) (.fork (leaf 6107127827) (.fork (leaf 6107127819) (leaf 6107389979)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 12550643867) (.fork (leaf 12550660251) (leaf 12550627467)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))) (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 88521357615247)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005875298439) (leaf 127550160291368085293949090)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 1384489))) (.fork (leaf 57727112241189) (.fork (leaf 26940786663433) (leaf 26940786647049)))))) (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 1417261) (leaf 24741897609229))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 61026049810447)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122137102) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827)))))) (.fork (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412517)) (.fork (leaf 64325524299813) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 65424767508519) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 30239992635415))) (.fork (leaf 65424633258023) (.fork (leaf 34638307581975) (leaf 65425170161703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 135801968418983))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575921) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 1630279))) (.fork (leaf 56630687948871) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 114912455614661) (.fork (leaf 128107132035271) (leaf 128107132035269)))) (.fork (.fork (leaf 128107668971721) (.fork (leaf 137825513366366805143617672) (leaf 99740291233316286277107722))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132458688525)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306960629901)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 52232238784583) (.fork (leaf 61029271347279) (leaf 52232104534087))))) (.fork (.fork (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61029271330831))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382))) (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 132505178579145)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 134705007206611)))) (.fork (.fork (leaf 121510330785941) (.fork (leaf 134704470319301) (leaf 134704738771093))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 65426915254295) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 135804653068499) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526963769369)))) (.fork (.fork (leaf 103972048106303450790821912) (.fork (leaf 119311441764553) (leaf 119311441764505))) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903761928345))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 139103053717661)))) (.fork (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))))) (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 1843297)))) (.fork (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 53332690018337))) (.fork (leaf 53332555800609) (.fork (leaf 53332287299617) (leaf 106390194929471084095537184)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 7718363235) (.fork (leaf 7718396003) (leaf 7181459523))))) (.fork (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15772475619)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 64328208785445) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681061)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526567))) (.fork (leaf 135805190037671) (.fork (leaf 1908841) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 66527500738601) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744))) (.fork (leaf 108807751488355205353373736) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 128108608430249) (leaf 132506789388489))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 128108474212521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803273) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216616) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 68726792429613)))) (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988))) (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091565) (leaf 132507057627309)))))) (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 148706731317236538923385004)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 61029808201775) (leaf 69826438094895))) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198))) (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 141303419363565)))) (.fork (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 141303419314385))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 1990771) (leaf 67627817787491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162423)))) (.fork (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672215) (.fork (leaf 136905775440087) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 66528440393833)))) (.fork (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528306077785))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615723) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003))))) (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))))) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245))) (.fork (leaf 141304224768221) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985967))) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889919))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))) (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 154751987681179281534091488)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4292877))) (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4276501) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4325661) (.fork (leaf 4342045) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4325663))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907)))))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))) (.fork (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4243773))) (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4292943) (.fork (leaf 4211027) (leaf 4276563))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))))) (.fork (.fork (.fork (.fork (leaf 4260185) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4260201)))) (.fork (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4292973))) (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276597) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4538769) (.fork (leaf 4424089) (leaf 4456857))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4506025)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4424149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4538837)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4424173)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4489713))) (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4407799)))))) (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 4424193) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955)))))) (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 12080799796))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096)))))) (.fork (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))))) (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 136350717116456) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 112161729380396)) (.fork (leaf 11543470124) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))) (.fork (leaf 136350985551916) (.fork (leaf 12550783022) (leaf 15772008494))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 14698315828))) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12550848566) (.fork (leaf 13087719478) (leaf 112162400469046)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 131953610063926))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))))) (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 745539)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 14698512460) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 9060786307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9329221763) (leaf 13087318147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 79791760605869320014209030)) (.fork (leaf 79791760605869320014209028) (.fork (leaf 14844279480323) (leaf 114908697059469)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 122712686017380005652349062) (leaf 123318403314792081432674440))) (.fork (leaf 2080612379) (.fork (leaf 10537361555) (leaf 10671579283)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 14698111115) (.fork (leaf 121506572230805) (leaf 121506572230797)))) (.fork (.fork (leaf 122606352326811) (.fork (leaf 122606218076311) (leaf 55528088969221))) (.fork (leaf 55528357404677) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005338427527))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 57727649128487) (leaf 57727649128485))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 90673421238057828838834188) (.fork (leaf 97318390243469) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 1433647) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 105015105904783)) (.fork (leaf 105015105872015) (.fork (leaf 131403384938639) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 106114751766697))) (.fork (leaf 132504104607917) (.fork (leaf 33538661834789) (leaf 33538661720085)))))) (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 131781917195878797998850196)) (.fork (leaf 132386453901670706190794902) (.fork (leaf 35737953558581) (leaf 4362575929)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 124808194449539))) (.fork (leaf 1613893) (.fork (leaf 125907840344261) (leaf 112713432342661))))) (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 121510330785989) (leaf 117112149942421))) (.fork (leaf 134704470319253) (.fork (leaf 134704470204565) (leaf 141453323896930263275028628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 135804116164807)) (.fork (leaf 118211661586583) (.fork (leaf 135804116066455) (leaf 142057860602720521998090390)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 136903762026649) (leaf 70925010329689))) (.fork (leaf 70925010313305) (.fork (leaf 106389051217826615441096736) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 15504007331) (leaf 16309313731)))) (.fork (.fork (leaf 1876069) (.fork (leaf 130307497681093) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 135805190037703) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442033838) (leaf 149916247450678124873580752))) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 112434676557187077582389332) (leaf 139104933028069))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 139104664461525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 140204444672231)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 16980599027) (leaf 141304224768237))))) (.fork (.fork (.fork (leaf 139105067180221) (leaf 140204578889951)) (.fork (leaf 140204578824383) (.fork (leaf 4309347) (leaf 4407695)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4440469) (leaf 4407703))) (.fork (leaf 4538777) (.fork (leaf 4424093) (leaf 4456873)))))) (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4473267)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4522433))) (.fork (leaf 4538825) (.fork (leaf 4489677) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456945)))) (.fork (.fork (leaf 4506097) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4440573)) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080734260)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 1532043) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12215017526) (leaf 94569274638376))))) (.fork (.fork (.fork (leaf 95668786282536) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 13087637548) (leaf 14698250284)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 100067638165556) (leaf 12080341044))) (.fork (leaf 12214296630) (.fork (leaf 37716295688) (leaf 39327498320)))))) (.fork (.fork (.fork (.fork (leaf 39461732434) (leaf 39595999320)) (.fork (leaf 39730249820) (.fork (leaf 39864483934) (leaf 4964915)))) (.fork (.fork (leaf 5046879) (.fork (leaf 5128809) (leaf 5210739))) (.fork (leaf 5292669) (.fork (leaf 5374599) (leaf 5456529))))) (.fork (.fork (.fork (leaf 5538459) (.fork (leaf 5620389) (leaf 5702319))) (.fork (leaf 5784249) (.fork (leaf 5866179) (leaf 48861127243)))) (.fork (.fork (leaf 49666531917) (.fork (leaf 50471936591) (leaf 51277341265))) (.fork (leaf 6267475) (.fork (leaf 192) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 23, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 23, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 23, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 23, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [23, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩, ⟨(sz.holeEC 15 (by decide)), ⟨(sz.holeEC 16 (by decide)), (sz.scInitC)⟩⟩⟩, ⟨⟨(sz.scPropC 1 0 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 7 0 (by decide)), ⟨(sz.scPropC 8 0 (by decide)), (sz.scPropC 9 0 (by decide))⟩⟩, ⟨(sz.scPropC 10 0 (by decide)), ⟨(sz.scPropC 11 0 (by decide)), (sz.scIncC 12 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 13 2 (by decide)), ⟨(sz.scIncC 14 3 (by decide)), (sz.scIncC 15 4 (by decide))⟩⟩, ⟨(sz.scCapC 16 (by decide)), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3eb01eb4375a0bac03ad876b036b40b5a19ac09adc03583d5a0ead03560d56c1558055a1cac0cade04ac08ad005687cb03cb6072c1b2d059680cb074b706960296824b402583c5b07160316868b028b7c0458385a0c2d02160416c00583f9a0fcd03e60de6e0bcc03cd0ee683730173619cc09cd00e60f66f0766036686b341598059b0e660666813341198019b87d303d340e9a1b4c0b4d80d3075341a980a9bf04a600a6879341c980c9b0d260526809343898189b811302134009a1f8c0f8d81e306e341718071bc3b181b1a058d04c600c6c3d181d1a068d0d460546e028c1c8d0646812302236008c1f0d07860386f86c302c34061a1d0c0d0d814302434021a1e0c0e0dc0c18341a0a0d01060e06c1818081a080c000de1ff40ff503fa86fd02fd603f41df506fa02fae19f409f500fa87bd03bd606f41af5057a017afe1cf40cf5027a823d003d61f740f7503ba86dd02dd701ba0eba835d40ae812eb00ba0f3a839d019d7869d029d404ea1c740c75811d021d400ea1fb40fb5c0f68376a0bb501da0edac1b680b6a19b409b5f00da0f5a83ad40d68356b055a015a872d41968096b822d002d43e6a0f34073586cd02cd406683a6bc1a680a6a0935009a0f1ac1c680c6a1a35051a011ae1c340c35021a820d000d61fd40fd503ea0deafc17a807aa1dd506ea02eac33a813aa01d50f6a076ae06d41ad5056a80b5073560cd404d5046a006af0faa07aa81d5436a816ab01aa0eaa835540aa812ab8055079541caa06541a5582950095438a818abe04540855002a87e503e5607941b9505ca80e50765706ca02ca8265403283d2b074a034a86a502a5780a507254192a04940895802507c541e280e2b86c502c54062a1d140d1581450245402283c2bfc1c280c2a1a15050a010ac3828182a0415040a000ae1fe40fe503f286f902f9603e41de506f202f2f0cf204f2807943dc81dcb03720d7282b9405c839cb83390139411ca00e41f6583d901d9436c816cbe03641d6506b281590259601641e650732819906997053201328719418c808cb0432003287e903e9781e906e94174a03a41da5836901694334a09a401a5c3d481d4a06a50d520552c0548394a0ca404a5f8229002943e4a0f24072586c902c94064a1d240d25c0a48124a01250f120712c0c48344a0a240225e1c240c2502128209000961fc40fc503e286f102f1701e20ee2837140b88338b04e200e287b103b17c0d88358a0ac501620e62c1988098a08c500620fa2e0f4407450da282d100d161d440d4502a204a2f00a20f22839140c88348b0522012287110311702220422801143f081f0b03c20dc282e100e17f0ec206c2816141308030b0f42074281a143508150b80a107214190a04840885802107c141e080e0bc3608160a03050e820682c0a08120a01050f020702e06041a0505028081070160c04040504020002f87fe03fe40ff21bf80bf980fe077e41bf205f819f9c13f003f21ef9077c037cc35f015f202f81cf9e0cf804f9047c803e07de60f7807790dbc82de00de70ebc06bc815e412f002f30f3c073c819e069e7e0a7802790e3c831e011e6087800790fdc83ee01ee70ddc05dc80ee43b701b7302dc0cdc826e006e787ae03ae40d721ab80ab980ae072e4197204b808b9c01703e720f39039c0d9cc167006721d380d39f029c049c804e43c701c73031c0d1c828e404703873830e010e4107200381fd983f601f6437b017b3c07b03bb20dd902ec0cecc13b003b21ed80ed9c0db035b20ad9016c0e6cc19b009b208d800d9ff0fac07ac81d6436b016b301ac0eac835640ab012b38056079641cb206581a5982960096438b018b3c08b010b200590fcc07ccc0f3037320b9901cc0ecce0d9805990ccc8266006661e980e99034c0d4cf82a600a6439320c9804998226002643e320f180719c3630163203190e8c068cc0a30123201181e19e0e1806190d0c8286008661c180c19020c8206000670ff407f481fa437d017d301f40ef4837a017a7e19e809e900f487ba03ba606e81ae9057480ba073a706740274823a401d03ed307b403b486da02da780da075a41ad205680969805a079a41cd206681a69c14d004d21c6906340234c10d000d21fa80fa9f03d40dd482ea407503b5306d402d4866a41350035387aa03aa40d521aa80aa980aa072a419500953c115001521f2907940394c3650165203281d29c1a500a52092900940f14c1c500c521a280a29fc045038520c2902140414c00503f920fc903e40de4e0bc803c90ee483720172619c809c900e40f64f0764036486b24159005930e640664813241190019387d203d240e921b480b4980d2075241a900a93e094801490f248392019261a480a49012487120312702240424801243f101f1303c40dc482e200e278762036240b120988018987a203a240d121a880a89c051039120c8902440444c01103e120f080709f86c202c2406121d080d0981420242402121e080e09c0c1034120a0901040e04c1810081208080009e1ff00ff103f886fc02fc603f01df106f8817c067c704f800f887bc41de00de30d78057880bc073c7c19e009e208f100780fb8c1ee00ee21b7105b801b8e1d700d7102b8825c005c61e700e7103380d38f05380138871c418e008e30438003887ec03ec703d80dd882ec407603b6306d802d8866c026c7f806c07ac41d6206b01ab182ac00ac439620cb004b1c116001621f3107980398c3660166203301d31e0d3005310498804c078c60e3006310d18828c008c70e180618810c4106000630fe807e881f406f47c17a007a21dd106e802e8c33a013a201d10f680768e06d01ad1056880b4073460cd004d104680068f0fa807a881d4436a016a301a80ea8835440aa012a38054079441ca206501a5182940094438a018a3f02280428801443f201f2303c80dc882e4407203b23836401644132201901e9183a401a4435201523c052039220c9102480448c01203e220f1103880d88e0b1003110e88834401446091001110f080708f818406844142202101c11830401044102200101fe1c1fc00fc21be105f001f0c3bc01bc205e019e1e09e001e10f7083b801b861ae00ae101700e70e0ce004e10470803807d860f6007610db005b0fe03601d6106b081580258601601e610730819806987053001308718418c008c30430003087e803e8781e806e84174203a01da1836801684334209a001a1c3d401d4206a10d500550c054039420ca004a1f0450005087c841e400e430d90059080c843a401a4381480248402421e200e2181880688414400443c38401842042104100010c3f801f8207c10de005e0e03c01dc106e081700670609c001c10f600760fc0d8035820ac101600e60c1980098208c100600fa0e0f4007410da082d000d061d400d4102a004a0f00a00f20839040c8034830520012087104188008838210001043f020f80078186e002e0407003b03e0d80058104c0806007a060e8006810d4082a000a070e40064081204110001030f80078081c006c0782c000c043a020d0005018240004043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf104f18e0a41a120a2d0f92835b42d5a0c1304fe8d2a44b5321a905d985fac1c9931a98fa082da243531ef3044585b2c1ad60bdb0fc4837642d6a0a530560833e411a134a9909487e2411160c8b054583a2c17661fb30639839cc3d560a5b04e585dac10761f1506ec85ad414a60cc50fce82f0a42531f6d04b8825441aa21f150f5582ecc109616cb05ed8376414a60b9d05b44e0a63eda09e30f5689b241ada0c2d060985c0c3da617390fba88f26150a09dd04d14b7263d5a09651c4449726145a3fd10f92825c43f1121c985f88259417ca3fd1068449b263d5a16c89d64c5d2c179635089964c20042d421ea104c04b3263f2a2e211400493262fd20c6507424a32618c60ce51aa4483262d5a0d6515044bd262e8e30a11fa849d2616da1ead11a44ad26127a2bf099a4c5cec3ef523498bb68b04416d92d4997c48278a6a9333910bc6835143faa1e9898a4c30042fe21fd50bc682ec416420c890f488312451112249860085fc415aa0d0d0f6085f441522099104e4832227f1316e906024be264b1226e10fb68962459220d6d050d826cc11d60b1b1b44496263eda0adb0b6d82ecc3f660ceb0f8d8da265aa21f749344c2b541ba20e0c9544c5cac2f09328985d982b6a45130c0106f8827c415a21eb105204e226761216c89444c37d4152130898fbd85cec1bf53f09860085fc43f2208510f784ec261b16178b05d9831cc3e96082b1a84c2d641a7125098416835b272130afb18088c4261a7609b115104f826149a1ef69704c278c48122a0912988304a541317030f6985ce43eea0b230ff482f52481308010fb68304413020c69056c8376414721efd062c8afc61c7a1fec99f8c2fc413c61f2504528c7826be309e306098bcc413fa0c6906ec487c610020bf10fb68278c16c20d6106848382c12160d0b0b85826cc17661fb3073982eac12d60ddb0b4d85ecc3e3609db04c08304c3fd208a504fe8fa4414a63b91043a831d416c61f6306ee87fb26ce3096506b28d78274e30bf104f1837cc1c16098b05e5823ac19b62cb1070d8346c17660e730f798222c2d960dab1cd887c5412ca0d6506848d78444620c129cd8c200417e209e306f287c94114a0d09060985b242e061f751280838843e612cb186f98262c17960cdb1b684a2c617e209e305e285f143e292f3184f187eb42d5a0c130452827f477221f550b5a4b4c617e23e3104f1494c613fa0dd91dc885ad418d21f549f18cdb443f5a1ead0b568342418261f251118c7e2413fa0dd91480831a411a13831854c825e417f130318f568342240630b2d0fa94ff4616c21f6d04f187c94145a1f150fc4835941aa20c1304fe8294c1bb20b9d05e14c7463eda09e3073e825f42ee936d185f88278c1ada0c2d05168304c1a120d650b8185ce42d9225010ff487cc241a317b304c04fd46180217470663834ec1576093b057d833ec7aa33ce113904b54616061fec9aa8c7db413c60d6d06168304c2e060d650b9c894043da61edd04d14a94613c60de30f9685ab418260d9304c982e8c1465285184d587c5260a332211e708cc827f23178d041a834326f230bc707138eb8277230afd0b618294a672308630441828ca7b230ca505294b6461a12170b0b56839cc13b60c1298c8c26cc2fe521918598826027d231f6d04fe8294c156a08b506ce835843ea92291845487b8413212c9184f1824cc1a660c129c48c5fc4120e0d07069d82aec15f60cfb1910832242d6209f09988c5ef41c1d23118510826027a2308690b7c4b4462ee20cf10ba2822c27223176d130882db262230bf10678823c41b1236118664834224c230bf104f187ab42d5a22118684838b418252c118b568d78268231f271c70822ec3df632209808c300415f61efb069d822ec2ef61f3b13904af861ba20a4099f0c5dec47c30d3b057d4f786155a0cad1af0c2fc413c60a2d06168c7861a120c130b85839cc13b536e18470832224dc30c2d06094eb861bc617ad1f904cb862f260ad306094f3862fe209f106f8832c45f8138e1860085fc4164e1f270653834ec11761ebb0bbd87bec2d7609f106f887b441ba225618644832c414812961869d8269a62c30d0904d68304a7cc30bf10714824a41a1126618b568304a74c316b106444a98613660cda9930c378c2fa6083306c64b18610520bac9a30c30042fe209d10b688a48260c30c010bf88299c12ce0d67069d822ec3d76177b0f9d827ec75412da1860085fc4164e1f270653834ec11761ebb0bbd87bec2d763aa184f8837c4148216b116104f2861a760a669650c7b941b5a0c289250c378c3f86175306864c2861a760afb19104fc861c1a090d05a985cb24e432c4105204ec863e2a2b2184b28342266430c010bf8827c41be216b10f688374452430c89052087bec11761f3a9710c299c68420d3b0b588a8862ef609f09910c5fc416521f2906444b08615a20c889a10c5fc414ce0d67069d87aec2ef609fb16e04bf063da20c889be0c5fc4134e0da7069d822ec15f608fb16e0c32243da20df092e0c278c13d60cdb044688706195a0c129f60c26cc14352ec194008db0614ce344111608ab061a76177a9960c28441a1122c1860085fc414ce0d67069d87aec1cf609fb0f4882644164221809ba0c3004174e36810f5d82c8416f61e909ea0c30042fe209a706d382e9c1a7608bb0f5d824ec15f608fb05bd8ce02748317f1053d835ec3d220dc90b884b1061ba20df09a20c30042fe20a6704b38359c1a7608bb0f5d839ec2ef61f3b04fd8ce063d220991052087b0411c20af11cc0c3724191129818bf887ac443030911057883924191136818bf88269c1b4e0ba7069d822ec3d760afb047d82dec15e21e9104c8839247e03091106444bc0611c20af11380c2ac419113b01850d826cc11d533018bf887ac412220af10b68832224a030c650bf485ce252030d2504348376242030ce105204f8062fe20d7b0f7d87a4413220b110b708322244031eb912004f00611da16bd0f9e87c7248030c650bf4834e250030de30f99832cc1325) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe59052c87d044069293584008336c2db609db04d987ecc1ce617f30fc58392c2f66170b0678823c41cb20a590fa08c594406b09b90bb44ff5662220b6c97eac356c71aa175a93eac26443d2229810520827445e013dd584f888a244e0135d5848187b4a4bab08a3045682754111931d58bbd87bec12ce0af114008264c15620ce5064487a9444a93cd59ba08f50259ab0d7b113c837c249ab0c2d13304e35613661fb3048d85db416da0a2d061689d5617e209e307058336c62c123558711830127aab09e3058d87c6c13661fb3050d85b6c2eda0b6d0616887026cab176d1ef082db274ab0ae3152ac7acc13660d5a912ac2c9c3e4e0d3b045d8351c3df63221042a4c1561a76173b0bbd85bec644216f093cac2fc413c60b1b0f8d826cc3f660a1b068585b6c732b176d05b6828b4185a31609f4ac328c15c52e9586168d0526d2b08011e728a4042eb20b6106b08232c53ca1fb3060c88342712b1fff072587a6c10b20e5904b4834f26e2b0bf10bf8820b4145a0b49068485d2419112d1585e8830126a2b0bad0bc64945613320ae5065c4a45659ca1f6c988ac2fc413c60a1b06ed835b42d5a1ead068485c2c1ce609db06098d0561b860a52920ac204414622404940ac392c3d363985069e825625fcb1fed069e82c6c13661e9a95f2c2c941aa21f1505b88b79615f20d05053c497963fe639e585d9834aa53cb08f30565824ac2ec20d250b6c8bd942eb20a79046587ecc14553ce5869285b6259cb2ba50faa4d3961b5a0c889272c30b4410a0d089472c25a45eca08590482829e25ecb1f6d04b485be4193a095895b2c2fc43eda0cd1051683a242d6a1f5506ce82a742dc53165840082fc416a20d5104c0828c41a113a658fb68fd1412b132659f04826fa44cb16e705268255a58cb0dc70bd38248c1a19386585f88278c4c220a2d06168342418260b65051885b22574b179d054e82562474b0c2d05294f6963eca0ae51cd24d6961cde0a4d06bb4e696191209790fe887fe2434b1ec50b628283a5d4b08ed05068383412ba0bd104914ca963d86172505294f296190e173b07334d29613261f1d1bdc8259a514b0a6506844c2962f5a1fd504d88afe419060bad0bc68398c11320c449192c304c3ea616ad12844d4963ffe087f0bde834ba524b17fd04c94c4961be209f10f688e9825c4b093b0f9d834ec1176177b0f7d8c142444b0e870423839e418893425936285dea484b1fff0fcb826dc1cbe087f0f97836f46b8937c58fff825dc2f7a1ff695e2c278c1bca17250bc287c8c182535c5847687ffc13fe0ccf061f87dfc3e5e0abd1b62cd0443e3926c5869d8211a758b09e3051682c941ada3b9113304b3163ffe1e9b06ad88312718b080105a08350413f120c5859e8238a7e8b39851ba24bd1611760a869ba2c24f43fd9274584e78293414ed2b4586bf8293413ed2345859f8293415ed2d459f848b1126a8b0e0b0585826cc18e60acb06658a6127c8b0cef0434826ba6c8b17470663834ec1576093b057d833ec588b32211bc24d11612761f3b069d822ec2ef61efb1910827c25f0b3e8506f14de16180217f104f8837c42d6209b1064482b441481358584d98961616361fec9cc2cc6143ed929858bac82b62630b0959046e821627d0b17d3041983a326d0b16db164849a16174a0bd89d42c318c13252a85869d82c9a650b1f6d050c85d74590b0985047187de418b138858f56835b2510b0b271842c34ec2e8d208585b28304a7e0b17f10f6482f2410a927058bf88f4141a1a09490424821527a0b17f105248352410a9250586f1820cc2fa6178c9882c26cc164a3e058705834225c0b0bf104f185ecc3f660d0b0b6d8342418260b25073288012480b0bf107058262c4d920d089002c7acc2f6609b30fd985aac2db6237895fcc3004117217210f9c4f7e618020b270653834ec3d76177b0b5d827c41be21eb115f04dbe61c96094b04d982ecc18560d2b1e7cc29e42df12cf984d985aaa69f30c1315308286a71f317e906328c3e61a4a0869042c8bde61c960d4b04d987ecc19b609ab11bccb2443e293d7986008378c3f2a173304598264c14ce096706b3834ec11761ebb0bbd87cec13f63d50913cc22ec11f53c798fff87ef4177a1f2e923cc5fc413e20df10f5882ac43da2301106444dee611761f2693dcc300411da0d550baa85bdc183e37910654836c42e761f7b04f84c6e63de22ac105934fae610020bf10fb68278c3d660d7306f98382c13160a4b05e5823ac16360a9b072d8336c18763559070d8346c17660e73044585b2c1ad60c5b05ed836ac49b23dd9068487c943f122fd9060985ab41aca17030f6987c543eea17390b6e824841c0a1fed068c826043dfa331897ecc7db413fa0dd90b5a8294c19f2179d05e14f76610021f6d04f187ab412ca26c91e6c8304c114a09fd06ec85ad41982179d04c0838845a913cd98fb685c0c46b21ed2926cc2fc43eda09e30616828b46ce226110609834242e061ed3136488d663eea17390f8688f226ab30bf104f189d2478b208ad06b6830b4145a36710609834242e061ed30b8689b2278b3080105f88278c5c3235510f5685ab44c220d0906098cfc413fa331904c087fa45b31239985a2831943e292d9992d48cb2459320d6b05b585dac3ed60bb30fd9831cc1ce61eab052d82a2c3fb60dcb12e44b2663eda16b5055a8a3a410ea0a5306908367418e21f550fc487eac3f660c8a998cc200418d20dd904e58372c18e60e73054587dac3f1208c10b5a4b86610020bf104f18fea412ca0de505f2831941aca3671068487a8c18260d6d04fe885a42d6a0ab5043a831d44b5221e90500825442e8208b10fc482dc411160bb30ff9487a610021f6d0fff8260466d228e90529836743fda1f5506ee85eac2e7a0bb304cd4a3a63eda17db0fed87ecc18e61fab04e587d542f3a0dd899b4c7db41872091904ec87fb413960d9d063987f6c14a52169840087db416d6176b0fb587ecc18e60e73062582a2c3fb60dcb0fc48294c1bb20b9d067c8c6a27f53) (ReplayFast.packedGroup 6 0xa429681c7db413c60e0b068585c2c13661fb307398356c3e3609db057185b8c64071ec310014880e1c5a096c9e01c269410461ff89a01c32a415e12403846d8c00c1ce60a0a9801cbdb47cd9200384e18fff618260b230ff64dff63e4a0d0893fec356c47fa09b30f928f81247fb175b12fe87ecc1252285092fec2fc41ab6175b04d987ecc1c1609ab1f308ec824dfb08ed045e87af43e3932fd859387c9c194e0d3b045d87aec71fb0e7b0f7d8c3f62d76301c907ec269c174e0d3b0f5d824ec15f60b7b180e4cdf613c60e4b05a5826cc18e60cdb0fad85b8c15c61f2306518304c2d862b4c933ec9cf41bc53a7d8fb68278c2dc60ae304e187b0c3e460ca318964e1f63f661f1a943ec227c2dbe3e60903ec20643fd93fbd8f6e87fb25f7b0ab106144def611da1fff048e82e5c2d6e1f7f0b7f82acc10f237dc92dec2a641a8939bd866c834e2537b22ed1a4e4c6f62d961ecb05d987ecc16b60a5b13d64eaf617e209e3071682e24797b0c13056c8d2f61aca1758925ec281c3d322acc945ec34943e2930bd856187b8a417b17f307258bcf61cb23a5d04ac49cf61166173304c94acf610aa1ff90fc2825e27a7b09e10b52894f26a7b2cd5181e494f619d208389c9ece37442d9293d8bf882bec1d0e08470644839e45be9263d854483422747b0ae906e04a8f616361f1b044d826cc3f660e730bf98342c14e630b4981ec24ec15f6301c9feec7c8415c20a409beec23b41bc60b7d0bbe82a4c2d2617f70521832a479a925dd85f885fcc143621dc98eecb7b41c9521dd84b6833c411e209511b0849b7617e20cf1185a8f3d265bb0bf104f18304c125a16d30bc487c5271bb0bf104f18392c12960d4b05a5826cc17661fb306398336c103609ab048d87d6c2dc60ae30b618304c15a616d304b687c542f12092c9d2ec987410012a5d8f6e8396264bb09b30fd98382c19b6091b1b8e491761a7608bb049d8c17615f60d7b180e4fe7617e20e0b04f58ae741a113b9d86c4824b2573b09311bb64ce763fc2173891cec2c6c3e3609b30fd98286c733b16db0bb682db417e209e3065682ab44421269d85f882e242f120dd8994ec26441b82097b0b9d836ea693b08691e724927618ca3b6c9c4ec2fc413c62c911cca482763e3627950fd98da126e3b2c911c8849c7617e21eb30bd9826cc3f660a1b068585db416da0a2d18184a47617ea088c988ec31a42db1211d8599888743e2a2cf9058d4987611e20cf1051087d041301221d95a487db2783b3eed0fb64b0763eda0a6904ac822742db1281d9b7082902603b0c010bf88e5d4452209910f488873419112bed8fb685fa476da175d1c4a4b7b61366172a9af6c7db410d238f91a8685d64113a3ce49f76c7d7411ba09849b76c20041cb20959060c839a4130122ed856585b2c13660bb30f598382c3fe630b49876c26cc179520ed86ae827a27edb1fd505204bdb6126208f09bb6c2ab41919276d97668e5d276db17e9059c4adb647c20c8899b6cd78416c20af50b5a8cc645229256d860b8a2c44d5a316d8fd9826aa42db0a6904ac4f9b610020bf106ad8236c13660e730f598382c14160d090678823c470db095110c84a1b613c60c13066d826cc10b60d5b13d6c5f0c2dc53bad84ac829a4735933ad86d685ec451913dad84b682b8c3e5a0d2305194e6b610021f6d04ac8396418d208190ff48b4b24d5b17b306a587c6c12b20a6912964f2b63eda09e30b7e82e4c3fda0ca304714c2b611da0a43062e8280a5e5b08010fb6825641cb20c6905348286418322d2d9a2687fb26a5b0a830f9c494b63eda294d0ff64a4b62d5a1ed29896c7fb418261f1b0fd985b6a6c5b1f6d050d8be3412352a2d85f88278c15920b651616cd3e412d9342d99a482e1a485b09390b644e0b63eda0e5914a687b7474a93fcd860085fc45d9a3acd1e0087a94164e0ca70644834ec3d760e7b0b5d826443d2221cd85708fb3612220a409766c7bec11761f271e004eb3644aa3c009566c5fc415f6270117ba4f3361b62174d17ba835141a760c470bbd85cec167616fb16a24dd362d761ebb06538f002569b1f6d072582d2c13660c73058d87d6c75ea1fec94a6ca1341001314d840087db42fe60e4b159a8f63411e20cf104ac87fb414421f411a26c226c13020e7305394a13612b20e5906348386413012f8d84d987ecc16360d4b0bad87fb44b1a0e589ec6c7db41ab62b3512c6c7b7415c5398d8fb687ffc5fc9318d967a823b2431b275504b64fa3610021f6d0fd4829a418d20c0504c082b0c3d660a7304d9839cc1ab6089b15f885b8a411b2f0d073183a325e1b1fb104c64dc3617e20e0b15908ac3613c60cdb061d87b4c18252d0d8618823c26a1b1fff140a494367a0a0ce504c94a436434a3f350557484364cc2096c9f06c23b41bc61743066187fe2741b3085057d4a8361b0e26c504a2488362fe60c0b04d9831cc16360b4b1d324a03613662a889806c20c41481200d8be387aec3f0d2ff584f087f644feb2bf50f834efd618e60b4a95fac5cec12f6099091fac27843fb13df59e5085c1a5beb0ab107224d7d646aa1f1c92fac2fc4115a1ead10ba8b44243eb0bf10678823c412a226f58fa48342275eb1f6d04f18250c1a860ce29e7ac362419a12cf58f8e8d3d6164e1f27069d822ec134e096714008290a5eeb084706a24ddd61a760d8706024edd63d6617b304d987ecc1a1617f3050d895d67faa176c9cbac5fc42e5208a90644485d612a20d089f3ac2fc41cb20d4b05a587ecc18e609ab060587c5413120cf09a3acaa14154d247584a8834c41301287584dc821a473092075872582d2c13660c730f598382c181630b499dac2c94145a09610fc44b6d61b5a0a329adacd4d4100125b58b9d8381c188e3eb498dac281c108e3eb58f4c835125d6b0d3b073d4dad614f20af8935ac200417e20cf105c888ad61ab608db04d9839cc3d660e0b05058c2d619e2316504784fcd6138a1ec504bb4dcd63d860c12939ac7a943fa20c04959ac20042fe61f8b0725833c46a6b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c10b748288c78661f1d04c985fd417ba0c3307464edae2fe20de30bd68a9ac13260a23159e8b1842f19396b8600823b42faa1fd50f8e829041c463f889335c288c1a5a0d0c9535c378c18661fd30bc64f1ae15ea0abe9635cd0447801346b86008301c3e0e1fd905ec827041bd13fab86f18299c750a293c93d5c5fc43da20c89047282154168e08bb047d8c1424b5717e919be83962535727551da18dc324357321307258352c13661fb3070585d2c1796172b066d826ac16b238aa9255cf40c15f538ab85f883194440217e90f8a82c944dea2bc49395c832c48062fcb058d85b8c13660e4b1c154d4ae189a39329295c88745f95392b8fb6825641cb20969103e4f8ae17e20d5b046d826cc1ce61eb307058282c685608f09615c2bd45b45342b87188d48c1a11382b8fb6825641cb20b9d1bc18c12a5f971f6d04f188ad4547a0ae30b718270c3d861fed0f6e82c8c526a0c1294e5c5fcc5a1931cb8f5c8db2c3fda1edd1ada4db2e10021f6d04f1833b42d861e9d05ce8304c56ca0a590f9182804163130cb98258396241971f6d04f18900c2dc60ae3045185c8c3fda16c306098336c2db609db04d987ecc1ce617f30bd9894ca5c971f6d0b4e8b07447a608589525c241c1a0e0d3b055d82bec19f6244b9910837c270970b1b131987c6a60971f6d0b718cb4c15c52f8b8632825941161278b846f8293419ed2b8b86fb8293416fd238b86a887e227b172ea504da4b62e3d8a3ed29ac5ccdf46425258b910e8b40a73170d2b05d982d6a63170d0b048d8e6727d1709f51b454ba2e13720d0e9b45ccbf44df9268b85448adb2751708e505d64aa2e1c16170b04d9839cc143609db164882db271170b1106444a22e2eda3b7512d14822e3fa608549f85c378c3f8e0a6717c28264a76170e4b1f058352a66170c010fdd839ec100e0d8704d382644148637a304e089b8a7c1709b30fd98382c19b6091b1c4e4a82e100209e313a48286c1c36091b04d982ecc3f660df30705821ac11d60cdb0f7985eac1ad60c5b04058c2d419e2393315598ad9414020d610460887d44bea16b506168304c7e660b23066982f543ee92cf384f18304c2d5a2b0c9c79c270c3d863b429879c26cc3f660cdb048d8b18a6ee70c2d173949dce10020bf11139834943e2a267304c085f043f8238650fb8835441a122a2d1739c27f43d860a529339c20041a820d6916f287dc244e7080105f88278c55662eb30500835041282174105a087dc42d6a1ed906ec89a74185a175906f2834247e660c13050885c0c2e720e310591834625d67080104c08ad943f821f709559c7bf413fa3b431f994f2ce3d6617b304d987ecc14360d0b0b6d8e272416717a510184fcce3eda0ae306718ebd4193a17c29599c5fcc101609b30fd98336c12363c629299c5c2c726708f11669833c2626717190fb287ce27c670c6510024b8ce3d6617b31319c26cc3f660a1b068585b6c6e393c338fe882d22586716ad06b64d0ce2dc20b489219c2fc413c60a2d06168342418260b650f8a82a9414d23b430be18238a47a70c390bac4f74e10aa2dd386a382d1c1a7608bb049d82bec43a708fb1bc24fb4e3eda221d1d328a48c15c60e591969c2e747f7922d385b087c943f112cd3840082fc45eda386d06844a34e100228e317bc880146ca609b30bf9824ac2d562b930f8a82d4459220981056d83064176608591c4a87cac2ef23c1c9b29c20042e560cdb16488d20c3e2a1eab04d582ecc3f660d2b04058ae4c16a20c7104c08306410b2177907424ae4e10020b710698826041cd208590b8282be2732708010fb68382c12160d0b04d982ecc3f6617f30725824ac3e5617b305158c84c51ca398d1a86823743eba0e6904c0834c416e2177905c24ac4e17e217f104f18378c1cca0a650609834241b260a8906a88264c19120b7106d682c4418620c289909c7db412b20e591b76825a456c5241385f88278c18ca17e91c7c8a38c1cb20b250b928392c13660e0b0ba582f2c2e560cdb068482d6418260e31059c8334c2f092ee38bfc820c413d126e384188301275c70b270f938329c1a7608bb0f5d85dec3df616bb16224a38e5ef220051b764838e1bc60ce50fd18264c3f861ee29db1c7e8c57052b638539828641ce6089b0ff64b58e567a1ee29ab1cd4b41325256386928bde45e5929638bf887b9419ca39a49f31c5fc4112a3da49b31c30042f62178d18da87c845941226384fa8c07278c72c911631c278c2eda24d505b64e18e13c60d9305d288c9240c732890f954fe8e14560b2b1e7c4de8e11da0be1107689cd257470c010bf88318414c20a9096d1c9d244e3a25a3850d8c20c123529a38b858c2d263471fa305224868e3eda0d25187c88a8c5ef208191dd6832743fd922a39c7c821a41a4a0a790f8a85be473ca1eaa9851c20043eda09e30b92827e418260969073487fb41302081906818ce726a4708010678891d411e129238f8d85d6c5c45212397ea89e545c47221d0b714d88e180229210bf84e88e199a0bd106f887dec11f6173b045d821ec170e0d7b05fc826443d4a0be097e1c7d6c77ea0c5893e1c229413fa0a5295e1cd0b417f133c39f618356c3eb608db04d9831cc1ce61eb305a58282c5e793ec38fb685b8c15c60ac305ce8270c1a46095911068223c66fa0cf1047882a3c1ca20c311506820125e8726c506c34dd0e3ffa3c4293a1ce5d413213b438fb68278c16360cdb1ffe4f50e13c61eb30bd9826cc3f6616ab0ff58286c1ab616db0b7182b8c2d860c13196e82b4c12d93c4384f089fd42fb1344386ca8a0047bea0bd89421c7c6c443a26ac9021c5a5450023ca50f9c4de0e163609b318a64ee0e127a393c95c1c3004148a0e45045087a625b070e7b11484d60e45220c8892c1c2fc4773a0cf094c1c278c1ab6175b12fe826cc3f660cdb048d8880c18253283873d88a0e1a760b27137e4b20e4ffa0bf09a41c7c54400a16ab04d58c20e13661fb307058202c61693703845287c94125a218c9581c7db419da0b2314364f40e52c2) (ReplayFast.packedGroup 6 0xa3d065e826f4146a1f1d059385c9c3e4e08a70653834ec2e7608bb055d87aec13760dc7063382d9c2ff60c470f7d8259c130e16bb133e839e47c6e0e4b04a58352c16962d3704d982ecc3f660c7304378382c18560cdb06958246c18163d77120982dbc13c60de30fff89ddc13260d930fe18e18c664e0c1312508200c1ada0e65072882afc16e20a2d07188985a4eef08d30b7289edc51a6397515894f5de180217f104f18378c3ffe0d1f053c87e8c41c61ee3072282b0c3f860c310fd885ec413260b7105208322411a60e5106f08304c1b8217250fd485be24f6f09e306f282c942e4a0c13066d8c644554d35b7857d835ec7a6d39b7847687ffc147a0cbd04de87c74164e17270f938229c194e0d3b0b9d822ec15761ebb073d8319c188e1efb04b38261c2d76267d073c8f8dc5a6e086f1e9bc2ee471cd2d378fff8349410d23797068f8dbe43f4630bc9f1bc7ffc64260e59068f82fa441c631a2991bc20043eda08ed0fff8a8f440ea0a3d065e826f4725609591909839643e3a0b6f04b4839a41a3e0be90b938229c3fda1f650b9d82aec1c320c4704c3826041cf21eb30622826cc539522d7843c8d35a79af207511768d15a69af38d7126bc2ef411bd38d7986b8a35e177a16fe986bcfd5c41af0bbd0bff4fd5e6eae2f5785de82dfa6eaf08ed05de85af43e7a0dcf0b9f831dc1aae1f1d059387c9c194e0d3b045d87aec1cf61efb0b5d8895c137e16f5162b4895e2e6a30bb184b4b15e603a09be9a2bc7db41a4a0869143a8d20c6f2e09591a4b8e6326f2f0bf114698e64c14ca0d0906a88ca5c10b20e4b04a58352c169609b305d987ecc18e60c2b0695826ac18162be4994bc2414110a0af912f282dc2692f0c9d1fd18b92c3f6608ca984bc839c185a0a2d1a8b4bc5e19b616db04ed826cc3f660e730bf985ecc53452d1785268b6ea6a2f29471f0b8e45e177a0dce948bc378c110e0a671ab14f85e177a29e6970bc5fa414222dc8930bc200417e21f6d06848b8141c16090b068582c2c2e1609b305d987ecc18e60e7304b98392c15e617cb0635833ac14761f1b06658276c474e321294f3c5cfc18ee0d570737837d478020b270f938329c1a7608bb0f5d839ec3df616bb1c73ce5d4132224670f484839e51160a4d05de8373c2e7e0c7706ab821e41bea0a3d1e0082c9c3e4e0ca7069d822ec3d760e7b0f7d85aec72ea09910f488398448ce35a506928ce9c7f4d2467860085fc419c216e11f80829027f4f39c71356826cc3f662c47064588e2a674f09fd131348e9e6b0e0b590ff68e25457da0969054e8306413020e1105ea82d441aea1f350b604aa9e10020bf1056d85b6c13b60bb30fd9839cc1b1617b30b85834241c620b71136482d44102209809993c278c3d5a16ad1f838b81418260d5105928336c136617f30725824ac5725262785f8821a4504e382704d98382c16360d0913e38e212704f31151a864a09e16c20d51148088b4c13960c73054549f1e3eda0e1b048d82ecc3f660bdb06a58ba5450ea1fec9ce3c200413c61f0b072582eac12d60a1b06b687ab42d5a3f0719f88304c16c2336d116982b6c2db61efd06388254417661fb30faa8d43416e617b31356832d413020b99053a821d41a4129478692821a4588e09b3072582b2c2d56350d042c87c543dfa36711b4a4b11e17e209e30f598382c14960c2b058d8336c1a120c1305b28c3e45ef221a31b298905450ea0b189ac3c278c1ada0c2d06098240c2d460e650f694ba1e1a4617849b43c278c3f5a16ad060985c941b863c87857e8294a590f09c30b7c4d21e3ffe28869243c338c193a0ae29443c7c0c17aa0b749043c5b7417a93f0785f88278c3d5a2d909383c7db413c623bb0b7187d743fda089d14838304c185a32a49483c278c2da61f23120a829e4718a0da09303c7db46caa318b050d8386c3f6609b305d987dcc13e61fab0f7582fac19b6088b06b582f6c17ea2cfb12fd82b8c19c60c9d12ea87fb24bf708010fb68278c2e4608a31ebd8304c3fda16e3061682bf4153a16b504a08baca59f71f6d04f189dec7f3a172304518304c3fda0c2d0b928ee424ef7080106a887dc4676a1fc106d04f5ee3eda09e30b918228c72f70c130b6187fb262f720cb058d87c6c113609b30fd9839cc2fe6387a993dc9cac443a1f1b044d87ecc1ce6387b8685829cc6a55307b84768299c12ce0d3b045d8361c3e4e35f495ddc5fcc7c16080a91ddc7db4640609e296ddca8f44a5535bb938e8e12c5faa27491d858cb2414360e1b048d826cc17661fb305258336c3de6084b0bd5835ac101628bb939d833c261770af504df482ee147a20bc9f9dc7ffc3fee09c506ff49cee3eda221d10918b62c63960ae29e9dc23b4157a0dbd0f8e494ee180217ad1ded87a44126a0af5056a8bf5414820ae3048882c841a46269b1a8a4b0ee11aa09350ba38231c1a7608bb182e480ee13c6176d197082db26fb716b905b749f6e603a3c6a9dedc23b43ffe31db0f9782afc157a0dbd046a87c74510a093498edc5af45db521db8b5e8310c5db71f83042187cf463193adb8fff87fdc149a0dfe916dc21dc149a0b56966dc378c2f5a09930b598299c1a7608e6906dc5fcc18160a0b1106826cc18e60e73058d82d2c11b6221d18654d56e54362e25060085fc41bc634111c84837c45c42177b0fbd834ec2e760e87042387f1c1bf60b8705e38e86c2d2a329b1f4d8264c17a609d3134d83a34136216b106d8829041912097905fc87fe4138217f51e194fa6e1bc60e5304a9834324d370de305e98274c2f19329b8600823b41bc60cd5056a87c74148209b1158d825e43ff20a2304068264c17a6098c958dc298c4b79331b8600823b4126a0cd5056a87c7414821fdd05ee826c4799a0b8d04bc820343ff13a1b96358b06a54372e251a08837c4685a396a960dc30042fe208ed06f187ffc3efe341117128e4241be22e210bbd87dec11f60d3b0b9d822ec1d0e1fc70493837ec170e0b47042a8e5ac76d609b10b58836c414820c8904bc82fe43ff2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca7069d85cec11760abb0f5d8201c1b0e17470f638319c3d4e1f670b638259c130e16bb3310887248e825600b310c7ffc157e08d5049a82cd413060c010fea8a9441482096d041695d02d8431fff32105308665926d40ba10c7ffc19ea27dab210db50487820bb9043756086e9820d2504348dad2e04338df2810c2c9c62122da0a010c5fc415f60a07044389454191177c1850c87fb2af8331250bf859f063e2a0e2d14525ef06137243c0ade0c7a444522398104f85cf067c6632c8a9e0cc07415ea0cbea1e0c2364e2817dc18610835d2bb83094104c05b70617e209e3051689392ab83174b05e58eb2416b20e75124e5a70617e20a1b068d826cc1ce60df307058eb241b565cc10fa4830442e6166c19f8485d5a8d830d110be882902b58308ed06f185e8c174634a4a960c3244c5830bb1108050b061cc20b1106485730617e22399170b8d47ae98309e3069291d0410d2239906fc839942eb20c1305c98d272c1830ca92060c30041be209f106e893d0613620a40bba0c2314723d57418b6a82b841b69474184628a2f2f6830e7b064856d0665062ba2b5a0c278c3ffe0acb049582e6c79ca16f905c9837f2da831fff043c85ee43e5d55418f7a82afaca831fff1e3c82abc2f7a0dfeb4a0c5d1c48ba08c6b8a0c7ffc1b3234ff2f208935c1cbd5e418fff951042f2a26bf3e20827fc187e087f0fbf837fc9483267d04b39490611761f271c6f5090610623f6cbe20c2acc2e7e0b7f0b7f85ffc43b554418fff93c041b9e173f05bf8355c1bfe0a0f0b7f831dc2ffe21a5230087fbc129a5b81164885b6c3f660a3d135656e0610f20a3d0f9e8f004164e17270f938329c1a76173b045d87aec1cf60d470b538269c1c0e0c47041387a9c3ece1efb04b385aec1bea301d060085fc4137e39750f48826442fc20e61185d932043e3e2f2d0725826cc7d726c819ca785dba99030de324408215419ca1f6504c98360c1446330aa440c5fc41bc609a50f528264c615a0c8905418ceb29e031fff338082ef410fd67018fff96c04177a09b6ad80c7ffc119a0bbd04ff8333c187e1f7f0ffb85b14147a09bd1c6f89ab4164e1f27045387ecc1a7608bb055d85b6c100e0d8706338259c130e2c913300958066bfe0deeb300c35e4771d4601869288b5c10d22e9eb500c5b1498020815070a8b244400a7c01866d826cc41756c0193628391298031fff1e6b91004177a1f7ea200c7ffc177a09ff0667830fc1bde38df04de82c9c3e4e08a7069d822ec1576080706c38319c12ce09871affc308c3dc60de30fd182e8c12f2099304d28bb8c780526ff8fff833d43dea389d055f48bfe10aa0a4513628351a69ff087118af8ecfa71ff0b11140e4a3fe180217f10630829847e7e0ca90b4849dfe2fe20afb05fd8322411ca2fbc9ebfc32a410f20df517608d6fc2e6a30bb1b3f89d243f1a3c3e9b3fc286c13663c01060085fc4164e1f270653834ec11761ebb073d85dec3df616bb04c887a4466020e610bf0829047d7208e11c4585dba6b7f17f104df8f0045d9a3fcd0593823941a762d83064449afe3ffe0ccf05598373a657f16b11b1148afe1b0e0b87069d85cec12760afb0fbd8de12617f1fff043c87dfa7e7f1fff043c87e5a6e7f1fff043c827fa767f383f1c8b8e4fa667f17f10be482f243d2209f1113c835ea727f313f149fc2ef42e7d313f85de82dfc1aae1fef046f85bfc18ee17ff065483334787f20df1e004b0fe1856172b063c83a12707f1fff04ff87e5c136e0ccf072f830fc10fe1f7f06f7837fc47bf0acd196f830042fe21f95133e8299c12ce0d67069d822ec3d76177b0f9d827ec6abd32df9e6f8837c71bd3cdf854a82654172a22551c6fc23b4197a09bd0f8e4837e180217f1059387c9c194e0d3b045d87aec2ef61efb0b5d8d57e13e20df10b68827444ac1315f847687ffc1af208c50692821a4147a095917bc820546b3e09ff0fcb826dc199e0e5f061f821fc3efe0dff0566832f4137a36c495cfc39ec1af60d3b045d824ec43a5359f9c8b82ef42e7e0b7f06ab8237c523d3e9f86d8827c25d3f081516488bde419b616db0f6d8a1d412b209b30fd9831cc731a0acb0495828ac19962f651af6829e24e3f0bf107258bde413660b2507058cb047591351f8592834224a3f175119da4e47e1a4a3d10948fc28f42d7a0bbd04a6823b41bc626ef072187d0c11860cc30fdb8344c2ffe0c0f06fa821e45c4a0ca91c848de142ef608fb069d822ec108e1fc70493835ec43de303d0b8f8b53c4b9e1ebe90f7c5eb41b620e451d45836324ddf0c010bf8893bc3f2208510b5b85d5c69df31b91e00493be11da0de310d782df42efa1f7d047e833fc2dfe17f71712830041bea087906548d9bc15f60d3b073d85dec3d2230110590827c26cdf0c0110378a6bc197e301d161d8235412f61fd50b9d82904138e0ae105da481be13c60a0512978f3543ef608fb052185cec11760d951a35835ec3f5e202f04c84a6be123e31af857a8973a435f1f6d04f18f004164e1f270653834ec11761ebb073d85dec3df616bb1c978250c1a86080f05ff8238c6442252f06ad87d6c163e09b3063987acc169636ec9297cf7542fe1392f9a088283c6c5e0cf5181782bd43ded362f84f18a0bc3dee0df5043c8e5d47a6e099106bb839844b9e3fce9417c5bd4605f0879180e480be1cc23fcf8692821a44d5a09591b7c87ecc5ef21ec3046587b2c2db63cbc92e7cc84c6b1629cf87258252c1a960b4b04d982ecc3f660c73058d8336c18760bdb048d87d6c499f1f6d04f18ed3c3fda09c31b438238c1ada1f2313704ed3e13c63587065185ab46e6a08e296a7cc07461760af518a74e53e16220d11140e4c53e13c60a1f1e9b8264464260daf07308392c12960b4b12b1826cc17660c73073282c6c19b616cb0fad8304c795a290093c7c98f419113b8f8fb68278c3ffe218f06a187bfc147a0bbd05ff82934456a0ae290c7c23b43ffe2d17116b827fc3f2e09b706678397c187e087f0fbf837fc646e1f8d06268e6dc19ea) (ReplayFast.packedGroup 6 0x1f6d0f59837cc163632c9110e8b45c15c60b5b0fad8236c7c560bb30639839cc10960b4b0505833c411e208b10510829646b6a16c304ce8f642871308010fb68278c10da179304298338c1ab60b5b0fad8236c13660bb30639839cc3d660b1b0f798326c16960a0b1964888744dba0cf10fa0887d41182085d052c87fb415ba09dd047a5f22613c60c130b56825b4a112221d05718356c11b609b3073987acc14164f08a844c2c6c113609b3073985fcc14e64f0999648960aee1374f1351898424a2121fb306858232c3d9609ab060d8dc7415ea0c4f06548dd0c1a9a5c093eb882c3c15864609051e82b8c1ab609b32778544263e364230b084c336c2db609b30fd98356c3e367c30bb04c278c115a46311616518263d86088f05e8820141b0e0b87069d85cec15f61f7b1225570263eda09e314918338c3f660d5b06798342c11961ecb0555826ac1836091b0b6d85f6c1366371d058d82a6c15ea221d06279f5c419523743058793bc417c608a50f8a927c414a6096d0b7e85ed43d5a1fb50ff68377410320a190bb2527c613c6086d0429838b45306175904ec8c4743ec14ef184f18304c11a616ad04b68378c6e06092d2ee88b8843e2a3abd04c98219410d2085504d28223ae9e30d2322b88223c9ae20c4f06549f5c41a9a77710f618a48c3f660d0b04d58246c2fb66c70bbb8c278c195237430587834949d6229230fd9826ac2db61f150b698304afae309b90587832a46e854d71857a8848c4e923ec11c79515c6f4e209b90f5c82c3c2e1e0ca90b528f804ece208bb0bc385fe4181a0bf8bb38cf804117608fb2338c2f441be17a7186a696ec4db6229230fd98342c1356091b0bed832a4d8e30bf104f19aac4151e0ca32c388314ccf81587185f887db412da1ead06848f644194a1f150642828f42dc6337d06ad831641366099d12c256ec613c66db1149187ecc2db60c130f9182a3c19526ab0b6d8c2b0c9b630bd104028361c170e0d3b0b9d82bec3ef649b1991095f02e36309c30f61906c2c3630bb30f95506c63eda09e3045185c8c62594eb186918358c71e609b306ad8e9f4b5630a8f3558c36c4128a342504f854ac6132a3975065482bec1cee0d3b19648361c3d6617b3053985fe413661fb307398223c1ab616db044d8887447760ae2b798c5fc42ef608fb069d822ec15f60d7b1ac156cc63eda09e311dd8328c3e461fed0609830b42e4a3c86b698c7db4c26209e2ba98c7ffcd8621796b298c2c6c3e3609b30fd98286c2db63c62b898c3534721257c0b098c328c3e46397abf18ccb2451755e3197ea8848c6caa0ae3050d8a9847af546318b91832b412da6a31850d8246c13661fb3058d908c62eb67c31910e82b8ab8630af50b8b5b0c6177a0956a618c80ec15c5743184568f55416da221d050d8246c13661fb3066d85d6c52463d7b05715ff462ee630f30fb95bf46115a0af515458f2cc577647d199648d4aaf7a309e30ff18204c7cc14bd1864f8277c7cc153d1869d85cec15f61f7b2be0577461a8e0b47069d822ec15f608fb2be0517461bc60afb0b7d827ec1a76173b0f5d85c1c190e0d6705ec8d4b452494ed18fff82ef42f2e1eb70467820fc187e62d138b052b461d0e0847073c82512c5a372e10fff905843fee47512c689234410de78d13de099502f1a37aa134485634672ea52410f7d523463ffe3c790fde8e37c2d8a7a61067a9a244b8a20def061185a94d6a147518b5d87aec194e38deb5a8c30042fe238df065e82c9c2e4e1f2704539e9841a76173b045d82aec146a0c35073d8361c1a8e0dc7063382d9c2f760e0704a387bec12ce09872948821543dc620e314b18acf413ca1699041885f247e0a0aa10520571461af27050b628c30042fe20de306d282e9419120993058883244c5822ca0b828c7ffc147a38df065e826f4164e17270f938229c194e7a61069d85cec11760abb0f5d828d4186a0e7b06a38371c18ce0b6707038311c104e1efb04b38261c2d760e792f4882dbc3d722413068f8838c76c55e91860085fc41bc6529106d282e94191209932d6082c441b5a52c10bc654a46180217f106f1821542dca0ae504c9832243f8616e11018832448d8224a0b448c7ffc14e20e7106b88f1e43f7a38df04de8cb24164e17270f938229c194e1eb306d985ecc10e60a73069d85cec11760abb0f5d826cc17661fb30639839cc1cf6080706c38351c18ce1ea70fb387bec12ce09870b5d87c2c1596092b0b558286c1bb60d8b0f958342c119616db07158226c72ea2c9125f08f4dc3dea0abf3ff09f784ddc20c150fcc85e641bf20af90561829e45d0e1ee2bff0c7ffc1bde0c79061185a943dc60855069187e8c10ca0d85068f52f863ffe086f1aff826e4b0420deebef0c2fc42fe21f6d043283794db82085506b6836946d0e2a510f56832243fda0d0905ae87e2485820982b770c2fc42fe220050592834242e9226c9064485f842dc20c90b970c7ffc15720c9505dc836e42f726d41043790f0482c21ff70b628cb241ce21eb30bd9826cc3f660acb049585aac119616db164887ffc71be0cbd04de82c9c2e4e1f270453834ec2e7608bb055d8201c1b0e0c6707038311c12ce09871aff837bc1cf274c11db18347ae2c31fff3f3087fdc82c334111c6f5f986b3425c61067a87ffc3f7a1f2f36d08e37cf4c30b270f938329c1a7608bb0f5d839ec3df616bb1e9b57186ab423c790fde8e37c2d8a0b270f938229c194e0d3b045d82aec3d760e7b06c38351c18ce1efb04c385aec72ea1fff36d08f4dc3dea0abf15dd9968419e20def07288308c2d4a2d62b6d0c7ffc10de09b935005568615726c20b2d0c33145e2e2c91161556686d9427aa10fff8f1e471be32c9059387c9c194e3cb3069d822ec3d760abf0f7a8e3f2f54338df059387c9c194e0d3b045d87aec1cf61efb0b5d9d082d9431fff055c8325498421eb30bd9826cc3f661f0b056585aac1436085b06ed8342c2db62c9136a0836644dfe0bb906dc821bc16de1fff1c6f832f4137a0b270b9387c9c114e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69f9851e8316293f309e307258352c5ef209b30fd98382c19b6091b06099b704586566f98bf8823b41bc62225256882194112a0c950b4a8339411ca0a633ebc89eac13260c890f8e82b0c165a0cd506865a3e6195209f10bbd823ec1a7608bb1adb5fde62ef65f79869d82c9c78014f798654940847801577986fa925e2cef30bbd06ab51de619523dd2bdbcc32a45ba660c1042a85dec174a0da5069d8feaafaf30d25043491d0462da3fa2babcc30042fe20ca906f8826443d820e491b11525e6f4c23c00b8bcc7db43fda0da304b482134bcf316f91cc585b8a9cf30a3d3b9c87b0c13867c79043283114108e0c47069d85cec2ef616fb24d85f1e63eda77b9066d85b6c13661fb3072585aac3e361f150ff68249411f20c59040c85c3c59921f6506549774410a977b984f18304cd372170f0fb2968e4188a0e0304238311c1a76173b16798351c2df60e6704d98c884500216ab042a824943e2969b98fb696ae43e2a2f790b55826cc2e960bcb058d87fb410320d03062c82ce410d20b58ad5cc7db4164a08f9265c831641c9609b3058d8a6ac1a061feca65cc2fc43eda08190ff487fb42e361f1b05d987ecc17e60d8b051d8342c3e620d0904d6890b43da5773985f88278cb23208e30fd98356c16b61f5b068587f2c135616db071d826cc17660c730f59830ac16361ef3069582d2c14f252390f8a85c94164a0c13068489d543da60e032d1c85c3c725630a31c6287d42b4731f65062287ce45e8a0a46a91cc21941bca0c450f7c8211c188e0e51182a5d0e6dcb20a3d0fb68278c99b21ec304e199b642e1e47d90725826cc16360cdb0ff68304c14320e65216c8bde28fb3321335ec8b324dbb16bd98fb68336c2db609b30fd985aac2f661f1b388c5b7663eda09e30609839949db209b30b5587c5485b20a190ff685c6c17660a3b06548b884bba25b58a76cc7db42e560b1b288c59b6618ca17e9216c87c545ef216ab062c826cc3ef26a98a16cc2de411f2098518ee8316299b35919047187ecc1ab60d0b046587f2c135616db071d826cc2e562cc90654837d45c425dd12dac85c3c18ca38ab23a082d62b6b309e33cac8364c18260e65149691d043e2a0e030587824942ffa085505218ccfc6f81795986f18264c2dca352d148b8321c1a76173b0bbd85becaf816e5985f88278c2ec61f23065182d8cb7320c1306c985c94f7321fb306858322c135617db0f8a88e6410ca0a650b879d264522e0d0904ca834ec15120e2d1ec885dec2e0e0e47067e87e942fb20e610fc4839441be17b99ac4c87db2b7331f6d066d85b6c13661fb30bb98392c125617b30f8d98a649531759986f1826e43d720b0f0b87832a41bea3e011710822ec11f657c1057d85bec1a76173b0b838321cb53209930bfe89a12b53316e51a965aa662e560984a54cc352c3e36221d1b7658a663fda0969062c830643e0a38c504d05d2663eda0d930b929fc643f66589986a582cac3e361fed04b48b21c3e0a0c58bf8cc2fc43eda0d0b0465826ac2fb61f1511cc82994160a170f0bac83424522e0e2d1ec8834ec19fa170705ec82c3c4f8616fd04348d614d68159198f8d85d6c443a08e2b88cddf04bc3151198ff68286418b21f7904c257866100209e3062c82d043ef208f904c087c543f820e6505c28818c182552198fb68278c3d660db30bd9829cc13660bb30fd9839cc1ab60a3b0b6d8226c443a08e30f618270c5c0a0c130ff687ab414ca35d4bbf4d9fa41bea47e8b3f4c2ccc722d47e9a3b485a541b2a1f95135f8a0043d8a0a670733834ec2e760d8706239fda43eda6769073b99ba41a460a45054787c8c19467d6935b49f9a43fda16c319e185b8c54aa32c8b374c2fc4d4626109288487ecc1a160a6b05758306c2fb6371d057a9f2241a6a438904b6822b43d5a0d093a24826cc1ab60ce3056187b0c2ff2088ebfb4c26e43d720b0f0b878d10c2f062042b3b4c35345c414769adb487b14722d5b69b3348e45ad6d30b1b044d826cc1ce60a731964882f2fad3221d071e82c6c2e36089b04d982ecc1ce617f304ad829cc6592327b04788368c1c625348bf34dd2a4a8d21f6d3b948cb24443a6c68b334c7db4ee120e7738a48348c86527729110e996a4ff52546919649b1a65a2e2b0319e187fb2a8d31eb30bd9826cc3f6616ab0ff58286c1a1616db1b8e82bd465b97fa984dc92aa4161e09b30bf987fac14360d5b0b7182b0cbb520cf1196494ac46e860c4f057a89c72bb530bf106c48fc1c125a0af505b6596a613c676093a5492aa4136617f3050d825b415a63f07060982b6c2db60bb30fd98256c2f6632c9168b8ac0c6a460da2a554c278c3d660cdb19648304c5a2e1f2304479f724151d74a9ac54826cc3d663b4319648cf0ab15309e307258286c1ab6096d05698304c2db61fb30bd98cb245b15772984f182c6c3e36384b04d987ecc15ea1feb050d85b6ca112210ca194c2fc413c60be3391485e4c18a60e2d149187ecc1a1609ab0684944a4e2530a3d0b71544a617e20d5b046d826cc1ce61eb305058cb2411e226b51f1582324111e0a8f3ee487c52e4531f6d24e4826cc3d660e0b058d8396c19b632c9110e8b45c4196088f37e485b8c3eb63e2b063982a3c1b460b4b3ee48a972df930bf10fb682b0c2d866d310ff682a3c3dba7dc9106d8d8b4f39208f11b08825b2fb9309b90f5c82c3c2e1e16a50fb288bfc8ba23974bce4c836c7cea40c90678527263eda09e30bf985aac14360d5b04b685db4115a1ead057a8313ca69216e3056187e4c3d8616c304479bd243fda3d8d06518cb242d4252b10547836cc6e860bb3058782fcc137208b10f8a87dc48193086507289312414896f49840087c6c11361fb307398342c14e632c912ee8acd4462208f0a9a4c2fc4443a0e3d0b8d87c6c11360bb30fd9839cc12b60d0b05398368c1a1232c91a915c52617e26a313084944243f660d0b053582bac183617db1b8e82bd41a6a7c8921c4825b4115a1ead06849d12413660d5b051e82b8a98932f4304025d1261002) (ReplayFast.packedGroup 6 0xe7939fc55ad610020bf1286294864c24a663518d7831641a1208212f2a50ad62fe20b090b5882c4418520bfb069d87eec1cf6177b064890cd43de148b586fa8f004164e1f2706539e9841a7608bb0f5d826ec3f760e7b0bbd8201c3df616bb04c89ad143de21ed1219ac374417c17d35840089c7cd3825135062c87ab45c2e0e6906b687f04185a0981311294862a26b0bf130929a7041a120a2d0592835b447322cf92ae0598d63e16088b0745826cc17660e73058d8336c18760e1b05ad820ec499d6c3584f18286c1c36091b04d982ecc3f660b1b066d82f6c18265b310f6196462806b0af506d75ff569faa0bcf056282aba9fab1ec5046287fbaafab09e3049487f947cc20e0b04858342c2e1609b305d987ecc1ce60e4b06ed828ec3e3609db1bb98887418263f07062c8b40c2e061ed30bf482d8c7f457ed58ff68304c650a1ed2a76acb3e43d6576d5987685aaaadab3d79276859b563ffe1f97043f87dfcea4a1f8d05268eb6c109a4925055c85f94182a09b90f5c821bc16de0ca90f7a82afcde4a0d1f051e98494fb2a0d2305b18328c3e46745520aa85d2415ca0b111af0935543e5a0d6d050d8386c13660bb3058d8336c17b65b30a6aac30a417f617fb0ffd834ec2e7608bb04dd82cec2e4e0c2728c285e3282ab6e550fd999e52bcab251f04c05b956100217f10fb6827cc1a960b2b0f8d87fb412d22c8706fc87c141ca20a590f78835042ef6268b0fa85d156100217f10fb685ac4cf2a1fb304f98352c16561f1b0ff6825a4590e0df90f82829641a825b150fa859e5617e217f104f18246c2db60c130616835b43d5a5b1506845f656962a0c3104d885ac4d32a1ec331728238c2f32280d06ad5a65617e21f6d3d8a8fc1c1a12549504e199a543f6608ab0f8d9df042f0966958400830043eda0b8b048d85b6c1c7626c91ac385f8410221fed044d839cc14e65f14aa4ac200418025919047187ecc1ab60b8b04d989b243d6617e1040897c5613020e4105208d88c127616e1069d9ed02f62b17f12d8ac2a2472120c88a58ac200417e21f6d04f187ffcfcca62e536f2826cc3e160e4b05d5825ac14360b9b06ad8238c13860bfd260a834244a3e0a2d0faa835b4116a16ad043a831d418260adb0b6d82ecc3f66169b0bd987c6c13021fed060c83772982b08010ba487ab41ada48a5057d85bec3df60d3b0b9d822ec1376177b0bdd87cec3e4e1ef128c287b441ba2362305e08344415420be9052c839a43ef2098104c2986c41b656de585f887db413c60b1b066d8b3cc182616ad048187fb412d209c32c8c8238c3f660b5b048d85f6c17660d6d1d62834ac1a120df90ba483944914a33e10f7858b9610020bf10bf887db43d860c2d2c8c8238c3f660d5b0fad8322c123617db04d9831cc1ada3b910f5985cac16360a9b05a587ab43fda0d0905ae828641512251f052c8261413021fa90bbc82f041baa1f8906ee839841c0661650588832246c460afb056a83744e449616586488bad480417e65840085e643f326c650f61830b4b23208e30fd98356c123609b306b6837cc2e561ead0bc287f042e616c65840087db413c667a504d987acc2e560b1b066d8b3cc2f0a0c13048187f043fda098104e18350411c6398b06fc59e963ffe096b050d82e6c1ab608e304e182ff45c4a0bf104768278c2f5a6aa506098234c2d5a0d6d0516834242e9248a5057d85bec3df60d3b0b9d822ec1376082706938219c3e4e518505d69cc142f196aa5840082b6c2db60bb30fd982fcc3e5617b30bc287f041302173104a085d042e9216b51c84922962fe20c890f6885b841b4a1ef118448dc52de4b0c010476836c43eca3df9123c8b8942ef61f7b069d85cec444a0dbb064c822643e3a0a41066a9da12ea4b1fff0f7a82afc8a4b279517ea888749ae20ae2a492c7e34ca0a0a0539e2584961c16090b068585c2c13660bb30fd9839cc14360d5b06ed828ec3e3609db12675c8961a7609bb06e05889613c60b630f918328cb7320c12a612c7db413c649f927e2826cc16360cdb0609839943e2a2cf304d58240c3f661fed04e1964629f8b09e30b558356c3e2a08e307328270cd7b20c12a5e2d3b1413c573c584f187ffc68222e2532a2823641a4a0869065487bd4c1823909055f85dec3ef60d3b0b9d82eec1b760c0735a294314a58a4ec5910e8847416361f1b0732826cc3f660ddb0b6d8ddcc182552c58400830043ffe31af2fa283164a4320be90bf48208416de09810720829043faa0d11055054316129649f905d982f6c6ee55f4584f182d8c3e460ca33dcc96e643f660c130bed8ddcad68b0c010bf8823b4136216b105208322415aa0dd10470837041cba1ee8b2a2c7ffc10de554106548b74cc1820bb917108e4242ef61f7b15cf834ec2e760bbb05fd87f1c124e1fa706dd9bc14a30a60452e4287acc1b660a73290c826cc17660e730bb182d8c19465b99050d8356c1bb60a3b044d8933ac08b17f106f185e34af0a0ba506d28d394132557858400830042fe20de30bd690a14cd0a099305d682fa41b2617490fe48b81419220ce1052082f0413020e6934fc82fc41c96310524fc54616180208ed0fea85f54106a0a410f8e9da161ba20ce11d1e59a16180217f10bd685e34850a0bad0fe482a8442020c90a142ca9ac4d364778ae42c2004180217f104d885ac414820c89072082b541ba20de106e0826043f520c19051e8a73c18b16f0586919ac143ffe0925362890c1416de0c65108e5ac1611da53053982c2f741cc5530586f18274c411543058fff82494d8a20b6f336c8319447fa08e2b282c30042fe208ed06f187ffc1a3e0db11a088b89419521ef530608b88472120abf0bbd87dec1a76173b07438211c1bf60bc7073c9cfe410de0bb937fc83914f6f20c6305318b36c12a60e530f8e833547d360a0d0f6883744151a0c891f6689dfadff317f106f1822542d2a0ce5047289eac13260c8905968d0cae7f30d25043499be417d255f90722821945ef2211d062c557e61bc60c6304c98364c93f2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f5d059997d72febb0df51bde57d76180217f1324e837d42f7a713117128e4243d2209911e6a8290c147a172f0bbd87deca78224670bf0839842d2a0d950f62834ec2e761faf044383a1c108e0dbb0603826e4923a665d3816835bc57f238feb32eda17413de0bd105fc8301412f20ac306d8926741a4608e32c8c8356c3f6609b3068582e2c3f9616db06f999e72d0bb0d790434834941cf26b4528628316417d20c450f9c8247cd76a0d6eb3cec27bc17a20bf90602825e415860db1374e926741a4608450471964643e720b5b0fd9835bc17660c8b0f6587bcc5a61499d860085fc45eea172105208c6d411c2388ab74ec386c12360d1b05d987ecc1ce60cab062d82f6c1a96175b2c8c836ac1a462f7505f48316414d2243313e18ed0ac93b0df50f488264479aa6f0d0521828f42f7a0d950b9787b1415ea71311c8487dec48ce173b0603924749a3a09b307058336c7cc2389d10919a8c4158638f3348e5347614360d5b13a485b8c7cc20ac316819a4765a2a09eea48ec3004138209e8a88ec7ffcfc3a4f79052f5f8763ffe4e1d27bc87bfa9c3b1fff230e93de43f7d661d8be09f7028c3b1fff350e93de42efd6a1da7bc9d072943b0c0104fa82644de1a7d75057093d0413e16c1d84d28288c3ff1741d8fff85e5c3d6e08cf041f9873415720c950f4a9b5042f720db905dc82dbc10de550d0fff8258c16661ec53276835e41a4a086938988b8947212177b0fbd834ec2e760a0707438211c1b760c0705e3839e4d68a7aed1f308382c1a1609b30fd98392c3e36221d062c82fa42fd20c45068f5ebb6180208ed0fff96c34147a6bb5068f99be41c8a0c3d0f8e87a6414ba0ca1049a593b63ffe0def348699fd42ef61f7b069d85cec17760afb05fd83a1c108e1fc706fd8301c178e08010fb687ffcef5a726d1f308382c1a16170b04d987ecc1ce60e4b0bd987c6c5086292328848276c443a0ac306919b4c41a3e0db106a282fa418b21fa9053482d04180a1fed04c085b4416ba0bc1125e5c9b6c4da0cf53a36589b63ffe384b110e991b4157e1ef53a36c2f445436331ab236c848c76162fd5056182b8c1a460bd13a9687fe4180a09790fd48351417d20c58bbd6c2fc42fe21fff05e88a86c66360cf50f7a87c4411220abf38169f8b4147a752d20d68336c13b609b307398286c2e16371506b687cb43d5a0c2913c7506b617e217f104f18378c3ffe532d04d98382c1796086b0475830ec6e2a672d345688e643e2a0d1f06b28259418260d0906c982a2413260c8906d689dfad15b1eab06d582ecc1ce616cb0bd5835ac17b60d1b06b687ab42d5a7a2cb396c2fc413c608a50f928304c1a120a11106454cb6159616ab05d5825ac14360ddb2d16938b2ea5b1fff0618836c41a3e09790bf48319417f22c3f0fd4826cc1c960c58bf16c300415aa4f413a16538b63e2a0d6504b28d9c41ada7a2d90f88d7c2b45b09e306f1822943e4a0c131f838234c1ada099304168288c1a19742d8600823b415aa0cd5052087c7413d2383105505c0b610021fe5050a8f98414da0c6d07058242c1a16170b04d982ecc3f660e73072582b2c1756096b06ed85f2c18d60ceb051d85ecc3e36284304ed8b824443a094104c082084182239bd062c58736ca1a1fff0f97954343ffe0963059987b14e89a713117128e4242ef61f7b3a10834ec2e760e870423837ec9dea0def2246839e43fca0a15058a8f98414da0c6d07058242c1a16170b04d982ecc3f660e73072582b2c1756096b06ed85f2c18d60ceb051d85ecc3e3609db110e929343dea0abf3b26821bce29a5919069196cc41a3e0db12c865c5363eda09e305b18270c3d861fed06098240c5259764d84008a10c10d20c592bea82084bb823544a526c7ffc13227d751e9b83984157e086f04348b8246a89744d8fff85eb4cd1a3e6135868342c2e160def0fd9839ccd21a67f50f8d8a48ca21209db0bbd87dec15860d233698834ec2e760d1f057d87f1c10f60bc70713836c4d31a09913eba8f4dc17a2355b04d287a94bde9698d8f7a85fc41bc617ad05e88d56c134a1ea504c9832242e5a0dad1fc859a363ffe448d348699fd42ef60d3b057d932343dea0abf208685a9417a2355aa646c7ffcfaea3d37208682afa891b1fff06f79edd4b61a6f0d04c89a3e42dc20ce130865fc361cf623e115cf5bc3612763445069d826c42d620e7b0bbd9d5e2b61b0cf5336a5ac363ffe1715068a8f9841a161fb30f8d93434ca1a1f2ea686c7ffc4b16550db810837faca1b0d99373a5143614ce3109183056436dff20e44b486c37c413e216d104e898436136232bea086c5fc411da0de30fff94fd419ea209d13a48286c13660cdb1e9d87cbc42466a3106919b4c417a271311c848b8846ab60d1f0bbd83654112a09a50f52834ec799a0993064482fec3f8e176706d6828cc856a083d1b3159fd612763445069d826c42d62177b1a30837c2a7eb1fff3b3a85eb417a2713117128e4246ab61f7b15cf9d084134a1ea50b9d826444246087b05e38389c15865ef585f085cb444914ef5860085fc411da0de30bd682f44e2622e251c848b8846ab6177b0fbd826943d4a0d3b0b9d8264c19120bfb0fe382f1c1c4e0dad0b588b28412220a41056a91dd42e5a0d0d071187c7410c617d50bc651dd63dea353cbdbac7ffc1af241752cba93de4157e1ef521badc4c4faeb177b122e823eadaeb2ecd1e0082c9c194e0d3b0f5d839ec61f959758fff827fc3d7e717597128e424573e2262a0bac5cd415ea4a752b3a5b9d63ffe4f793b3acf4ec3e5d5675bd3a890942f7a48b4bd3ac7ffcb4eb09ff0bde832ba94eb08ed06f18366480ea1f4304618330c1a260a6f04dc8349410d247b50b8f891e42ef60d3b042387f1c124e21eea03ad22d43ffe086f336a826e41a4a086932da91ed6978a55b52fa294ed2d76b17e906328bde418b153b584f18c6bcad6a4c250f5682f8c185a6c3506b6556d65faa3a7cb2dac7ffc1a3e0db12810827c46d82177b0fbd834ec2e760afb07438211c178e) (ReplayFast.packedGroup 6 0xcdb1cba82f3cda624c810be75484e1b321ec524719b04cc8261756b609dd04cc8260c0eba09d104c1bee641386949004a882765e32009833dc129a276d200994f8c15ea4524a009dcf8cffc72dbb196487acc2f660a7304d987ecc1ce60d5b0b6d8226c443a45a2b9f1c2bd46b7553e38bbb82bd44e92279510918286cd46209b3066d95b8acbc70a2906948f98419ee0d0b0b859a0f43f660e730bbb87c6c5246510904ed82534adc76d310fbb8c76cf5c73c010f9e82c9c2e4e1f273d30834ec2e7608bb06a385a9c134e0e0706238209c3d4e1f670f7d8259c990148e38600823b413520da905d485ea415ae0b8f06a787b3c1cee0d293bf451d8e19526362bdb1c30042fe21f91042887edc2e9a34eeb1b1c30042fe26563042087e4410a21fb73fbc82bc2cac7716306a7825fcb2c7174d3fbc8dd34818171638bf88378cb8c6767d0612828941c4a175f0b8487c24122617130ba69fde4818209f1233887cec13626103045d8e902b8c70c010476826a41b520ba90bd482e3c3d9e174d0bde8243c3d8a77e91f308342c2e161fb3073987c6ca212292304ed8348cda625ab0add1c2fc43eda09e313bd834244e0e0ae30671904f43d861fed060985d7416ca292ca2d1c2b8c477616e2acd1c5fc41bc61f190fd8824441a8a0c890672882cc13256ea3860085fc43ffe17810fc08318414c20b970fcb8395c7e7e5082a951c7e34149a0af504768378cd146091d068e82a4c2d260b970b5b9628eecfa17f6b451d650c14521fe5050a83454162a3e610636829b41c16090b068585c2c13660bb30fd9839cc1c960acb05d5825ac1ab60ddb0be587cac18d60ceb051d85ecc3e3609db371187ffc3f2e09b706678397c187e087f27ee87fdadc47087906fa9d08cd0460d4f06ef825fc57167f7923388fa7c3dde0e1f2d988d494b8471f6d04f199d0cb2317423860085e043f020e570f739608e810628feb411ddf0c6f8a4fc33fe197f0c804717bd05175ff0e2f7a090eafe1dc1f42f7a1ed6a7e1c5ef4105d77c38bf88378c443a51c30612828941c4a1fd705c785a7c2ebe17090f848244c2e26278b3fbc919c47d3e610304778207c12de5b310bf48b212a3870c010bf89530c2eae16f7073b8303c78020b270f938329cf4c20d3b045d87aec1aee0e7b0f7d85aec13221e9107308b824729e0b76aa61c30043eda08ed04f19ed0c1aaa0b55049a8331c15760cfb23388fa7c15de0c1f2d988238cce8709c30f619fb52f6870c010bf89cd0c10826f02b9a1dd9f4180208ed04d4836a42f520b8122218223ce29a5919069196cc4b56159438600823b43ffe504304d4836a4175217a90bf382b5c171e0d4f066787b3c17020e770bde8243c3d8a0df5043c832a4eb3244432e21c223ce8720a8f06d89aac41a464e78a221c2f44744646710b528af0a90872a4b0f688e242a0870c01047687ffcdb060d5505aa82c5c146e169f06ef830fc2dee5b838654837d4126a17470663834ec15760afb067d95f02db071fff2cc187e5c136e0e5f043f9e60eecfa1ff6acc1d800c10f20c010bf88378ca9060dcd05e685f342d2e1f3704bf82c4c3e7a3c01059385c9c194e0d3b0b9d87aec1b8e0827043385aec4d120a410fea88232a90717bd060085fc4fe0657030630829841cae508386fa9820e15224083afbc839eafe070c010bf89bc0e3f2208510fdb8d3baae070de33d818324cecf97b038bf88378cecfa0c250512838942e121f09048985c4c105e1ec506fa832a4fef2467104778fa7c103e610304b787ae4c8056103860085eb42d7a3c01059385c9c194e0d3b0b9d87aec1cf60a2706438311c104e0d27043385aec1322172d18528290415aa1ec116325900e18ca17e92401828f4fa6a21aaa401c349410d24bc535da5800e180217f106fb89e2c3dce17570607821e41bea37c50bde85af43e7a3c0110ed87b14164e17270f938329cf4c20d3b0b9d822ec3d760d770fdd839ec1a8e0dc7051385a9c134e0c7b07038311c104e0d270f538219c3ece1efb04b385aec1372397504c887a441cc217e11ca7830041bc617ad05bb94df469ea30ad067e85d4c14260d9306a98892414820be10fea8244416420a8905d685e347e0e0e631d38932041366177705658a402a6fb0c0106f185eb41c060d8304698284c106617d318a4829042e220ad5047087b042e92172d19f88b19499021f7712809db544731767d84768378c3ffe0871383e8387416fa177d047e87dfc103a0a1d323e8c2fc1a9a0ca93f8688afcbeb9647d842682bd490fa587d8bde85cbad0fb0d153d9e521f63d8a563cb83ede0f43d8a0ac50fa292ef2ff7b593d0fb657ef617a226fd0bf88378c164e1f273d5e834ec11760a2318ea52ef6bd7a6d41060085fc42f7a0caf05e785f3c78020b270f938329c1a7608bb0f5d839ec2ef61efb0b5d8c8844a5e0e3513ea57af6199a2424b75ec7e34109a1fff2d3a9c0f2cd7b0ae31ebd85b8af57b0c010bf882c9c3e4e0ca7069d822ec3d76177b06c387bec2d760af1055887ac419120a41047489cd2d17b0af5231e958f4f67a279517ea8c62c3f661eeb05f58366c17ea493d1ebd9c4a2f67b1f6d050a8f9841c16090b0685826cc17661fb30f4d8356c1bb60deb0f7587c6c17ea493d2c9ec228cfc7a1feca49ec7ffc15c6413d12ea82cf2827b24870fb65f8f613c617231ebd8304c15fa23a4ab1edf0f47cc2623ca31ec336c13b609b307398286c2e163e611b2a588f6473a221d2f185f0f61a16170b0fd9839cc3e36292328848276c7af5783d85869bf72b07b0d4d381e5a0f61a16387d12c55c0f66c8a3ae3065488afcfe1a450d288e5bf761a9a77dca7eec7e34efbb364504768378c3ffe0ca9115f9fc34a042450d2d6e85d0c19860c1d04ff8dcfcf4ea0df538988b89472120d9904c887dec7a6e0e610b9d829bc180e09b9248e936c42fde7b750434834947cc257d51aa256b7611da0de30fff9447418fa0b7d0bbe823f4132e0cb705a787e7c17be0dbf0fbf833fc103a0a1d185f92874197e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70ab05fb837d4f4c2397504c887a444e3a17af073085f84a15632c9105e8a6f43d5a09b318de8382c6ffa09d8b855c35349ef150ab85b68ec0463a140ab8bde82cbafe574f2b04e285b14ca814f2b8fff9eb2c3f1a7d2b05548379c11ae0d8f0fc78253c199e16cf33158e45afa571fff38959e8ac1b8a0a1705eb8263c153e0b9f072f82d7ccc5624d6b895c7ffc17420ae705f38385c1a2e0a970fcb8295ccef2662b84b1918ae109a52a2bd15c7ffcc8561eff04ff87adc136e0a5f061f87efc10fe1f7f0ffb9abcc12c660cab215d872c12c61ec5042697e2cf39673cb3fe585b3413be6dcabfe5d1f2cdb960c97059b8393c1b3e0e7f397951f2e122e08370bc78327c127e72f2b9e5c364419ce0cd70beb85cdc2f6e72f2b6e5dbaf4132e0cb705a787e7c1b7e50cabce5cad144e8a2265116d823dc101e72f2b0e5c835c51ae0bbd050785cfc18ee0b7f27bc55b2e787e3c0110ed9dbcaf597080105f887ffcc9960c8105408302414121eb706db9d32c99970bbd043b5d32e12c654cb857a92e2ac9971fff386587efc8de61ec50bde824bae1970af535a55432e19fe4252b065c7ffc3dfe17970fcb826dc119e0ccf052f8397c107e0c3f043f950cad697644b28f99ee2ca8966541046282d14dc9639173a988835c51ae7af305de8283c167e173f063b82dfc11be4fd50f8f95de47afe0e6eb725c7ffc13fe09b706678397c187e087f0fbf837fc3fee23df06f75492e136e0ccf072f830fc10fe1f7f06ff99bcc3fed544b8fff927cac8971fff04b187b149096331104675212e3ffe778b2fc592e2c3dfe17bd045757e2e3ffe083f0bde830baef171fff052f85ef43f9d478b85de82cfaf7171fff046782ef4139d4b8b8fff9762c1bce08d706679c22cff855d8b8fff99a2c2f2e1f970f5b826dc1cbe0c3f043f9c22c5faa27951e598aeecc0e636552a198286cecfa09b3358587fdacd174a8b05d082b9ce11617bd040b52a2e2f7a508b34459522ce1160d9105eb820dc166e0cb727855522e19ce0a17048b8325c132e710ab445c315c176e708ba43e981caa1171ed70b97834bc195e082f051793c2ee216630b398587b14158a1f4525de8fcd2d6170e0b13038d4aae61768bd3a1885b5ac617080105f89cbcc172217910b6b87b14129a08793c855142e19467b98bc85dfde456661f712cf982d5ae217080105f885c042f421fa10430838041a021ff1040487f9c3d8a08793a1882534fef265311599967cc2dce700b050d8246cd46263f304d987ecc3ee20df3066d8a48cda6208b0b805c7db416da2c630b5682b6cc2120bb30be5831ac19d61f9b04ad94fcc16ea0cdd06d188804690d53f3904387db2c7e70a1b070d8246cd46209b305d987ecc19b61ef3149188eec19a159f38654919c4916949f3852f82ef43ebd51f38fff99de43f2d41f3afde87e54152a0995112a89bf2ede70a9504ca88952cde70acd20b051bce177a0d7ebd79c2ef417fd5af385de82bfad5e70dff0fa695b52e5e70b33303954bcef8e60a0f10d2834a4129a08792679c37d489e67bc13279d25e41cdd44f3860085fc465921eb306d985ecc10e630bb04d982ecc3f660c731e5982b2c125616ab0f958232c2db60e2b14f3829c41ce208d904dc9608443b63c010f9e87fbc18f20b270b9387c9c194e0d3b0b9d822ec3d760e7b06a385a9c134e0e0706238209c3d4e1f670f7d8259c2d7639752640826443d221f1f12649b202f8e708712c1e571ce3ffe09ff0fcb830fcb0e60d2905a6929049da158738ffb87d34e079487397ab821fae0e71fff1c8b8333ac0e7096329519fece3ffe6ea320a9827fc136e0ccf072f830fc10fe1f7f2a19976ccda82767d320987fda876717b326108a10abb676433067a87ffcecfa1ff706948aeec4f2a3b0b17ea8f2cc4e927fd1050d8386c12360d1b04d982ecc3f660e7307058262c1496174b05e5830ac19b60c3b0f798222c109616cb069585eac1ad60c5b05ed836ac3ffe094d24a987cbcc1260def061a830043ffe0a3d1e9d828d4157a16e3057182c9c2e4e1f2704538329c15866d31069d85cec11760abb0f5d8347c120e0d8706a38371c190e08270f5387bec160e09870b5d928cccc6616a50fb483564180a1f191806598ce3ffe086f0fac8a82c62667432a519c5fc41bc6098307418f98c1ba62505138285ec4191174339bed89dcaa867767d1f9d590ce3ffe583306949e60ab0671fff31699ff4c3e5e1fff3b3e9004c3fed7fd386cc8253418021fff051e836f47a760b270b9387c9c194e7a61069d85cec11761ebb073d85d1c2d4e0b6706238209c1a4e1efb04b385aec15ea2749049a8300c72ea279517ea8286c15aa1e91129d85b8c15c609b3052082b0c1a460cdb2cd19b4c41a3d62d38fea82bd44e927fd115dd89e5476162fd51e598286c1c36091b04d982ecc3f660e0b0525830ac19b60c3b0f798222c10960d2b0bd5835ac18b60bdb060087ffc92a61f2f34a99824c7a760ca73d3087aec10de16bb15058aacc14820e4117595a54e3ffe6152a4a9c7ffc8a4a7e3130a9dbf743fed415384768378c10f27c53048e83474152616930b5b9094c94a60d292c515294eecfa17f70bde9004c2e5d425384e29628af8a70c0104769a24c1aaa0b550baa828dc2d3e0ddf26c9834a41a2a3e610b7b8382c1a16170b04d987ecc1ce60d5b0f8d8276c1a9a0a3d057185b8cd9260d2336988371c183e0d3b06d887f1c17194d9386fa828f4129a17bd049a828bc2e8e0cc70f62834ec15760afb067d8e5d49d2640130b7b53a4e8ce23e9f05778307c15ea55b4bd49c378c158a1f4505778307c17a2090d070689ee41446250cb649c2b8c2dc623bb056182bbc17a2090cbc49c371ca7a20bc6b449c37d48ec652133fe19024ac1275ba332d05024e11da0a3d0bde8df146a4a16bd0f9e8a434195e082f0f6b834a43e3a21db057a89d24164e17270f939e9844f2a2fd5050d834ec2e7608bb057185b8c13660d470b538269c1c0e0c47041387a9c3ece1efb04b38e3cc129a) (ReplayFast.packedGroup 6 0xb270653834ec3d7617470f6385aec126a57411fb65c51e180217f12e438318414c26082af23c2fc43eda09b91dc18a10c41b66b691b168a1b43f660cf1047887fb4114a0d0b04d5830c4705a1f1512828a9ac169608c90639834243eb60d891ed65c11e17e209e30fff9721c178a17c50fe28305c2fae0e8f06c78327c3f3e0a5f06af9512c1bea6d750f4f9a1ac2f7a1fcf38c3823dc147a3c013d3085abc1372256d145893b54659171878fb683334ad9657790fb785abc1372086923a0884742d5609ab2f3c826cc3f6609c3058d8352ca2121fed0f6e83162b90f08ed06f187ffc93f60e1d048e8347416fa177d0fbe823f4132e16b705a787dfc103a0a1d146b8258cf60e0cf504fa92e2c197d7b07b683832fcff66686b051e85ef4d1d6172f3b3e963ac2fed6d07b4fd883f414860a3d0b4a836543f2a17bd0b9782354d2822ff50fd7826e4dc0e43750bfb5b81e180217f13c759ff8c13de094d049a87f54c6d60d3b073d8201c1b0e1ec71148826443d2209b5057092474105a0a411b1182cec3e760cbb0ba482c441b921fc90b9d822ec15760d6f041387bec130e53fb06919216c1b1a09790ffa82fe2a7f709e3057198424a2120d5b164187ecc13660de506b285f6c4bfa744906095a7ee3d8a587ca4fdc30042fe21fff3cbd8210418821f9104288314414a20ce7066b826dc3f6e0d8106fa915eccaf66cfb04e287b142eae536b0f6b5b3ee2f7a1ed7046a8f0042d7a1f3d059385c9c3e4e0d3b0b9d822ec1cf6177b04038361c1b8e082704b38378ceaf67fe304eb82534d83a0e0d04c98c984631a1ffd0f5a827a41322099505fc5d5ee2eae0ccd3360595eee9960936a2bdc2ef418ed797b840087ffc8cf61f0106f38245c2f2e0c573a988258cacf60cf504fa999aaacf76d752a6585c5a8cf71fff2a1d827fc119e0ccf061f970ec12c6423b291d82354d282647b0f978cbf47a75647b860085fc411da0de30fff836643d8a633b3ff1837bc129a0a3d049a85f743faa673b07118397418ba5abb2d9d8290412760b3b0f9d834ec2e7608bb073d87b1c1c0e0c470f7d85b1c12ce1e91114883224166a0dc90be482c44136a1e9906968264c8d760d1f0631835128d770a0519be9f2eab57708a90b948e5d46c460afb0570820c4e4497cbb860087ffcb6760a41049d832ec1a760abb073d85c1c1b0e09870f4888a447a7a09791b11821bc2ff20b1104dc824949675673b847687c7468ea087cad9dc2b841062329ca59dc2dbce7822f2ca99dc80146591633b8fff87fdc19520ccd3eba919c4126a0def051e87b54e07a09e320358356c13660c2b0b75827ac16360e5b066d82fd4c8d60be30b9287b0c115a25d536cd8223414f27178a91dc7ffca9960abea11dc33d43dea7c6aae1dc7ffc1bfe08cd25209c582a87773db3dc58835c527e57db1c8b82ef42f7a0aaf06fa9b5d4137e77db05079bf44a5e577db86668b1aaafb7391705de85ef4521a7fd535edc3334ad954bdb84fa90dd2e7b708010fb68258cb5b60aa90b5487aa42f1e0acf30ed827143d8a0ac50fa2829dc1c1e1f0f20f98323ac3b70df536ba8213c15ea3b0b0bde8383c147a3c01062c9e9845d155adb86fa9cb6c2f7a7aeab96dc300411da785b06aa82d542eaa0d3f29ad82714158a1f450b7b82bbc183e0ca905e88378cced20d4d16648fa7cf1265dd13d4985decde62266b069d8ccfc13263f0b0bb38318c5b69535baf2d85bdc19520d4d0bf8824d4147a174704638331c1a7608bb055d82bec3f8e0d7b067d87a449d266c5b056f5796e2fe217bd04a6828bc126a7fe30ba38231ce7c60d3b045d82b7c15f61fc706bd8e5d43d226c5b9148832241b921fc904c65916e1af60cfb2de05e16e2f7a521b0b9a97e6a90b717f1113183224167617b10488896d2bf3708ed06f19b5d4d28217430fa18230c19860caf0f6282354a236094d049a828f4f336597506075b66e74fa0aa306ad826cc2dd609eb148e5e66e85d67fe30bf787f54ca360a6f04dc9ada43eda09e33f8d8cb242d421eb306d98f50c13660bb30ff685fcc1c960a1b042d8356c17e60ae30b718328c3dba17c30bc98316412da1fa90f56822c43ee20e5104868803410097f1b8fb68a10c41b63b830fd9833c411e2314d0ff68d8b418360e510618826cc705a090d1b818cdf45ef20dc70b8f82194d801651b8ffe8278413220e7b069d82b1c166a636aa88dc3004132a0ca91cba8303c15f61efb3ff1834ec117617ef06c387cec129a3e0d21208b0eaa43754cb0f5f838bc3d8a66eb0f7b9ff8c2dde094d18ed89db4147a65eb24b5941ac659216e30f9e8f004164e17270f939e9841a76173b045d836bc1a8e16a704d38381c188e08270f5387d9c3df6096704dc932047056337d050f597aef3d67ae3050f5e7ae3eda337d1e009e984806a09b917969ada465921eb31ea1826cc3fda0d5b1f4a59bae199a7f792cf95ebae180208ed04d4836a4175217a90f679a5aa85d77c3d3c75888741636089b04d9839cc2fe60a7323e85e3aed1d658eb99648c5ead1d71eb30bd9829cc13661fb307398356c2db6089b335e53dae18021fff0bc087e04172e1f97072b96d04102d4b6b86a69210c1ab1536bacb58d00ac6d70c01049d82bec603a0a4104bd82b842e7609c705da515ae3f2a24ab1910565ae4506177ab4b5ddfa4121d496b8f5985ecc14e609b30fd9839cc14360d5b0b6d8226c443a706ab335c200417e21f010704909aad4d70a4d042688d1464ca0bf73ce5509ae97161716be35c7ffc119e1fbf0bbf9762c157d546b8ffe88fd2c8d709e3060985c8c4b81586bb34587cfad0d709153f95521aecc3a0800b835d30c42dc5506b86ad8c9742eb5406b85719c6c42dc55fab8fdc8fa2adf5716f536ba53eaedb560a29050a82c54f7a20e0b043c826cc15960df524bc85ebc13b20e61204182642db5745ab0fc682934109a703d05fb516ae81561ec5043c828f478020b270f93834ec11760e7b0f7d9daac15ea46aabb55c26e42f5e0df53d3051aae17e2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ff78600823b4894e0b333e7b98bdcf5ee09a905d4821e4199a0df52e319129c12c60b330426839b418da0a6d32fb9b88c189d65f784009129c2e6a08d51ba1834d4fe8e0b0f0f6a8a10c1aea486b04ba8384413020e3906348250415b17af7b7bb962dab5ef6f7738ba5abde894e0b3337bb9f0f4b07962f7b7bb839dcb66d7cf7a2538258c16666f7736a0923dc12ee0e771f4587bdcd4d67c52a47bc300411da5f7704d4836a496d6090eafbbd575cdeef0c01047687ffc18aa0d5505aa85c74122e0b17041b828dc2f1e0c9f0b4f8277c1bbe17df0fef830fc127e0d3f24bb834a42dee0ccd37db525de10f244a704b182cccecee16f705269531c2e6a54cabb3bc3334b705567784f187ffc894e0b330434834948e820959072582d2c13660c73058d87d6cd0ee36f904e187b0c1bfa0c131a5e8f392d0ef09e3225382ccc47320e650bac8304c795a3ce4b7dbc28a43fca0a15068a82c5497a20e0b04858342c2e160df504d982ecc3f660e73049a8392c1ab61f2b051d87c6c13b60cc7055d833ec8ce20aef20119129c1666683d110e831b47d3e54e7060f55ade17e258b704848375c113e179f04af90adc1a5277db047b50ade894e64b70fc68293458d608f6ba5bd129c16667046b25bd129c166608793823562de3eda77db3f9b82fb43d2e08b7043c9575afe6f7737044b834dc149e7e36bb9bc7db4b66e17ed042b836dcfc6d5b3784009129cbc6e6d373f1b82a0416ae0d2904e2948dada6f080122538258c110216e71132834a4894e09630599821e41bea6d752e63999aafc6f08793b6b578de100244a704b182ccc1d0209e70fab829dc4e8a0d29043c9cf6ae46f17bd0b6b548de10020bf10fff836441722179105738235c17ae0837059b832dc3d6e0bb70bde85b5c10f26dd7225382cccebae1f710bf98202c141609b30fd9839cc16360cdb048d8236c443a706b067a82bd4daea0e36b6ebd129c149a75d7bbed82d5aabaf1f6d04f19129c166676d704f6837b414fa0d7d0ff18217c15da17e327d59beac117d76d7840087db4894e096305999695c14aa0e5504aa82a7c2dbe0a3f048082c04caae77db11a29b55cf1ae0cf523635e35e894e0b331e00837d4164e1f27069d822ec4e920e7b0f7d8286c1c3627431cba826cc17660e610f488382c11d60cdb06b5832d42fc2261106ba5b55e894e0b33066f85bd4e98d6557869483454162a287d057b8382c199a0df504d995b2c2ee60e4b04d0828f42f7a3c0106179e9847c8a0958ad2bc2fc413c644a7059992e5c3d9a09cd05cf831fcb72e6b9705268271412da0a1b048d826cc3f661eb3058d8352c2eb644a70599837d42f7a092f19648fb4c780209b93d3082ebab72f0d2935cbdc2ac13ed4b978fb68278c894e0b333b0b8250c1a860b4305af85bb43dda6fab0b5f9aa5c12520d29050a834547cc2080f070583334136656cb0b79824ac598a0bef0f7c85be41cd21f50b54bd129c16665ec706fa9f25ac52f44a70599895d2f92f44a704b182ccc147a17bd1e0087cf463b608e3045782c9c2e4e1f2706ad82d6c11b60d3b0b9d822ec13660bb307398351c2d4e09a707038311c104e1ea70fb387bec12ce1eb30705834ac1416411735358203c659230b51f159e98472ea0bef058f8253499014117866695b2c17de77413d30831baec2f78e7046a85bd4b42e4fc336ba5685e180217f106f19129c12c60b330f629339cdaea08250612828941c4a1f092b73833dc4f167fe3047782534147a3c01059385c9c3e4e0ca7069d85cec11761ebb04dd839ec2e0e0d870ba387b1c18f60c870b6385aeca8d609350f5782cd43faa09b9052082b8410620dc1054882ed43ff21fa90b8882e0c15861f390b7182fa45f8556e78666832a478020c0105938329c1a761ebb073d85d1c2d7609910f488ff7412694ce78514834a4c9cd54e7a2859708ac9cf6d752cb1833daf1cf77672fb39129c12c60b332a659129c1666099f2e4357d9e894e0963059998d9aeecf44a704b182ccc1a520d151f3085c2c1ce609db36b398d9e3f1a662b35358267c9ef16d67a25382ccc92ce7c3d341e981cc3dee099f35ed85bba92cf44a7059985ef41c5e687d30395f99e2fe20de3225382ccc2d9a0dcd0be687f343d260c97059b8393c1a9e0d9f0f6f8377c177e17bf073f825fc1c265da70694828541a2a3e6106fb8382c12160d0b0b85826cc17661fb3073987a6c1ab60ddb06f587bac3e3609db05fa9369c3e7e607333159fef4f87a493caed3dca9ccb4e0df6a6d3c333411aa16f52f535969e894e0963059983334834e0cf50b7a961ac8c561f3ea0d3d1a9c11aa5ea7afbc9129c12c61ec706e385e9c7b1546a7a2538258c16661f3f2553d98aca99572a7a2538293410f244a704b182ccce94e54cb0f9f5d29e894e0b330b7a9ed1a894f1fff29e3821c41a52544b28f99ee2cea6248730fff9109c1b3216c53c9387bfc13fe1eb704db8333c1cbe083f0fdf85dfc3efe0dff3293823349da20e332e4383134b8e565278bca823349da17927906b8e45c938e4ccb2379915ecf5e624d723c596bcc177a173f043c837d4daea09bf185d9db1cd84e1f8d14f3933cc11b25e41040a83854a6756c27b7e88b8cc659252f33e008b242884f1fff38399209c8af609b6a413c7ffc938e73c70f7f827fc1cbe0c3f0fdf85dfc1bfe1f2f046693b444cfa0967045d87c9c7a7573c785de93b1aa78f1fff2ee3827fc3f2e524aaee3ce45c5eae0bbd0bff85bfc11be173f063b8355cefb60a0ea4e3c7ffc51ae1f7ea8e3c345c14ae1f1704fa9cb1abd8f173534355bb1efe560c4ea763c5ef4155d76c78bde82abc137264f2a363c7ffc3f1e0a9f05ef9b31c107d72c7860087e04172e7b470f8b5f31ebf561fe6ae63db5d4b8616cc7843c82bd4e98f78c7066f5531e2d3e0adf04fa9e31ea18e0c55068b830dc3dbe6d74a863ded1c162e0ddf38235fd1e126a3a0d0bf8824d4118e0cc7045d82aecc8b57b478bf88378ce28e0dcd0fe685a5c3e6e08d504a6830047802) (ReplayFast.packedGroup 6 0x7ffcf6be633f06e28385c2fae0d8f362f58cfe3ffe44a704b19557ceabe6e3f04ff87e5c136e0ccf072f87dfc75b644a737bb9557c3f1a0a4d04269ed7ce0796e3faeef968fcf47e0ae7068b8295cb3bd7a3fb61f9c8fab47f0bd7054f82d7cb3bd723faa1f960fc1bce08d70fc785b3ce5bd6c3f872182edc1c7e41deaa1fc265c196e0bdf067f9cb7ab07f44a704b19bddcaabe7b5f35ef93f7c83be0c373bed88d129fbf44a737bb9557c149a7b5f0bdb9df6c101d6bdfa2538258cdeee555f3daf83644efb622daaeefdbddcf6be0c7d06cb82adc2e9e085f047f95adab3bf41df05cb9129caabe0a4d06fa9d08a83bf7b5f2b6f8285c171e0b9f0baf9cf3aadbf6f773daf9cb7c19ce0de704cb8315cad6d72dfbdaf9337c15ae094f0fa787b3ca51e7d5ea66fd129caabe0a4d3daf9ad7ce1be0a7f060794a3cfb1d70dfbdaf9037ca51e6f5ea06fdbddcf6be0dbf2b5b5bd7e894e555f05269ed7cfb1e17f73eaf5ed7e3ffe7e67043f5ad7e3ffe44a72aaf82934136e4a8f0bab5f57e894e555f05269cb3cc5ed755f8fff9157aaabf1fff3f2f9157e15520be7066b83a3c131e0e4f05a78233c159e7af6bf2fc7ffc94be0d17061b87e3c113e0a9f0f6f82f7c107e0e3f3d7b5297e3ffe545f06e28385c2fae0d8f06cf9b17e3f3e0a5f06af9aa3aa8bf1fff22539ce7c3dfe09ff0bcb87e5c3d6e09b706678397c3f7e087f0bbf87dfcd13e1ff72dcf834543d8a576eadcfdffbc7cc26af72f5e5ce7efcce759f063e8365c156e174f042f823fcf5ed759fa4cf8390c14ae17b70b6782d7c19fe7af6a4cfdba7c152e173704a782e7c1b7e0a7f3d7b5ba7ed13e649f2d4f833dc181e17570bfb98bdab53f6c9f050b82f5c3fae0b8f062f85d7c10f26f773b6b5b27ea13e0c5705db94a3ce59d649f8bf8822241cae509f0f735a27e894e0d2904e29ffbaa13f0c01225382ccc10e2411f048a834543d8a5ec7258f85e0415ce08170fdc9471a963f6f77368f9747c19ce09973e6385c5aba3f723739675b47e180208ed225382ccc13520da905d485ea41bce08d7056b87d3ca19e6ec6a08fdffbc1c520929330f8379c2fce08d729475987ed43e701f06c88339ca51d6a1f85f89bddc17420ae705cb8fcfc1a12781f3a0f827d4b045741fa2538258c16667fb30f8b5e07e894e0b333e1e837d49ed5701fa00f94a3c132e7af6a00fc32dcf5ed7fef8fff9129c1666523725f782e8419ce0a17064b8265c9d9e1796a5f7c7ffcb39e4def0bf382e3c1a9e0ccf39679edba9bdf1fff277787e5c136e0e5f043f87dfcfdde5eef043883334deee0b0d381e5fbbe1b32576eaf77c7ffcd6de1ff6a777c378cfcce7aef0b4982e5cc96d7aefb2778366485de73cf39679adbc2eae62f6a177c5fc4deee08892ae79129c12c60b3323b7593be2fe244a704b182cccdeee6f6f0fdc903bc1112676ea077dbddce96e1fd73b0b5bdbedeee081704179b5baaedf6d413a5b59dbee94e476faa6587c5af6df1fff0bf39973ad6df1fff37bb935bc3e5e0d2f040b820bc2e5e6d6f8f6b962da9adf1fff225382cccffc642eb2e1787e5c136e0e5f043f87dfc1bde094d311782afc11aa0bf10bf887db413c60de30fff9129c12c60b3337bb908ecc19e0ab905ca85e54192a1e9505dc836e410de0b6f21d987ecc1a1609ab053582bac1836091b0b6d834d4e95e4c210b5087acc1b660a731719826cc17660e73331785fcc1c96085b06ad82fcc1136221d1ea182b8c2dc617c30ff68328c2f260d93045282d7410320d1f04b687c5418b21f2d0f568be2c3f520d090fb882a241ca23e8d183d8361c13260d3b057d82fec3f8e366306445d2be11da1fff22538258c16666f77106d823c419e26297061883944cc5e732f049a828f42fba1fd512d599cec1a3e0e23072e8ddd46369732f84f18378c894e0b3337bb85d1c3e8e0d3b0b9d824ec3f8e0b27053385d9c170e0bc71cb5899ac2f1a09930f968234cbc8e096d06099f5a48711662fa25382ccc1a467c8921c4825b43d5a0a3d29fd588be894e09630599990bab85f44a704b182cccfcce442f3217c5cd4ff65442f84768378c894e096305999bddcfb9e0df539e7821e4b79e0b7d0bbe87df411fa16b7040e82874f60d5bcfa25382cccf18e76ceb9e7dbddc3fae0c5f043c92e5afb9f17f137bb82224172e1f172ae7cfcfce94d65cf85c78353ccd9e0cceace7c378c3ffe44a7059987c4c11260c93072b87edc13fe4ecf843c9e5eaed9f6f77049b95adacd9f44a7073b8293410f244a705999721ae59f0c0104769129c166608713ec7826a41b520ba90bd482b5c3e9e1ecf28678313ccc5608792e435433e2e6a7f4eb067d129c1666797abfa7d129c16660ccd0b7a8235410f20ca91ba1919ec161e084d3fe187b14fae267693c49828f4989e5c4304008378c894e0b3306bc82f448ce2266b0bbd9bcc4f2b20993069d85d242d62333f0b878234c108e33f1062282a3c18ca17e935da88e64400a0c690b558260413661fc1161f5313e1bc644a705998a10c3f6608cb0f65826ac2f3616db2b3b8223c17a24671133585decde62795904c9834ec2e9216b1199f85c3c11a6084719f88311447320a8ebec7d2a3ce31e798f0b9a8dcfc199a6f770654965d2f31f44a704b182ccc954e1ebeb8c7c23b41bc644a704b182cccd51e0b7d0bbe8c2fc8d1e4aa7065f51a3e199a16f522b596bdad51f6f772b5b52a3e2d6e6f773db154a3e180217f137bb828a41c520d290ff2828541a2a0b151f308382c12160d0b058585c2c13660bb30fd9831cc1ce60e4b056582eac12d60d5b06ed82bcc2f961f2b0635833ac147617b30f8d839ac13b6690f042087e4410a216b70fdb85d5c199a34eeb487c23b4894e740f070e834742fee587d06669583c109a6f7721075583e894e0b3337bb9f0f4d07a09ef106f8bd248a1a7f0d26075083eced27f0d1d718d914981f22bf2d6e5d03e11da6f773ffb82c74181e373f25ed9129c12c60b3337bb9c1f43d7d)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| pos 68 ||| neg 72 ||| pos 92 ||| neg 96 ||| neg 100 ||| pos 103 ||| neg 106 ||| neg 107 ||| neg 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| pos 68 ||| neg 72 ||| pos 92 ||| neg 96 ||| neg 100 ||| pos 103 ||| neg 106 ||| neg 107 ||| neg 116) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| pos 68 ||| neg 72 ||| pos 92 ||| neg 96 ||| neg 100 ||| pos 103 ||| neg 106 ||| neg 107 ||| neg 116)) (b8 : f 8 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b48 : f 48 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b92 : f 92 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b116 : f 116 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 72, 79, 84, 97, 136, 145, 184, 193, 201, 206, 213, 215, 233] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| pos 68 ||| neg 72 ||| pos 92 ||| neg 96 ||| neg 100 ||| pos 103 ||| neg 106 ||| neg 107 ||| neg 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 97 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 184 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 206 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 233).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h233 : (2 ^ 233 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h72, h79, h84, h97, h136, h145, h184, h193, h201, h206, h213, h215, h233]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 233/2=116 by decide, show 233%2=1 by decide] at ek; simp [b116] at ek

end Packed32Bank.L0Data

open Wedge in
theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L0Proof : Packed32Bank.R2.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L0Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b116 : CertH5.Sinz.extAssign p w 116 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b36 b39 b42 b48 b68 b72 b92 b96 b100 b103 b106 b107 b116


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xfac07fd0dfe82ff00ff43bfb06fe02fe867f413f803fb87bf03bf40dfa1afc0afd80bf073f419fa04fc08fde00fc1f7d07be81eb06eb4175b01d60ed6836b40b58335b826b006b43d5a0eac06ad86ab02ab4055a0cac04adf0456005687cb41e580e5a1b2d82cb00cb43a5a0d2c052dc1258025a1e2d07160d16c1458045a1c2d06160216f0416001683f343798179a03cd8773037340b9a19cc09cdc03983d9a0ecd03660d66c1598059a0ccd02660466fc01983e9a0f4d0da605a680d360d4c054d03be8253005370f26072681934349836fb05260126871341898089bc16f8109a004d01be07c681e361b8c038d0ebe835f07a3702be04be81a343518151b01460e46812341118011be1f0c0f0d038686c302c34061b00be0f3e874341a180a1b8243004343c1a0e0c060d868302834041a1c0c0c0de040c080d000687fd03fd607f41bf505fa80fd077d706fa02fa867d413e803eb077a037a86bd415e805ebf873d033d409ea08f400f50fbac1ee80eea1b7505ba0ebae097401750f3a839d019d61a740a75013a871d031d7811d021d400ea1fb40fb503dac3768176a03b50eda06dae05b419b504da806d07ad60eb406b5073e86ad019f7c34f8156a02b50e5a065a812d608b400b50f9a83cd01cd70d9a059a80cd43a681a6b029a049a804d43c681c6bc0c68346a0a35011a0e1ac1868086a0835001a053ee1fd40fd5013e871f031f6047c1bd505ea80f507757e0dd405d50cea8275007543dab076a0d6a821f405a839ab83350135400fa1fbc0fbd81ef023543eaa1bbc0bbde075403bd0daa876f02d5406ab06de02de875543378137b806f0155402aa1e540e5581950695414aa02541c55f062a022a87af400a83f2a0ebd83e501e54172a06bc0395c3b281b2a05950d5e04cac0328157a02bd074a034af0d4a054a872541928092b0e5e004a87c541e280e2b86c502c54197a04bc08bd8745002f43e7a0d140915fe01141e15070a818506854142b079e010a870541828082b81cf02054002a1fe40fe586cf02cf40fca033c1be5e0be403e50ef28379074f40bcb0cf204f2807943dc81dcb81b906b9415ca1ce40ce581390239401ca1f640f65f03b20db282d9406c83aca0d6581590259402ca1e640e65c0cc834ca0a6501320e32c18c808ca086500320fd2f07d203d282e9407483b4b06d202d2866941348034b834f07a941d4a06a41aa582a900a94394a0ca404a5f8229002943e4a0f2407250d92c1648064a1d2506920292e092401250f128389018961a240a250112870903097810902094004a1fc40fc503e2c3788178a03c50ee206e2e05c419c504e2807107b160ec406c50d6282b100b17c3988198a04c50462006287d160f4407450da282d100d170ea206a2815141288028b0f220722819143488148bc0488388a0c4502220422c00883f0a0f8503c20dc2e0b8403850ec2836101616098401850f4283a101a17f0d42054280a143908190a04858221002143e0a0f040705c3608160a03050e820682c0a08120a01050f020702f03020d02828140408380a0c058101020140a7a00041ff9c12781ff207f905fc01fcc3bf01bf205f90cfc04fcf804f007e43df20ef806f90f1ec35f015f202f90e7c067ce04f808f9007c87de03de607781b7905bc80de075e7835e025e402f21e780e3d839e019e438f20c780479c0c78347a0a3d043c011ec387800f21fb907dc03dcfc3770177203b90edc06dc816e619b809b900dc87ae030f7075c021e81ae410783573055c015c800f439700973c117001721f39079c039c86ce60b3803390fee874e03f7703ee069c814e437b81273009c05ee878e41c700c73e1a380a39011c870e030e40873041c001c87f641fb007bb877701f641bba05dc19dd87760176413ba19d801dde01d81ed9076c81b606b660ad802d90e6c833601367046c0f6e87d641eb01dbb036e0d6e82b740eb036b3fe0b5803590eac8356015643cb3072c0e2c8166433301333806607a6405ba1cdc0699833706a6409ba08dc0c99e04980899004c87c603c640e33006e0d8c82c6406303ebb83d701d7436ba1d180b5d8346078641c3206181a19f050c010c87064183008320819800600d743fd20fe807e9c3ab837d20be906ae02aec12b802ba0de902f40f2ef0cf404f4807a40dd035d202e9873a033a409d208e800e9c3ed01cba0f6903b4032ec36d034ba0b6901b40eb4fc1ad00ad2096900b40f34839a606681a690534809a071a706340234821a400d03f5307d403d486ea417500753c0b5033520a5d04d400d487aa60ea806a90d54809702aa701540e54832a4095011530e2e005487ca41e500e53e1b280c5d022e821702ca406530e940694814a4125002538017078a43f3a0e28062983e7068a40f3a1b9c0a29e1c280b9d0614810a020a600281fc907e481f206f2705e401e4877241b900b9304e400e487b241d900d93f80e706b24159202c80cc90264c119001921f4907a403a4e1b481d9d06ce8167066760b48099d02a48067025278052079241c9206481a490524c049038921e9d074e0624e0448069d042486a7001261f880b8901c4876203627c0b10131201890f44074481a261a880a890144872202a770644014e81224111001130f840784872740e103613c161006121d0906840284c121002121e0907040304e1a080a09010487020302604080809000487fc03fc7e07f01bf105f880fc077c41be302f80cf8827c403e03de383bc01bc435e20af002f1873c003c43ee20f700771e1b700b7101b8875c035c40ae3064e024e825c402e03ce3839c019c414e202701c71811c021c400e20fb007b1f0dd805d880ec43b601b6205b1866c02274136201b01eb1c1d60013a06b10d580558c056039620cb102580f8ef0458005887cc41e381e6303980d9882cc406603a63834c014c40e3a09301b1d82c7004c4063a1e300e31fe06301a310518808c070c43a3b068e028e824741860023b8787010c4106200301fd183f401f441c3a0bd003d1e1dd0061d0d0e828703744043b02e80ce88274403a01da3870701b4435a20ad00c1d810702074003a02d01cd1f066802688234401a03fda1f5183fb03d440ea21b5007edc16a006a21d5106a80df6c0aa012a20bed01f600a8f0ef606f6879441ca00ca30d2805288094438a018a381140214400a205ec1f9183e401e4437220b9019edf827b007b43b221eec0eed06c8c0b20132206ed00c80d76e1e900e91034886a402a4602901c910648812402247802407c441e2207101b110588c06203a220d1102880488e01101e1107088184068460aec0a11010880bb07047c0820102200110ff007f081f861be00be10e76833b00f870ef006f08178433c013c300f00f7083b840dc035c3c15c005c204ed0e700476c01d819c21f6d027007b6e08e000e10fb083d801d861b600b6101b081db07587f06b002b08258402c03cc21b6d83980198434c20a600261c38c018c2046104300030c3f401f420b6d03d00dd0f05d001d0876841b400b4219a18268006843d420ea006a1c3540154202a10e500650c06d8094208a100500f90f83c801c8436420b2003210e90c1a400a42092100900f10e0e2006210d108288008861c200c21021082080008787f003f040f821bc003c1875b077041b8205c019c1c138003821ec107600360c3580158202c10e600660fc0980118200c10fa007a081d061b400b4101a087500350702a004a0805043c801adb072002b6825b40c803483c148004821c41062000b681106084000410fc083e001e070dc005c0879b407003b0306c002c08260403001cdbe066c1a6d053687a003a040d030d40054080a04390004db832001204110200801f0183c001c0436020b000301e1c6c0c6d0236821b074060d00006d0fd681400240700800f00838040c003403010006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb29454c7b942da530a9845685dd4180208ad18944dca62e12098b0af685bcc2db616929194c2d1c3e8e0a3b069d85d9c174e3a289494c5dd462532e091094c7ad43c813e2984b98342a5c5308b106404d8a61a761f469314c34ec2c0d3a298461899843e8532298f9e82b7244531dc11c144f0a62b52081104284d0a6115a2429845a85dd2705316a10f204a0a615ba1fe90f20480a6112615b30ed985a4a6f93080906038781c14760b3b047d85dec7e2217890ad882fc273930c010f4e877a42bd23ec9856e829643c8136c9860089dc41272085905f487902459315ad1ca44f3262e420c809664c25a43c8934c9847885bc42b4a16b09464c2a7476920c9c9064c7fc42de20af1052489d26179217089da4c7fc411261ded0af68f5262e120b6d0b494d52640021e4092a4c57b4571139498b9d8e40462930c3b049d828ec1a76166704738b14274930b271604834ec15f63f109e24c599c2e252c498600823ec15f60a3b069d825ec127629909fc4c7f443c812f8984bd8de26147608fa93c4c27b43dda2b898ff88224c1ada096d16c4c5c242d26098b0b7985b6a5313096d0b494c62665120bf1150487ac411f623e1051d8599c58a1328984bd87dec14761f3b0bb382d9c58a13889860087a744ee21da1052c8f1441ae937098658834924e13168d0f5a835d4179a23098649820746b212d098f4e87c144ee209390fa187fa451e121098fa9858cc2d252e098f4e82dd42eea0c751e284a82610120bf10bf887ac463c12c09860082024124e0b270b93828ec1a761f3b04bd82bec2e760bf10bf882f443fa23df18bc487ac43c8135f18f4e8301c2b4e3cf094f8c3004124e1727051d87cec12f60c070b9d85fc4127217c10f204f3c611861f4313b8824e41a7a28f18b3e82b7261e30c0104bd8301c17e209a113b8c7c143c713b71851d834ec12f60b47057d82dd47e2215a105f84e5c616ea17750fa18230c7ce30a7d049e82b726ce30c010ad382e9c14760d3b061d823ec16f61f471758491c618020927059385c9c14760d3b0f9d825ec168e0afb0b9d8bac267630c010bb38239c19ce0a3b069d87cec12f60b47049d85bec5d6317750f208fc4441613ab1851d8569a55630c010b338359c16ce0a3b059d87cec187608c70fbd8d70241631fc10bf84fcc618020b7b0fa389cc617e215a105ba4acc62b4e0ba7051d834ec124e176704b38ac427263170905f685a4a62631ff10454832a42e112e318af685a4a6c6315b10bc4498c612e61f5a9d18c324c2e660cb30616488c616521fec9e18c3004101217d10ee888a4270630d3b057d4a0c63d3a36510649480c6180208090bb38239c19ce0a3b069d87cec12f6093b0b7d8c3426ba30c0104048599c16ce0a3b0f9d830ec11f61f7b186849b4618020809049382c9c2e4e0a3b069d87cec12f60afb0b9d8c34617e217f10f20856c44e21375185a389d46147617669da8c790456a31eb50bba4cd461762087505f88a30416e935518f9d82ec46e81395184ca85fb42e5131518f4e87c4c2e261f2315f04d9463e26171305b187d8c1aa60d23056e4f1462d6a0adc9628c7a7419261f130b8982c8c3e46205195b08354a7f230c93059185f4c1199279199888324a77230a3b047d8fc4267231e9d0f8985c4c3e4628e09ac8c35342e9a0bd306764a64659421e4098c8c2b5443230d150b844fa461802080905f885fc42b620bd10fe888a462f121e41057d8d2461a76093a9248c5d9c47c20a3b0ad88824612f60bf09f88c20242d5209a90bc449c462ba217889d88c7ad41ae92b1199708324a662315a705d3828ec1a76176704b38e4463e261713059189f8242230c93049382c9c14760d3b0ad38599c11ce0d430f8985c4c16463ce09208c324c2b4e0ba7051d834ec124e176704b38c3824fc30b6306a94ef863ec60b7c95f0c7d8c15b933e18b0182b7247c308090bb38339c14761f3b04bd85bec5ac131e185e885e2243c308090ad382e9c14760d3b047d82dec5ac132e18b898b38479c3173306a94b3863d3a1f130b898348c51c30c7d056e4c3863e262f611fb0c774c1aa52f618f4e87c4c2e261e3d15b0c358c15b933618bf2858b42d660a3496b0c5e2417a217f092b0c7bb42d25396184b98286a52c32e0118b0c5d9c694222611730c28ec12f536618b8885c224cc31e9d06498580c120636809130c3004101217670673828ec3e7617bb0b7d87e4410a20aa110904de8618021fa71d1087cec15420a7b0fc84f686180208090ad382e9c3f4e0a3b069d87cec187608fb05bd829ec66413aa1840482eec10f61f91051485a4259431fd10bf84d286180208090bb38239c19ce0a3b069d87cec2f76097b049d85bec66431f910428879042b821de10f788e486145217889490c20243b622121844887bc43e9217889b10c230c64821f429d10c20242b4e0ba70fd3828ec1a761f3b047d82dec14f61ef10fc8821443e9237c1844885e224f8309b10bc44ef06180229c1069d824ec16f61f471ae0c79042fe21fc10bba4a70618020bbb043d8251c3f2208511e608790418760a3b05a38f50279830c010ae082f042fe217751460c5dec61830b3b04634830616ce17b10f9d8dd063ef60bf093a0c20243b6208910f7888d063ba217889ea0c324c42820b8306a985a443fa60c95051a485063d3a0add049e87ab42ee9264184818354a748316150b8c833e264831e9d064985e0c3f060add05018354a70831f6504b4856e260830be10f20481063d3a08c30fa18780c4f031783056e4ee061012087b057d87e4410a20a910ff085e224b0308051f804e6063d3a0c93046187d0c3c060d031b40c2b7417060d529d40c202410f60afb04a382e9c3f220851046187f84177217890494828d27e0316150b8c82de26e0308010ff887ffc113e1e5f041f8a4027a030c010f4e857a43bd238009c80c7cec2e4d2901864085c242ee61f730b454b80619261fb306398354a74030c010f4e824e43c7215e90ef485e643f323801856e8a0063c8217271000c7cec2e75) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c3596048b9a2686b080905f885fc43b6209b105e88b1242f112fd5860087a7412f6177b051d82cec18761e0713b8824e44bab0859062c8a0a253ab1fe9056e4c7562d821f3490eac34ec164d3ed586718223a5dab380504b34db563d3a0c9304e18303c6bb21f12916ac24e42fd20adc966ac328c3e2534d5840087fc42d3a08930f39827cc3c160c8b062585d2c18560ceb068d82a6c14b61f5b0bed8e8542c36091b05b985bcc17160bcb05b58216c13b617ab158a8da542e120ae504a4896542d2615ed058a8260c12660ad50f86833e4177a08a10ae287e7413320c810bfe8f9924b2b169d0ffe856e42bea16d30522830f43c453695840085a7411261ded068a882146e2a16930b7287ff42b7215f50b60830f419021f2110024dc562d3a0983170a824ca562b1ff10b4e8224c12da0d6d1b8c8ed242d26170904c1824cc410a2e158f86833e42d9a2e849d0ac7fc4112629051bf285bb4113a096d06b68dc642d26170904c1824cc159a20849bf2c20043fe2089312328cda43bda15ed1da485c242d2630990ffe8f99419021f1913724bb96134a1615056a49b96558a3f0513b282dac2ed61f6b047582dcc3ee60cf30b79876ac18b61f8b0eed820ac450927658b4e857d413ea2325050685b4c19421fdd0f3887cd412920c6b0fb985e2a7ccb080106b4856e43f96082b067985bcc3f1608eb04a482b042be92465840087fc4112635c5068a82e542f2a1615058a8dc642e1216630b49822743ffa2c250afa827d4141a160d15628b29414021f510fa085ac412921f7105c582dcc16152ca5840085a743ffe0c811f1288c942da61fdd0fce87cd410fa086b057e82dcc133523258b4e8576c3bb61f730679831ac3f961f35061e856e27c4b169d0b3c87a643d721f9d0fe587f7419e61ddb0b694b0961002169d0bb587dac11d61f73067985bcc16961f8b0eed820ac129216d30adc820f4148a3cc49ae2c7fc4112633850b84835b415ca089d0af685a4c3ffa3b451562cb31416e617eb0f964f316198216e89662c282c17160bcb05b58276c129215b90afa85b4c3d820a450f684ed16588a094905c585e2c3f16084b05b987dcc19e616f30ed58316c3f961f6b05ed82b542b7215f50b6985e94147a1e229622c5a7416e21f51046882b543b560b7306a582f2c13b615b90b69820f42dd133858b4e8224c3bda2085044e825b42d2609830499833e43e1a2e85851287ef43cc52685860385cec6d912a858ef68345477b1228586b68efa415ca0b7104a4492163fe20d150bca8efa42e1120858ef687f227e0b08010bd087e8419012705861a892445c012b058b8c858542c4923058b7182a547ff12d0585a38ee4465d12505868187f9418f12905864e877b45009210586498249c164e2111051d834ec2cce08e70b8987c4c16c63f609a02c7df4513124058f1d835ea700b0d3b05d34a016153a2549064e480167f7208929ffcc92a42c5a0aa5043a85d6277f30c01040487a741926081d06c687d0c118639811dbc87a4c2e660cb3044185ad43c7a0d3d127c8790474f20ced066482b24184124f986008202410ea162d0fd882a842f121f9105a48af6276f30c01040487a7419260d530b218774c50f217d30fda831f474f21e41199c85e242b522ab89d3cc300410121eb504668570418620b910428820a42f1128798f4e821746f712079850c87b127f7329b914c48aee26f730c930f498280c78b12bb98b4e8a6e44052089d050d825cc19d60d1b1d5c4a6e62d3a08db066d82dcc3ee60aeb0b8d8eae656d21f0c955cc3004192630b906a982e0c16fa0d4304d08cd84110530b98649820743d2608150ff6828d42c5a0c7106ca4cce610121e9d064987ec42c5a0c29069482ca42fda0ba1051a8354c2cfa1fd306a14e8e676221e40951cc7a742e2633d90f894f0e62d221f90961cc7d242c21343984738d2841a763f30941cc32ac1a49303985b98236a40730c010bf882fc42ba21db10f204ef6645b21fc895ecc3634172133d98f918238c15b93dd986bd878ec13f535d986008599c16ce0a3b0f9d830ec11f61f7b1f888c3a24db30c0104048794412a21df0916cc292c3c960b73067987b2c3c560d3905bc4c36619921e30906cc569c174e0a3b069d89d662ece096716284ad6611f616fb051d87cec2cce0ce71418495663d3a177505ba821d43f6a3671056e824f41185265986738b14274b31e9d0bba82dd42d6a36a89e2cc590c1a852c59847d8b12448b30a3b05d88824250b31fd11384877c240b3172d04fb4fe6610120c930636829b43f993b99859d8359a57331f13066288e663cce3d998f1d8361a5b330893134c8a6644a32169294ccc260c12660cf90f868768c3e3217b4934cc20042d3a0b110640835a4197215b90f3c85ff417b228998bbe87e7261331ff1044982b942dca2d889b8cc3454162a2b889d8cc2b9415a92b198f1d82b9c1065231999a88c2a47d2235199730830ea4a331ffd0adc8b2a4623315f506b487cd27c330b671aa88d7426c331e9d0bba82dd4196a36a8990cc2d1c118e0a3b059d85d9c1ace28309c0cc35643d0a1f44980cc7fc466d23be917f4c77b42e1137e98476820ca4fd31f730b854efa63dc2169d044982b941ada0ad504a482c5411a216930ffe85b4c2b72083d0f114dba6145a1f330ff64eba62d1a24289574c5dcc190132e9860082d1c118e0a3b059d830ec11f6177b1874ca824532120e985a38231c14760b3b0bb38359c58a12b698f4187e7266d3169d04498227412da169304c182c5419f23a41049985ef43cc52e6998a48ca2450d20c009d34c224c19260aed0af685a4c16a60d531234c2d8c3d65386998608359a50d3318914c84c1a617560ad49034c7fc411260bc905f682bc42d26263106854cea67e2223a995048fa427b53162d053a823326b531e9d13548c2a273531dc7051388c226353173d056e486a63c761f069f54c9dc45d5339c9049c4daa63f6a0adc9354c7d1c198e0d3b0f9d82e9c120e3cf09654c77f43f8616d29254c2b8c1706) (ReplayFast.packedGroup 6 0x2a3517ea85fc279070c3b049d85cec14760d3b0f9d8569c11ce17271cc04bc0e155a306d0f1c49c0e12da2e309d81c25cc3ee61e1b054e832745a070d6d04b68940e3fe20893064587d6c726121038f5187b127c070893068d85c6c12e61f73050d8336c4805220384b987dcc3eb61e1b1201c2a74193a096d12b04c00e153a2789064e4fff614262ffd8f39825cc3cb527fd849382c9c14760d3b0f2382bec5bfb3f11051a4d7f614761e3b04bd833ec7e2215f090fec33bc14ca08f6977ec7fc411260d1b0b8d825cc3ee60a1b0b458336c69fb0a9d064e835b412da3930987ecb6f42f0d20fd84008c8f470820b390f7085b841396253d0fb98326455d12d7d8fff87d2c3d361dd90fec87da411f9217d8ff8820243cda0d6d0f6485c2413921788993ec7a742ece08e7051d834ec2b4e0b2713c087d0a60fb284d1700481f6124e0b27051d834ec2cce08e716964aef63c7a0adc99dec7d642d2a0bf89edecf0f42d392dbd851d8599a6b7b0c810b848e6f61a220d3113464c6f63e961e9b1d66823f4107136bd8ff885a7413e60c8b068d85c243f3a0d11069882ed42d320ca0945ec5fb43f062468905ec7e7411fa0d1b04b987a6a4e7b08e5046882b543ee2233d8b2282f1415092d3d85858d4f616e61f2a929ec5fcc3b96172b04f087d94157229dd059c82a1413961f7306954c8f63eca0ab8911ec5c5415a93c3d9f2e87cd2587b1e9506a94d0f6103a0ca30f898799c3c760d870ee38289c3d8a3f9104668779419d933dd8bf685e2247bb096d1ea685c225bbb1f6914ee877643b8a0a8494eec5a743ed21e4504ee820e25dbb1ff10b4e827441ada08490afa87cd43fba15dd0b094d37610021ff106688234419020d310b844fd762d3a3f2d041c4dd7640b21dde93aec779c2e5a08d695aec23442e11335d8ff88224c76920d6d04b685c242d261715069887f2242bb37ed06a94f976187a15dd041c4d97612da16d2932ec22542d2a225c952ec249c2ece3240912ec5e243d0a0a3106624d1761002169d0fd48a67250bb0c6504328283a40bb169d0fec877643bba1ee893cec7a74129a0d4d0f1e820c413453d9d864985f4c3ba6094c92cec208c19ca16d294cec20042d3a17a90eec8583a5d3b0c870f1d87d9a4d3b0d531d4ec2b74553b21d504734ca76769a17f4914ec324c1a1e094f04678eba42d1a0b470fa3828ec1a76176705d38b8043e8608c30fc189902463b0c93047d85d9c7e2233a906a982dec3d2a0d3b04a3828d25c3b1f3b06734d8763c2a1708930ec28ec124e2328950ec21d46a91321d8b9c857e2443b3a2d1d744f076168e0a3b049385d9c5c022328940ec31343d91301d958c8769a403b0c011d248e2246ed937ed8bc489fb619ce1f3b0b7d4afb610120b470463828ec167608fb0bbd85e2417a209f098f6c340c1aa521ed98368e8027ddb36a906ba4bbb6180208090f4e878d4126a169706ba82d1c118e0a3b059d823ec2ef63f111076c5fc417e20bd11b184ddb63c82276d861d824ec14760d3b04bd82bec67512d6d860087a74148216410bdb879dc2fae1fd7136c825ec1af6177b051d878ec1676092710e68781c2d6a27711436c7e6415b9306d86038781c6f920a3b059d826a4187608fb0bbd8af32475b16870bc385a142e4935ad849c896b6198e1f3b04834a6b64d5a097a98d6c224c172a0ce5069285e8c2d2526ad851d85e1a755b089306b682394113a2ca917184b2b63ffe1e9b0f2d882b2715b08010ba082d041a8920ad867e8204a7e5b3acd1b964bcb61a760a869b96c7df43f39272d866785cb416ed2b2d849f85cb42bed232d8faf85cb42ded2d2d864987c4c2e26172313f04a4b64db2242c9896c322c3d16097306798772c2b962acc9d16c2d1c118e0a3b059d830ec11f6177b1216cfc445799382d861d824ec14760d3b04bd82bec7e220bf093e6cf33419253bcd8fc18354a579b0c01040482fc42fe215b105d885e242ba21e4094e6c25cc1a361f9c90e6c300410121e5105a88222473513acd996685a72559b0b39065c4cb36107209bd0eec4f3362e660cb30fe64d33619b620289266c7f943f7138cd8b718354a519b0a3b04934c3362d3a0a99055e8789410261f8505ec4ed3611862b4d8f63878ec3b4d234d851d82d1a7a9b17150b494b5363d3a0c930f9182c8c6d01294d84048d934119a08c906a4828d26c9b08090ba485b2414692a4d864987c4c2e263391059185ccc164e0d531426c34ec11cd304d8649832cc2e66162c97c6c20242e9a30d904a64ee361a32093895c6c7fc4112617730fb985a2c19b617090b4982394122a348c90c6c20241926086d0536825324d1b1ff106458312c410a17089146c220c1a7a09389646c78ec140d348d8f3985dcc12e61f730ad58336c61e93f0d869e834625e1b087506ba4dc366c520ba69386c30043bf216a10afc4cc36180209270b93828ec3e76097b0b9d82fc42fe21db11fc44f8363e9608cb04b982dcc12561f2b1906c2a143c89220d84b9856aa781b0bcd06ba4b0363e261713059185d8c1aa5280d8bb38239c14760d3b0b3382c9c547127f58b9587e6c2c460b4499fac5a4c4c620a1a9efac2d142e561f2b04b982dcc3eb61dab187a487d62e321615157a4bbd63d3a17b9063c834f412312af58fb2825a43bb23cf58fa58332c12e61f730fad82eac61eb2029056a483d63ffe1ebf04ab8327c2e7e35d91eba8b0d44e6a3f109ebac300419260c35153a495d618020c930fff8bed43d7e0957064f85cfc3b522c35153ac5ecc10e60d530bb38239c19ce0a3b069d87cec12f6093b0b7d8c3a25f6b0c010404829cc6d6a2f350fb0823842cae1f570ed4822141b2217bb043d828ec1a76092713ac4dad610120c930f32825943e3e099f0ed482214146a1e4704a38a2d614760d3b04938fcd612ce3150979acdb543b523d34939ac2bec2df60d3b0f9d82c9c4cb13d358f4e8324c586a1efd04fe822141a8621358ad382e9c14760d3b047d82dec47512a3584938a7c4147630f09e1ac34ec16f5))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f6b9bc485e226ed708091d35895ac2b4e0a3b047d85e24132a22cb1415495ae10120c930fa18230c156615fd105585e2458e6286a9d35c30ec2e7621b3051d87cec2bfa15a70b938e8a450d71ddf1835cae243dc20a8d0afa8f9947b7927ab840085a743d3a0c930bb38239c14760d3b0ad38599c164e1f4304618320c2e661f8305c182b742dba1e3d0fce8db4c122609bd06b485ebc19020b11067c482ae3d3a22cb1415856b47e96342b0fa182e0c549a16670f338259c14761e3b069d85a1c124e0d8705238251c3d0a2d4d056e828d42dba0c1518f98db4a68572411106c8acc46c25282b8bd78bf2c2fde08ad16e54bf2e2d3a171910fa87764190a1ddd0f1285af43f392dcb98e58777c4ca63a291ca98249a6397169d15c487b84749608c30afe856e4151a1ddd188c48b2e3f061f430ad3828ec7496290a9c65c2cbc519715ad1865c841464323a589fa5c5d8c2e261667051d8201c2f0e17c70b738922a7a971e9d0bb38239c14760d3b0ad382c9c67c208c29f25c20043fe2096105b087ae2749715a7051d857ec100e17870be385b9c2fda08ad0b71821c472a223050f5987be45825278b8fb982eaa77170b69041c4ae2e10021ff10f2d85d6c12e616f30f398322c111617090b7882bc45d171f5117144da2e112616930fad825cc3f361e5b04918584a5917083905b48bc2a491717ed043888c1251171f1d050982bb42b461eb29785c20042d3a08390fec835a411321f1919794f42e2ee60ccb0b8d820e416d22cf29485c324c2ece3c0b1af98354a5c1715ad16284d82e2d3a089305fe85d4c3f3a086304094f02e10121e9d0649823ec100e0d07044385d9c2dce17890b9c8354c3f06270d0efc87d641a52097d0f594d7ce3f0629b31cf9c28ec2b4e1f4298f9c200418021e6906b482b141902163105108790265e723330fce48bce3f0615f89e79c77b43e392cf38b4e8d2cc3f3924f3854685db271e715ed04994a3ce3f3a16930b8d87dcc19b52f738b4e8286c62661e1a9db9c7fc41436091b04b985bcc191617ab1d8c85c2272e71ff1044985f242e2a3e7399fa87c725ce7240506c34d9ce1af21fc89339c5a743fb234b30bde8fff244e717e11e39c22443c812c73847d8eac415f616fb069d87cec164e0ce71d144bece5bc608509bd9c5ec43d5a2c130552828ec3f0e097b0f1d858ec19f6292c9cd9ce0c4164d29b386838221c643921b3861d828ec2b4e08c29b59c5a743e960acb04b9833cc1a360b5b148987e72696735330400492ce1002169d068587d2c7d462a33057885bc410721f9d0b90833044667089b064085bcc15e53533841c87f641ad2169906404c4ce12e61f73068d8332c1ab61f9d1e1987f625467169d0f2d8fa8c786717bd05094b0ce2d3a1fff105e490ce4a061f1c9c19c20042d3a1e6905b4835a43d8a0c810be1879cc15e609730b798796c113628990b094974e3fe20c8b10c88c74e11261f5b0bed824cc2d2536d38fff8c6f24da70a9506a94eb4e50ba35a305974cb4e5c621f1c9169c30042b821dc10b624d34e3d3a0c9304e182f0c198930d38f75857ac171a09cc97a9c2b7414fa167493a9c8d3411f53b5384c389ab419493353868587c2c12e60cf3068d82b2c7eb93953851d82d1c75d1315384b98a0e242a708e7069d8fcc4676136539f988d9c24ca70ba7069d87d1c75d132539d748a3042fe13c53868d8804c2e353453860087a743c6a0d3505cf82c0c6d253f938fd387cec14f537939d408b10c77270d3b05938e60267271f390bdc48e4e49220d529ec9c964c3e0d2d9384c6830443fe925938f1d87eec10a129938608831e2632727510b834864e492617669f49c26c411492e9393a88354a6d27098d06088ca7275271da710d487ee2652708bd18498229a79272103056e4b24e60da09389a49c249c49270a3b0603824e251270d871849c78ec140e09389f89c2c0c2d1a08c29b89c7fc42dda1ded1ef18d32266272791046148c4e3fe216f1057887d444a2715c90b844e44e43521da69489c5a7411260ac30b618304a5c270a4904e84d84e124e0b27051d834ec2b4e08e7170085d0a5827178705524d04e2d3a0a5f05af87e7250271e730bb98804e12e61f730b458342c14363be3929182a7257c708090f54856a42f113de38fa885c225bc717bb063d828ec1676176706a38898a43c71ff10fec8332c15961f73067982eac3e160ad5062485bc259c71f511a71c7cc4190124e397b18838a71c716870bc385a143e4920e38602825a475992f638fa582b2c12e60cf30f398322c3e163da29eb1c23941ada0ae104a44958e2f120d5305b185fb43d652163840485e44152217890bf2828d415f217b89931caa8c100122639700828d278c708070bc385d6415492463851d85eea70c70a850b224a18e10021ff10b78829445f471e5b0bad825cc2de61e7306458222c7b4716f11a6e82bc26b470a65063287dda734708230b494a68e12e61f4a98d1c779414621ec49f51c20041a16094b0fa585bc455471fd90bec833046a453ca3840087d6c19b616db04b987dcc2de60d0b04a587d2c2ee6098b0b7882bc43fb217d906608d3746a470c050f744948e41920c9c9c91c796c76060d5a9891c36345c45212385f8880e44f812e238600820243d3a1f610b2b87d5c1a2e08510bdd821ec14760d3b04938581c45a9202386008249c2e4e0a3b0f9d85eec180e173b11e1c21443f221e391114824e24b870c070b038241c14760d3b0f9d856ec11f61767043d8251c198e2e01042887e443e8608c314908c9047a8130c38f4e8a8d468720add17008230c1a7a093d049c896b42ee93d438f9d8331a5a870a8304994d50e3d3a0add1d2c85fa46b5931438fd185bb43b6a1ecc9721c249c2e4e0a3b0f9d89a1254871e9d064987bf413fa0b429621cde847b413443859d8781c127138438600820243ec20d170428820c46f07087b1e1a85fc277070c0106c68cd4410a23cc10f204b60e3ffe1f9704db87f7c187e1e3f0517877dc1ade09ef0ed4820c43b5a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1edd191e4863e3ffe3ff70b5f8795c12ae1fb7043b8353c113e0c9f0f2f830fc167e09bf10148d2342b5a1f5b0b6d825cc2de60d0b04c58f03c461f22c90fff883d43fee3da30bb78328c3e26166706b3828ec1676092704638929a541f34b7051d8249c401d3c0f8fff88b2441ea1ff71f82878bc40ee200f90748929a7fef33f7054b85cdc183e179f1e4b87d7a67ef36f70b3287c5c126e1e1f1e4b8567a73ef16bd04de8789263ef08010b7882bc419a234e29b7bceddc14ae0bb70b8f85f7c792e0cbe9e7bc20043fb20839064c85da4190128f78ee582f2c12e60b730f398322c16163da29dbbc20043fe23a770628829442ca216b7063b825dc405215ad0fad825cc1a160cf112ba82b5a74ef22571e9b8335c11ae1d9f069f835dc199e15bf1a46822b45f6d207785938f56c40452fb79cf38230c3d3a333705078fc14165e2f371a5b828ec124e176712538e6042e8e0cc70f1d87cec3ff60907049c878e45a120d3d1eed83462696f0c01060382d1c3c72177505ba8768442512f37861d85cec14761f3b0b938d7c2666f3a4916828e9627a6f0c930ad68cf5c172e1f9704db8213c2c7e0d931cf38d2343e8608c31beb828ec12f60b470b338b55c2eea1f130517879347e0a1df70ed485fc26faf0c3b04938ce4470d224a699ebc20043fe222d70f308358416c209e70b8b8355c73ce20290fad8236c12e60b730ee5828ac43cd22d786498c32c112e0d37054787a7c1726348d1cf38ed5c179e3f0512ba82bda76af1f4304618b55c14760c3b104b4b55e18021e9d060382d1c154e09390f1c8eba416ea0d3d0b3e876847a020882992bc7a843c8122578600820244d2e1e5105a887a241312088906bb8fe5e2b5a2f9786498207468561f4304618a9342cce1e67051d878ec124e17670ee38289c74522d4d05a685f4c19d926979f8b85d5c3d3e163f0adf8f25e2b5a342b0fa188b24549a1667051d8825e124e2fc69f8bc202440523cf51a4687d6c11b60cdb056d85b6c12e60b730fb9833cc2de60d0b0ee587eac1ad60a1b051582aac15d60d2b0b8d8572c131637e706c482e2451960cd6980bc28ec1676092704638e9626fcf08010ff88b59c1ac20b610b8b82e5c11ae15ad10f38e79e2b4e0a3b061d8e39a43cf0c930fa18230c190615fd047c8f92c122e1e170fc18340c3c06327d06a94e39e2b4e0ba7051d834ec7ecf09271fd34bd9e2f760b47060085dd416ea1eb50f2087a843f212d679ce38af1c78ce09270b93828ec3e760b470b9d83004115a3a678bba82dd43d6a08750f204f19e784e1d9f06678a29c115a2fa705d3834ec7f4f1f4712534be9e3e863ba7046149e9e2e620af09dd3ce29c494e0b470ba387d1c14761e3b069d82aec11f616470be38589c194e1ea70bb3832ec3b8e0a270b53821ec128e32411dfc4929e52520c009c53c8ca4660d28a7861d824ec43663c83051d834ec2bfa09af0ad38239c3e8635f11d148320c64820b2f0eef85ebc7a161ded054685c442e3a0cf90b8682b6415ea15b89e13c56b4604e1f4317e38ce445b7a0c3a9813c2e9c1a763f349fe3c27b413992fc78fa18ce441ace0b3b1f234af1e109e0d3f0ad68e11c3e863547116383002738f0c010ff885c243f122e470427834fc2b5a38470fa18d51c458f09270b93828ec3e76097b05a38599c2e761f130651835bc7b461df70bba82dd43d6a1e4d0f20856843be1354799c88599c1ace0a3b059d830ec7c8f08c718544b91e10120c93119d8b01c2b5a2d070f32825941aca0a8f18238e11e2b4e28b505d34c11e3e8608c30641857f4530e0927051d8791c2cce0a350f898328c18de3da30ed482bda530f33910b338359c14760b3b061d85e1c118e33070b0f8b21c6b520bce9643c7a7460d608af069c8780c40820add0ad7831f42cfa17790f9285c642ddd33078f4e822d42c062f529683c7a7468561f4304618a9342cce0d67051d82cec124e1ea70bb38231c64821643053e82dd2580f0c930ecf8333c6b761f4304618320c2bfa307b14fd82c9c1a7608e706a98240c1a061ddf04d78c1ac404638ca94fdc202452f617670673828ec3e7617bb0f2382d1c2df617891af88e32c66f61ddf1835834e4135e20410bd785de46af61719051a832542fdd337b8f4e822d47a960a7d04ba4d5ee60d609af05dc8214252f7169d0f4e8324c1aa639811d148280c135e1ddf056e82a343dc22b89065e857d42b720c3d0fce4c1ee57c60afb0b7d834ec3e760b27067388eec76b638ca91ddce6047452286b04d74d6ee10120c930ad38769c174e17a7051d878ec1a760b3b047d85a1c2ece0d8706a385e241aa62be3190d8283c7b4616f1067785d4417ca16a3051a83314192a1e84919dc202419261f930f498956c6ab60ccf1ced8569c3b4e0ba70bd3828ec3c760d3b059d830ec11f6092705238581c1a8e17891f54878e4127209951eed833bc182a3da3051a8fc44141d3ddb860087a7417d217e91f644e76e3e8608c305c1857f455b617671e4d828ec404635f0956dc20043d3a3b5b10118e8a415ba39810eef85b74135e2b89054687b842bea31d50adc4ed6e4f360a3b1af882c9c7ab70d3b057d8af8a6ab7365b0f4e4956e3d3a345d1c658926c13aa0bd51fcd8d96e2b5a342b0fa18230c17062a4d0b338359c14760b3b04938231c15ba093d0bba4fe6e773615a71bcdc28ec4f3708fb15f14ee6e3e8608c3064187e0c2bfa17af1e4d8866c60d61ddf16398af8a43370801069c826bc11f23981058889ff41902231305074f26e19ce1f3b0b7d8af8a49371e9d1375834e45fd609af198d87d0c1186221b05c18780c7539331b84048569c174e17a7051d834ec167608fb06a385e24132a0a350af2833bc7b460a0f190dc76b46ca5221b8fa18e60419061f83049385ebc147608f90bdd878443f212feb8404856b468561f43064187e0c549a1667051d823ec124e17670bc48e6047e96172f0f978dbae2e3217789375c2024192608b91e8589eac6ed615ad11648d0ac3e860ab31526882ac2cce) (ReplayFast.packedGroup 6 0x9d505ea8af8c8e023b93057d55b0618020b751d2c87a8450015ac19a8c8929ad5830c010ed69a30410a21f910ff0953043d420aa104488afb416e954c18600820243c825f4105148e0b2d18317bb043d828ec1a760c3b1fb3503063e8e7f41869d821eabe830c011148820229e830c010f4e878d4126a0974a3a0c76b4106217f106bd82dec3c760d3b04dd8361c10f61f450428877942c2175418b7287ff42da565418bf8915065ce61f44bca0db9043cb60b5b0bad825cc19e616f30f3982b2c1116353eb720c5a742c260a130be1820f4184615a3041c8cd4c2e1e3b7f0b7882bc4111e175104988ed4c15894c4193568261ae8830b032dc0551062d3a0893068d87d6cc40158418449879cc2ee609730fb9856ac3fd60a1b0f2d8336c2c260a130fe185a4c7ebe16330f8e56e0618223d93043c52e062faa2e0118c987ee2c703171b13b78f42afb0315d517008ba742bf14d81868d825cc496555818fbe8d8facb030c010f928229413421758b4c0c20242b4e1fa7051d87cec11f60a7b1e1485e22dd031ff11a4f85bc2ed0308010b4e85dcc2e360c81057487e72d50308930f2d8356cf00209730fb987d6c3c364e010b49532067f5e6881051d85eec2b4e2c6f13f68e8a2d10308fb0bb38b1bc7f263a28b040c2b54691a15ab05d59bc0612e61f73064585c2c7b4567018ffc9d8028e0317670673828ec3e761e470b7d8af8c146963018b7282b942eda2432ae80c5a74133a1da31b455d40675621742aa80c5a7411260c8b0b458262c12e61f730b798796c2e3616db05098584cdc03082329005380616da1f1cbb00c585467fd560185f285c8c198946018ed487bc2f403175b250085bcc11154a0193d38ae2ae4030a73048954806184662018b498768c3f397c018ed287e9417de36c904775d0061ab678010fb9832a460d178018ff88796c1ab609730fb98322c1756313118c84fffe10420d1897ffc98a43c7137ff84048324c2d660b2906ca4cffe15aa348d05d589fa463ed35ff8bdd829ec14761f3b0fd3887fe2ece2e0104614bbfe124e0b270b93828ec1a761f3b0bdd82bec2e762c6e9a7fc57542faa0c3517d94a3fe2b4e1fa7051d87cec187608fb053d8b1ba76ff08930fa582b2c12e60cf30fad82d6c2c260a130bd18218c2d261fc31b594b9fe727e0c929b3fc23ec2f11267f8b4e8224c2c260a1306118208c2f4608631479491fe3ee6171a9c3fc57542faa0c3516f185e427f7f08990fce4befe2f7a1f9c9bdfc26c42e5127bf8b9182312777f0809064985b54192a0a950bc4823ec2df60a3b0f9d8261c19ce08c50b918354a6d7f1e9d0fff82d742cae17b70b9f82afc14e608851cef492fe186616929c5fc3564154928bf861a829cc5f3d20bf8ff88224c16da16490b49832e4162a0b38999fc7d9415a9233f8be18344a7a7f0d0b0fa58d4fe3fb2305f041c4e4fe10e617b306a94c4fe146a0cc5059287a125c7f37831aef4d8fe66be3b8a931fc202411f616870bc385e242d0a3e92961fc7fc41a36171b04b987dcc2b56168b18c84ff7e18320c2097efc346c2e36089b04b987dcc2de60d0b0b4582bcc7b4535df861d823ec58dd39df8f4e8324c3dfa09fd0b298794c2fee17430ed48b10a55bf1ff106858286c59bd3cdf919787d2a59bf1f1d0b7882bc43ea22748946fc7fc42de23da317094fd7e3fe208930b4985db43c661e49056a4cd7e3fe208930fa58232c19960acb04b982dcc3ee60cf30fad8206c17561e1b05ad8584c14261fc30b49858cc3c661f1d056a879242ed9305f98778200240bf17bd0fec4fe7e1a7e2f9f85078767c19ae0d77055f876fc52c1239f84b987dcc19161f5b0f0d8807a733f166704b38c67e14760d3b061d823ec10f62c6e934fcca7c3fe13a9f85b982c2c15e1329f8645857ac493e1708964fc34ec12cd349f852485db2493f17311fe34e27e12220cf8944fc59c4175a2fb4904fc595c2f6e2c4315214dc7e1a36171b04b987dcc1436231f866d82a74193a1ff1044987bb413da3d48988fc7c4c169a1e67170fc78ec3b8d361f85818230c569a2d92950fc7fc42c921e490adc4f07e12d2323c960fc7fc4112620291a7e4e07e2e362efd0fb98d332403f202914644ffbe3fe21e730bb9825cc3ee60a1b0b4582a74193a0d6d17f44d7be2ce23b6e92f7c5eb47a9e394e94f7c35a4157131ef8bd68ef3a43df16ad1a7785d9c7a960a3b0fb18f12255df0bb313b782b54441a0d1a9677c9874168d34ef8b568acbc50622ed51d144c3be15e216f10b90833041901376f84428ef3a4edf34050b4e4edbe175a257495b7ce7dc2d39336f8b4e82da410721edd055c4d5be2f760a7b051d87cec124e17670fd38e8a25cdf1f1906404d9be2b4e0ba7051d834ec124e160719d74f1be45a61e409637c300410122be31e14821443f2222730bc44febe1876093b051d834ec2b4e08e71d144cebe4ee23ddb049c4f6be18020cb50ff489f3c12e939af8600897543d3931af8b6e822f43cd236d29757c30043d3a15a705d3828ec1a760c3b049387d1c2eea0b75065a82ad415ba0c750f204fcbe2d3a17191b7582af45af93b2f9d1689562565f33cf06494ccbe12063ce09197c25cc19553d2f9c1787a725a5f1e9d061d85cec43660a3b0f9d8569c2cce17270fa187c4c605e17129517c7a743e2617131da787d1c1a760ba71c17c7d0c1186302f863e8aef2405f0c0113b8824e417d227cf8ed087902779f0c931b678cf3e124e0b27051d834ec2b4e166704738a73e3e8608c30f8985c4c3ba63ce09b67c7a74609e0a3b0bb38833c12ce0d67069d82cec174e08c71cb84a33e2eea3e7105ba4833e3e26171315888ed3c6e1a1f429da7c7a742eea2b8f05ba48d3e4c9e0c009ea7c3004124e0b271db8891c2729f0c011827828ec11f617671f888d13c4c9f0d6705b38aac416761f3b046387dec4e61344f8f4e8324c3e26238f0b894c13e3d3a0b470b3385dd416ea1f130b898ae3e167a1e7d056e48e3e1146172310284b63e2d3a096910fa8db4c1672)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78f10640858843c42335d0678823442e1239733278c7ff4104616d2bc78c200416820ce9119e833c2e1e308010ff88224cd2e26571050082d041a821f410ba0833c42bea16b90adc8a87c12da0b3905ca85c24f4e216930b888260c19f20b310ed182662cae3080106408bb743c420cf0b4b8c5ff43ffa54413d38545c63ffa16e5055c505c63ce6177304b987dcc1436168b066d8b07acce317a510fe519c6102a37e8bd38c5a7414260c1314898277412455271864985b5497a14271868585c2c12e61f730fad8786c98a1547184c5991c615e242b10b785e1c63eca6700ac38c58546919687184b987dcc1436168b066d8807a80e30a310f645fec6fda246d105ea967429f630c010404879043b820d91049485a42b76308010b4e8208c2da63df505fe8d82c16821f9d0b5e832043c420d24aad8c598414020a60a2d8c57b4113979b1bf6891b42b363349104735a6c63fc21ec8a4d8c772415e171b1947f8230aa3631679059c586c6146a41b18f238251c14760d3b061d823ecad630b7b15e659ac62d3a276f1fae9af0414261fd93958c20f45f7d52b18f7082b94129142b1840087fc44f4e2e8b0b84532c6100254d11e7a8d234f6620973068585cac2b564931056a8334440520c81046d8326416e61dd916be82aac2f0a2b6ebd98c200419561f5b10149820415aa1dab05d582dcc3ee61f2b0b85924c419a21e710640832643bb217850b12524c610021f710f98832042ed21dd90fe285912dc6308010b4e8322c1516168b04b982dcc3ee60d0b0fa585cac15561773069593f445bba2c331b69826f42d7a1769064087cc43ee217850492520c63ee23d631a71540c61002348d056a832042b561f3118a953f462d3a08390fec8f3dc3ed27f50bde8cd98460315bd18b48877841b214bd18fdc82a5463d953d186569d642c7a308c50b1887862fba30cad2ee8c3634eb216dd18bb187c929ba3166704b3828ec1a7608fb04a38b7f2b3a309d51f8889ff456b171d18f4e87c4c2e2608a315f05fb4612f61f7b051d87cec124e176705b38a0c28da33e1905f882ec44da2203114185cb46124e0b270b93828ec1a761f3b04bd82bec2e76242caa68cf3d4691a3cf6a268c324c2cce1e67051d878ec2ece1f0712828354a81a30ce332c05fd4615e60a990b798226c3f39775191798354aaea3080904ca82a5444b97b518b4883642b6a308090649935442daa1e950b4a8354c2f120b2306818dfa29aa308090649828d42fca1fe50bc48a2f41aa56951840485b544cb9715184048324c146a1de505f28958abca30c010438858b478c61ea11ca859946529a1788a328c30043d3a1e39049c87e642f322828a928c7c4c2e26097d18d45f146131a5c51977f93202d8a3098d16375314640527451844982a744e060c9ca228c25b43ffa7790ac28c7fc411260b530b49857b4113a1e6d06b6820cc2e121765111e5de463fe215f5044e87b845fd17b91981c82aaab7231e9d060382a9c451973918f03878e2a7236591060058e461a5608ab19065f6466ede1f9704db82214eb230c0116979964673ce1f431beb828ec168e3a66a4c8c5eec516a087aa8c8c21443f220ce10f088e1043b9609730fad880a469a966918f4e824e45a123f0cad48c300410121f61047082e42a52329051ff790a4614366f010f0d57246180208090f2890242e9230c5504aa880a4691a1f5b0b6d825cc2de60d0b2848c262c7b45609186688320281230c01040482d441112088517cb5dc4610021ff12710924448d417b1184a18328c174e2c9f0f895cc4610120c930436829b41ade0ca3188f5b44618021e9d0f1a824d42cde167506518231c77321f12a488c200413920d153108833445ec6608106728211440d21dd90f8c832043ce6281304b987fac143624f30f8e5884610121fff3d7098b843d7e0957043b8257c187e173f0bb7877bc45920ca30f898599c3cce096706b3828ec3c760d3b059d823ec2f8e16270493827ec3ff60d8704a38231c2f1231a30ef2830043d3a081d06718c2a4191a28133750825043c820c71043a828b42c5a2be306ba87fb43e7a178d054a878643d921db9051a5eb8610120c930f328359418de0ca315cc58b863fe208933870825cc1a1615ab0ff58286c15e20ad505e487c74193a0ad312795c38610021ff10f398322c2d960c2b068d8296c3eb66ea1066082304db420bc90ae485cc4b2c173618f4e8324c13860bc3052e823bcff421f132310857943cce1e190f1d87feab2c3169d363082b5479ea1dab0bd5820e4759a0b730b7987e741796091b0f6e856e4193a0d390646823e4190667a13c3087abc11de15e53fd05b1862eca7fa134308320c1b1a67a13c30d8e84110a5da0b430c33e411f20899069c8798c2dca25d2bfd0c7a74192609c304778d34c47321f12b3d0c7a7419261efd0af78250c19c60ba7164f85c4ac743085f1c23822143e855da193c887d0adb430af1058585c2c16e61f730f558206c17561e1b056a98684151a2c1eb0d0c224cc60209e505698f3cadd43080104e88320414160d311d4f51a862e120c8b054585a2c3d16097305b987dcc19e60c0b068587d2c12160a2b0bb98572c15e23d3f285082744199a0a010b58542861002169d0668832043e320b210eec8b5f412d25620b390c5c443f9147218b4e87d9455ea43211e7a82264591609dd0fce50c8643ea09690fb282a1415aa1e451a9e876aaca4323990462514861002169d0449833941a8a16930fb485da43f3a0c81044c85a0c713d4e218b8c85854a4415621869c82af43ef14621865187c4c47320ac4b510c20042de22ce30578548861002582104b98302c1a161f4b0ad585bc43bb20ad504228330413a158218ff88322c12560cab0b8482cc4560a0c8517b19d8041b0a1dd8bbe0c200477d21f510468832043e32205cb5e0c5c6c1ab65dc0b9e0c76a43b5a63c1b4608214287833923177e977064ede1612b6e0c22b473ce41c104049a3045ece08510fc8828ec3fc208911b3f547061276307d1e4150706186a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x269f05d187e8c2d261f9d04b6833945951595984008234419e23d630f1083182c2b3169d044982e8c3f466e598b4987f0c3f397659b7548346c2e36089b04b987dcc2de60d0b362c5c966acd2276f0b8d8226c3ee616f3362cc5a2c15e67268ba2cc7a742ece08e7051d834ec130e0b271e49521661a1654090b85541662d3a6e010449501665fbe5268bfccd566414695f999ff79f8a47246290526048fc141436161b0f0d825cc16e61f730ba587d6c14160d4b043582dac2e167599b0cc85bc2ab330c930f6287d142d4626d30f425a666151a1ddea4ccc7ffc3fee0a6504df586662d3a276f21e093e24bb520a12a74cc224c153a2109064e59a663ffe0c8d0f46905c43dbd6a998ffc82eba95331fff06468bd9cd1820a3b047d9726658de7768b64ccb8042ece08e7051d834ec180e0b2719d7562663ffe1ff70b96826fae1332e7f065185d9c11ce0a3b069d8261c2cce1e87066287a1419c60b12bd8cc25dc2e5a0ad6b58cc324c103a0d530b3985d9c14761ee6be8cc342c3e16088b19a9825cc19e616f3068d82b2c2eb6276f2f54524668bd2276d06008202419263a49162c85fc44922097b06bd828ec3c7616870bc385f1c13f60d870ee3927a42baa47e92ff48354c16660d333bf487f34176215b10bd8879042f121e850fa2833143b821f8d203857fa619261ed30ae982332efd30c930599834cc2c5947e9860087a74192616b50f5a82b743c820bb132f487a14198a16a304268354c1666082cb2f4c7b8c717d45e993b68e9242fe22e733c74527a61802276d0bf88b4144922097b06bd82dec1aea0a3b0f1d834ec3d6a16870be38589c1b0e09470f20828d417627ce984048324c103a5f6906a985a8c627e22310b165e3a618021e9d0fda821d415ba1e410f51881e281d316a30fb682332bed30c930b59822cc2c597769854687b7aaed321351d2489db45a0a2a4312535ada618021ffb0f83831e43f721dc1048c5f5a6192617671c66898fa9ad3080905e885e24192a0a3504a3834ec16f633a8a4b4c940ca88225d2a8b4dd40411f561698ff8858544b021719056a823944a2631acab34dbaa4f4024fa9068d8584c12e61f4b30345c9a6165a6470a934c9dbc9f5162698b4e820e43fb21f691fdf5b1a63fe21e5b0bad825cc2de61e7306458222ce0d20af0a434c2a34a521706985989a8842e1160698b4e820e43fb2083d26c09b8a29f53169d04498be8c5fbe0a130b098308c10461f9d0bde8768c79461692a1d4c7a8c2fd208bcaed4c2014ab521f9d0bde8c98aab5308010b4e8224c133a1fc305ee820f42d262edd0bec85e8c14020d98af54db8a43fb16ea98b4e8224cf4021613050987e8c17461f9d0fe185a4c3eb60cdb0b6d825cc3ee616f3068585dcca8e174a98b4e8777466de51b10eec5e2a618021e9d3c94824e43c7238893d94828ec1876080723288e6bc3c8208d90410835f41ae97b2984bd8571c184e17f104d485aa450b25f40a194c20c4f25233af061d824ec14760d3b04bd82becc251792986038781c14760b3b047d85decc2533f110bf8504a6ef827710bf14c346cd0e2171ab714c5a742c2672b10509558a614b22770b314c2214b4514629849c8e6bc4ee15a29ae289a8a62baa17d5061a8b8045bc608e70673834ec3e76093b0b7d9b142a8531615068a85ac28853092d352491724ef9267c9041a96722a05336210bd7580a65c0217670473828ec1a76093b1a5b5df263b3e172d057b59f26b39215d50bea830d45c022de30bb3828ecc7930b4728e450f2673ce68c128e482d1c1476176710ff8b804999145c98efb85cb41a7d59c9b72490b243b3e0d3f36645472656a254c8b0e4c3004a38250c8bf64c20041802169d0f4e85cd42d6a1eb5056e87904197a0a210fce8320411d20cd104e050b262e5a0af70efb9b326110a5f48a664c7d0cce920c00aa64ce964ad820b271ead87e42b1930c0128e08e79cd18250c9b6e0907043c820be1042857d26180239e734608230c3e866749b9a485dd474b20b750f5a8a8742e4d734985a385d1c3e8e0a3b0f1d834ec18760abb047d8591c2f8e162704938329c3d4e1767152e9452619761dc7051385a9c128e3bf8b724c22148c92172d057b877dcb49146498ecf834fcb4932cef1d745a9262dae172d06bb5c9263ce608f31a46825cc19e61f4b0b958db4c16562ddcaa24c221443dd6449903e9c74419464a08ac24c5d1c3c761ec70ee38219c4f3a1df4a024c2d1c519a20e8afc4c8d3418756f898ed68eba29f130c6533585de262e8e2e1f04a659e26160608791c898fc4ab7133b7f27e85ae264ede5500a5c4c2eb4eb2173898f9582dcc12b56389853183492871309ad3cd85f62612723ddb0f1c5b62640fa71d106b39322416763ddb39c85e62612e65989864587d6c403d498986038781c14760b3b0bb38359cbd130c9306568e4429d13168b0f0d88c7aad130b0338d859a263f122f6aa344c316415b97a898ff88322c6cc2268ca544c32543fd9728986458262c12e616f3050d85b6c40520c9ca644cd10c1acd7489854885e22a9130a9d140990a42891317a50ad287ebab1130c0104938349c164e17271a49828ec3c760d3b0f9d85eec180e1e470edd82bec2e761e3915f183644146a16a10b7c93ec2861308b3051a5f4263b821610ae84cd7c46f364d09979b821443f76087b053d8d7fc3c760d3b0f9d87fec2c0e1fa71f5499a42fc1335f1051d830ec10a233af3fa08581acc13343d045e51826192617c70bb389f341aa54a098f338f6643d8952098bb385b9c15ce09472da8570265b7a0926b604c30143bb14c098fa58332ca81309730fb98322c3eb61e1b160f5a0261002089314828286c2c361e1b04b982dcc3ee61e0b0645829ac19d61f5b0505821ac16d6085b0b858f68c2de2647134b88bb74140216e1056088c4c6e2615f504b685a4cf4e21da3051985ed43e1961f1844985a4c2bda31d2af78c308c10465440a778c25cc3ee61f5b0f0d9d1428de3096d32785ebc610021ff1387887d9415aa) (ReplayFast.packedGroup 6 0x30fd0b89547965ec628f73d5250796f5ca0897069b87a3c143e1f1f04cf8767c14e67dd0bd72c7a741926736505ae85d743dfa09fd0b298595c2f6e0abf05398350c2b4e0ba70fd3828ec1a761f3b061d823ec3e8e0a7b06c69ad9490d20c0104968af8caecb1f91042882dd42eea0bc1192b5ad962dbe15ad1d745cd963d3a0c932a3287d7411ba09c30ae18314c3eae1e77052e8264c3b7e0a7306c693994125a2f63147b9ea943d5e568924348577a9ccb1e133b32c599c3cce0967051d878ec1a760c3b047d85a9c10f60ba72132c230c57c66c510fc882144910a0882aa32c2024192665a50436859b43f2e09b705278217c1a7e0a7306c69ee945ec628f73d5282abc6c3e4869066f5ee96125a7590add2c7d8c7f316ba5849385c9c14761f3b0b9d8bd9a874b1e3b0fe35f6962ece08e7051d834ec168e0b2733bc59696f34a0a7321625e69618021e9d21629849410d20c690534859a4fd4b7ca517b18a3dcf54a090f243485e3c8d4b0c1133c45ea962d3a1f6504b48838cc1026725041c97b1458657ca584969d294dd8a178ea652cea4c118574a58b469e294121e27911f895e29619261f6504b499c947daa27910b898230c2cce0903051d85e1c2ece61f906a959c963fe24cb13718878542e1208d13492877643e9608cb066582b2c12e60b730fb9833cc12561f2b05d587c2c4e7969258ee2830942c8a2d3d0fb85849618024e250620978961b1a6e258ad68ddba9c4b0c010404970942c821e5105a882224c44a52253762832daa44b168d2a2458896f84a168d1fcb5f09690d20cb6ae12c30043d3a7dd10f1a824d4166a0d81241282e7cdd8a4868a412c33d42d1a3453065787d9412d27dc50496859d4168e17470fa3828ec3c760d3b0b3d8771c174e2f8d0fa182c8c8c117dc58b4e8bf7c5ec628f71271982046826083904ee9d2a42d9609cb04b987dcc1a16177318fb98e42bd8b09dd23625bb16151a6ac4a762ce79c11861f433bbc8a9728d8b63913a5487dcc13956ac5a642825b41ada1e6d060e97d12858b0acf046f835dc19ae48c4a662c7d6c19b616db04b987dcc2de60d0b0bb994242918b0d8d2214998a4d33252910eef5fd162e5a4058afa2c30043d3a5db92f9c83274125a0b2d3422821a418d20a690b348305c3bae0acf048783634c28a088f1f6a85c4c2cce1e67051d878ec2f0e17670f83949c43e496145864994a142eca0b9523c28272416625785068791114e48a0a3b0bb38b0f4e889724584048324c2e0e15a70bdc87d0c3fc21f8310ae5d116192608870bb39dd42888b0b2306818c07411856845af429e212908b0b312bc25c11618021e9d0f1a824d4166a64f906c682c8cef121674abc2c5c642e222a84a3c2c20043fe2169d0b848ae3419160a8b0b4587a2c1316097305b987dcc19e616f30f7987d2c10160a2b0b3582bac3fb6171b0ae585b6cd8f24fd0af42c3004cd0a7a850b2083634b92166858600831049ef17a85aee8993e4195e0d8d06818cc4aa50b4cb1048a8785457117c8595f182144910a1f90a642d5224125a172d3f8282b3cf10b08df066b9a2161b1a4428a442c300410120be10ff08df043c817f05860087a74e7f2790521fc99fe4110a58050634859a41aba088f1f6a836342e2627910b3387d0c147617870f5387c94c3f208950b215e41610021ff1044982e5411ca53d9044e8286c3c3609730fb9879cc1916174b0615833ac14b61f5b0bed85c2c199617090b498e6f419020cd10bb487dc4759a1dd90598857246e2a0d98ac02c30043d3a43f906c699fe4fb221e35049a87bbc2cea0ce304638ee642e2567f98ff89d2e49962089d37188ad74baf173f985a983394110a5df8a1fcc7fc418124978aefcc30043d3a0c932a7c831a42cd20d8d337c828ec2f0e176706a982d8cc3f30c9313c887d0c3f060ab3068787c94e9f2088eb37cc7fc42b4e16670461857f43e2617130be18fb542da64cb137188785456ba4778ba7cc5854996154f9a7bc993e618021e9d0f1a824d4166a0d8d0b3a82d1c3e8e0a3b069d91824174e1f42a7bcc3634fb217779851d85eecc791677986c68e9628ef31edb04ed8576c12e60b730fb9879cc161608cb0455924c2baf30a1b0b0d8786c12e60b730fb9879cc3e56170b0665924c292f308010ff8877b4113a0a1b0b0d8786c1236097305b987dcc2de61e73049587cac2e160ccb0bd582b543b922ddd0fb88daf4c1216c79bf1c834e43f3a2d7d1f9787da42bba0c99064087c442f6a0cd1068682bd413817fb9840087fc411b60cdb0b6d82dcc3ee616f3052585dcc13161709059887dc4410a0cd1068883202bb7308010ff88224c14361e1b04b987dcc3ce60c8b062585d2c18560ceb052d87d6c2fb6170b066585c242d2617151cde8320419a217690fb88eb343bb20b310ae48ac541b317cb98b8482cc4737a60910fb85d2e611261ded0af694f64571a16930468823943eb60973068587d2c2e564930af9cc7d9412d2533904b987d2c3b9615ab1b698776415aa17fd1b8c883f2a6731ff10449879cc1916174b04958346c3eb617090b4985c5455ea3cf523909ecc4737a20e306cc584e690b2417118fb5f8e61126089d04b685a4c15060c63048a824ca8c731e9d0649820743c260b2306a985d9c3ece08e7051d878ec1a760b470fe38789c164e1fed056e87ed41aea084d0fe65c0e611260c1d0af685a4c19ca0a2337ecc77f42da54fd9861187912efb31fff23ec55f66182609dd050951f661b0617b5058656f66193a0a1b04b98c34ae7b30bbd0bda54f663fe208930ef68dca2fbb3169d0449941642c2616bd0fce87b74d3b2169304b689672d3b308930f1985e8c737a0a851c5683182fdb3080104498304cf4e2175304b6995c41a821f410afa56b662d3a300327448286c2c361f7304b982dcc17e6160b0635827ac17d61f5b05c582dac13b60b8d21ac97d6414260c1304ee8c50c3f395f59840085a7411260ba30fd1985642d261f9d0b09825b43bfa15dd0afa83504cae143598b4e8224cb2b2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x412dbb1691d02fc5b2b6f17e58b0cc1672336ebb16c20c464a5562d8404900b42d2e1f37050f8217c11be166f0bd6876a4110a0d8d27a082d1c3e8e08c7051d834ec167608fb043d85dec3f2217f105f8828a44681402dbae6834fc19ae0cef0ecf82afc1aee1dbf0ed4822141b1a29610ed69cf36d69a3b2ea9e6c224c15aa3b730b7285c44410a37150b495d73614e659cd06b785eb410627310ace6c2024c39a0d890b2b87d5cbe9961cd84048324c959a1e6504b2834dc3e3e099f2a2659b3612560cab064285892b59b09270bb38d13a959b17ad216697d343cee7ccca166c3634e6e97ccd8600820243d3a0c9304e1823bc3e26166705b3828ec3e760c3b047d87dec7e22554ca066dfec43faa4388afa6c3634e2196f4d86c68ddba9e9b1fff043b82d3c12be0c3f04df96d362f5a20f4b5a6c300410120927059385c9c14760d3b0f9d825ec15f6173b2aa6c2fc42fe21dd10be88f7c2b29b0ba50fb2825a4bc99714d8bdd821ec14760d3b061d95ac2bc9b1fff312687e5c136e0a4f042f87f7c187e1e3f069f829cc1b1a088525c4589363ffe504d069b87a3c143e0c9f144f8767aa89b17ad3226c36343b52088511a7828d4545e28cd0f23541363ffe4f8d043b82d3c12be35ef04df53e363d3a4b8d05ae85d742cae0abf06c685eb4e6e94b8da7469fc34159e0a7339249c0342f5a08850ed49a634111e518d0be1883043e25598d8bd882fc2d31b21f53b7a88a742f1d518db1c88f8343ee620e3041c9843458654e8d860087a743c6a09350baf8237c14e60d8d064985eb42cea0b470fa38231c14760d3b059d85d9c174e0d670f89982343b5e1e05046187d0c3ba63bccb046c87d4ebca1eeebf86c36343d3a0c9322868270c2b861f570f3b8297413261dbf05398244c3cce09670f1d834ec2d4e0ba704428e67c110608c2b286c5eb4469d450dac86924341aed590da8868335c921b0a733886c221463dd510db7069e832c21b09cb0be582eace9520ad4b706c2214151a760d8ed48a584cc5231ef0eef5e836e492700d044285a743b52296133148c7bcc7ea1ddf04969dbd4981229051071820e43c362c330fb982774c721700d862a880a479ea1f5b066d82b6c41c6083904b987dcc19e62c330ee585cac1a5615cb14ee8b63c150963f5a3ba87d9412d2724904428c7bc3b5266290eef9dbd42fde2c4318b08f53c11861f431b10857f4778217af1f989fd04a32176f58449887d4d9ea1f4b04658f3d412e60b73048a85b2c3eb60bcb059c945c42d256cf5840085a749fa21dd910718326458660c810f6e85b842b721dcb05e585f2c12e60b730fb9824ac3b5608ab16ee82b528eeb088518f7826bc3b52717539e05cdd63d3a0c930f7e827f42f6e0abf05398250c2b4e0ba7051d834ec11f63f111b295a5d615a23d62a4bac7d945991717585f09ab02a2eb51c11d248b414494d7e75840e85ec4114a4a8906165d9d615420bf0ab3ac2a348ce966759091820228ceb4fd12dc487d2c11960ccb0565825cc16e61f7306798346c3eb617db04ed8786c16b644758b4e8224cff6a1f9d06119c0e41026089d0bd18a622ff6b08933f1c8218c2bda39a3040955ed63ffe4db5066187d3c3d3e0b5f045f85afcbb6a15bf0539856b49ef15db58b968be8c52254db58fff9fd14d3ca1ebf04ab821dc169e0c9f04af830fc2e7e09bf37f2824b4165a5915064687ffc3d1a1edf3fea82ebc886a1def0671964d4d96a093b1ca4834ec11ce2e7eb65ac30043d3a7b35053a87ad43c820c71379a8599c147616870bc38249c2d0a0add06ac83292de6b781505898b9fc109a1f6721d2828b2f66b1e9d369a9e0545cfe17670473828ec1a760b4705938fbb2da6b1e9d0b338359c14760b3b04938231c7dd959358600820243d3a085d0f9185ad41626166704b38359c14760d3b059d830ec2b7608fb040385a1c2f0e087b04638af8c2d0a0d752068821d43daa0c950f2096f442f11443590fa85854996208e506729e414e9725db9242291e12ffab0c930fff85814852a1def252a973542dba1f230b5a99954abaa0c3b049d828ec1a761f2704738b9fc3c260b633cea55756f02a0c3538ea8b9faf3ab0d533b6a85abc902a20e2b8eac5d9c19ce0a3b0f9d822ec2f760b470b7d99652edab0b530b819d2e4117a31af0f34825ccce4a1f5b0bed82394f20a5db93f1c573563d3a78d5056e82c9c1a7608e7173f9e052f1ab0809044987ffc103a0cbd0fda87d8cccaa1f69339285d94172a08e5067287d94f20a74b90b57879b4bb72478504e49d9542d260c33231c830d45cfe17670fb38339c14761e3b0f9d87bec168e1fc70f1385bec3fda17890fe6835d43fc2281cbb2ac7d6c7c527fb8b32ac5a743f3a2c33068d8a68c9fa14a558600820243d3a0c930b338799c12ce0d67051d878ec1a760b3b061d82aec11f60927065385d9c197616a70573821ec118e2be3173f9965415ba1fb506ba87ad43c82095906488ef841b220ba1042187ec41aa617890591919c43fc21f02b2cac300410121fff0b6e85ad41aea08750f2082504f52a1e6904b485abc17c20d91061082a4418621788bd4ac20046da6672504b9823943ce636bd064050a5610121e9d067182254d62a16670f338259c14761e3b069d823ec2d0e1787049385d9c71c61dc704a385a145cfe1e59045282b7410e21f230b5a99942d62b1e9d3c0a82c4c5cfe1f230fb38239c3c760d3b0fc387a1c164e1685056e879643e495915b70a8b9fc2ece08e7051d834ec168e093b05938929adc2b1fff3e0a85abc3eca09693392877bc501a3949202497a24a42b1667051d8249c494d7c15bc0a8599c12ce0a3b069d830ecc82b08fb043d9a052f02b3151154e97a22d02b0d053e42520563ffe1f6504b499c943bde3e0d067188cfadfcb6de50fff95794106a2e7f0bb38239c19ce0a3b069d87cec2f76093b0b7d921a458de1edeb6f2c7ffc3d1a45e4baf2cb034192555e58fff9e7948bcb48690f6f5e7962b5a59e5a024890a2d3cb088520f2527963e4a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54439f8899432c8870af70bd69b5b2f08770430fcb826dcf7060a2eb821c3004101257830f2882d443d1208890beb87c147f2d5783af128225c179e7b838f828bcdc2b5a5390a5c1c7ffc19b2536d34c18225c1a6e1e8f050f87c7c193e099f0ecf829ccf3070d8d2cc1c2214a7a16983860087a743ffe6d0304d985f548b5a40830f5f8255c10ee095f061f85cfc3fee09bf0432972f45cfe176f0bb38239c14760d3b05a38599c12760b270ad68328c162670990fb1858c4e1070add0f209820e2d6a2f0ca041c324c14e61fb306398237c1a7e0cd7055f835dc3b7e0d530bb38239c14760d3b05a3824ec164e0d8d18545b40e3ffe7bfd05678237c1a7e0cd704df8283c157e0d770edf8a174115a66030ad98315412aa088506c6910a4431d660384429a2141b1a1ff12e288777cd3324859148282bc41436161b048d825cc16e616f306458312c18560ceb052d87d6c2fb60b8b05e58216c13b617ab276285ebc77d224850b8482f24a7997bfd8600820243d3a0c930fff94bf410da0a6d0fcb826dc149e085f0fef830fc3c7e1df70432924f41ade15ad06518b354e62216670f33858c414761e3b061d85f1c124e1dc70f20825342d6a0add063a96e92a5fb0c01040487ffcaefa0a410f288354416a208770f4085b5c10ca493d061b856b419464621166a8799c3c761ffb0ee3878642d6a174cabbec7ffc2b5a4b5d365e87afc12ae0b4f04af85cfc3fee08650600820243d3a1fff1ca490124932278150b338799c14761e3b047d85a1c2f8e09270bb3826ec3ff60d8704538af8c494e0c8d0f4687b7ccf7a5cbd0bb78328c80fa0add238e9ecd43f6a1eb50f2087864634617890b08822443f620d91051687754189a6448a03ec30042d6a0d75043a8790414321631330459ef61002169d0f4e87ffc18aa095510148587483ba3cf51a4687d6c11b60cdb056d85dbc12e60b730fb9833cc19460d0b0ee582bac2e363d0b0ae5918f43f3a36d3065e87af4157a1e6906b482b743e1a0c810b5a822f41642343d0ba887dc2b97b09852bda5b2f63d3a0c93245e984f43dfa09fd0bfb82194927a409ca45ec300410121e9d064987d7411ba09c30ae18770c3eae0c0f068982194927a16670f33823bc14761e3b061d823ec2f8e1dc72c9e858c414621e410bc4821d43f620a2cac9ec5d343d6a7360a49ec26143eca41dd34f2584f6f87a0c9337a6822141b1a279104619c1142fa664f8a31ec20042d3a0b690f6e8cdbc2b721dd9059c85b845cdd7c3d860087a7410d20c690b34879742eee08650442836344f221f4304619fb7418aa095510148f3d43eb608db066d82b6c12e60b730fb9833cc1a161dcb0555834ac2e363d0b0ae5907742e1e7b9d06428b3542ea27e2d0b3387dc47daa088f051d824c42f0e0ca4a0eec25a4e0197edda56e93b74d3ca170ea76ec328c59aa1e670f1d8361c2d4e08c505f28220a95bb169d06499d2941206170f06518b3542cce1e67051d878ec2f0e176706c38354c118a1733055987e0c2eca1f2506878223c2e3216151e7a8b22cd8120b6906b48b0cc2d7a5030a5aec7ffcdaba1ff70bbb87bdc181e17f737a65b57610ca649d062a82554405274911e7a8d2343eb608db066d82b6c2db6097305b987dcc19e616f306058342c3b960a1b1e9f82aac1a56171b0ae58262c2de20af1064285d4412627e2d3e4e90e74f73a1e9d0fff94e7412ae095f0bb7877bc461e0ca3166a881f419c60c8d0f468599c3cce699d0f6f5ee7618021e9d0434859a48c42170ea9cec3634da22376ea1cec7a74192609c30ae182f0cff420bef058985b542cce26ad04525a67614761e3b0be38229cad3a0add0b6e85ad46da631af0f348d0f2ad3b169d065e87ed45866162d05b487b7415da15b90b8e85b8451bd7c9d8f4e8324c3ffe09fd0b9f83634cf41649d8f4e8324c3ffe51e53fb697c743dfa09fd0b9f9027616de0d8d3d8857c763ffe6bed0f5f82d3c12be6d1d0bb751c7619260ce305b187a141aa60be531e895802c63b1fff064687a34583e1edeb68ec202419261fff23f6832343d1a66990f6f9302490b229050b7882bc41436161b048d85d4412620ca3166a825cc16e616f30b338799c12ce1f5b05c58352c1796085b04ed85eac14761e3b069d904a411f615fb0b4385d9c1b0e094705d78af8cd2a21605051a82f943bca0d530bc482a4472a147ed966a88b2480925214b5f6c7a74192665ed0fae82374138615c3052e8264ccd5a0d1306c69d992cbdb0c010f4e8324c1b1a6d111bb7821a418d20a690b3485c3c8c42088506518b3542ea216670f338259c2de20a3b0f1d834ec2e1617870bb38361c174e1f73046287d0c175617650b6a82f9415aa744506a98343c2e6616150f928223afedb0c010fff821041882165704ab87d5ced5a0d8d1de756db6497e0d52b5b6c28d43e4a26ad0f2354db6b29a7aacb1b6c76a4110a712d2856932b2dadb080906498799412ca0897069b87c7cc899596d8600820243ec208e13b56876a42f21416d8404823ec2bf61789064a8defaecdb1da90442836345886296118b09d83419ea69993e368a414125a73ccbe36c286c12e66fad1b1085ebcc0da17bb043d828ec1a760c3b047d82dec3b5a6674b036c21443f220ce10f088d352df5b0c0104048249c164e1727051d834ec3e7617bb04bd82bec2e7608510fc889d0419c21e110f208d3543bc274890bd7516b63ffe0b4f053982b3ad35b15b12fa0526b6130e0d87051d878ec187608fb06bd8af32dd5b1fff044285cfaed5b1fff04428255acd5b1fff044287afaf55b0c010f4e93d34ac5a08690b348305c1302170f056785eb4da594cadb456823ec2df60a3b0f9d8599c19ce2d2cb456c20242f121de53396542b61362572d0bc3828ec12f61e470b339f4b42be1572d84d885c92ce5b08090bc4877443e8a098706c3828ec3c7617670f338b4b2fa5b0a350ba287c4ada5b1da90442836348259552d8404824a42c521f9105f88f0d410f5492d8b0882142e25b16d51ddf87744ca81) (ReplayFast.packedGroup 6 0x7d738b3382d9c14761f3b047d87deccae720ed0404515ce15aa0b6d1b0e565ce12160aab1b84525ce2cce1e6704b3828ec3c760d3b047d94822dce709d505ea8fc449ba216fb170e97a22f4e70ba734c0834ec2b627752b939c324c160e1f670f9c8354c3fca6b68b639c301499654c738fc88f0a472420bf0b239c56b48d8544738f4e8324cdb661efd04fe8594c3ca616570bdb856b49f655fb3963782a342dbd4fb3b7568350c2b4e0ba70fd3828ec1a761f3b061d823ec3e8e0a7b06008af8c1b1a5764b6d9d66cc3f2e09b70f1f9e60acb67093927a9878e2f3671e072328566ce3d3a0c932a598270c2b860a530fab879dc14ba099306c691acc2b5a1e12b359c2c147e2546b38b338799c12ce0a3b0f1d834ec187608fb0b53821ec174e6cb3b35690992996708b925c15d2ceab620800aa59c3634dc4a0897069b9660ab1670d2106865a2ce1a820c80a459c20043fe2169d0468833443ce21709064582a2c2d16097305b987dcc2fe61fab06b587b6c2be617730b8d82784e0720c810fce87cd419320bb50f7a8783419417933862a9ff4c405169338bdd821ec14760d3b049387d1c74b17e338ff88224c1ada23dca719c58c410326448ab19c324418621e40a319c7a7419261f6305b189a7294670a1b04b9879cc19167432a119c5e241522172906c8930ce3f623040ba19c20042c361e1b05b987dcc1716170b2819823449061503384009f2e43fe14033867082522ffa708010fad8336cecaa09730fb9823441a160d8b0bb9920c2d7a70c0529e952f4e19c20a9106c854f4e11261f652369825a45dca0b45048a82ce42d2617531e0f5174e124e1727051d87cec12f6173b28e9c76a4c3a70c010bf882fc43fa26ed385d8879029da70ba524ba5db4e19b668d2ab69c26d42fc20bf4a369c2e94667d7ad3843d82e9c10a208c30670857f42be962d38bdd8364285a75629056e5f34eb522356f04cb5b34efb122771049c831bc735e17a50fb2961c42ddd68d3901493a2291a708930fff8772c2e560b9b191e879142ea60802a7a9d49443d39775385bd82fc2aea71fff33f183234d6a60d8d0b9f5ad4e3ffe6d5306c687afc169e0c3f3aa95f54e17d217990f205b54e3ffe0d8d04af5d54e3ffe4b9304d9820d4186a0d8d04ab821dc193e09bf0f178b9fc2ece08e7051d834ec12f60c07049d82c9c8ca27d89049c878e4175e176f0f348e6bc3eca1def0b0a87a94691a0ad50ad5876ac2f56097305b985bcc19160d1b0fad82f2c12361e8d318e87b7c125a5e13210987fdc3dc20bf104989ea2297271fff27f190e4c1b1a0c9ea1c9d364cfb271fff044285c143c5d4d938fff8363412ae08770f17856b43ffe409328c987a343dbd51938fff9216482e2749314828286c12e60c8b1ca4883d4b1261ff70bd285dbc59aa166706b3828ec167609270f039448ad927501334099f622e9271755101485b6c2de6098b2c49c7ffc729220f50ffb8f68cdb12176ea049c7ffc729220f50ffb9e0542cce0d67051d82cec124e1e0723289f62412721e3905d785dbc3cd239af0fb285e943bde16151a4687a343dbe5e131014824743eb6765504b9823441b1652b0af09c20043fe20ad50ad5876ac12e60b7306458346c3eb60bcb210987b842dc235bca109c5a7411260cb90adc8d3542ffa1ffd04bc87e742d260c6330f85a04e180e1e07051d98a8aa0270c3b049d828ec1a76166704738d13a9fc71fff06c6826faafc73a49219459f8e3ffe4da305678237c1a7e0cd70597826fc3b3e0abf06bb876fc3e0a5463179b9fd8c125a5c51103b8777cd33235f1051d823ec2ece2be33e918a4141436161b04b982dcc179658e30677934243eca0ce13271834ec2c0e09392328879a42f5e15b93036857f46bfd64e3843d82e9cc0da5028ac71df6246cde16071b10834ec2f5e087b30365fd8e3d3a4b630493828ec2ff60c0705a38569c127208c3069e9390a96c71e9d179b8d7c4147608fb3a319658cfb12366f04838230c3e861f3b06638a33ab2c70cef30b18283ccce2749124625858e7e221e9d16218c30cf4c61f43049c829f4120e3d4305ba5e98e18021e9d16219342461861f430ee0821742cfa0d190f1c8b2343ff574639d97910a2a8c709b3061a8b8042ece08e7051d834ec180e093b05938cebc19de09390f1c919443eca39af0bd785fbc3d4a16151a4682b5417561f730b859b68c125a215322145b68e63ee3f9ea6d1c7ffc88461ebf04ab821dc169e0c9f04af830fc2e7e1e2f2951826cc106a2e7f0bb38239c14760d3b0603824ec164e34b7049685eb4a2461ff6a951c5c14854562a39dcc96b3285470c010f4e87ffce6461ff70bd6897bc7a9e4623051d823eca8863f110f8985c4c769e174704638331c3c760b3b0f9d87fec2ef609070bf8824e42f82173d068c5cc8e8646092d3191c8b24541d4323ba919f48e2b660c5504aa85d54431d7523903b9148c45925122a291c301c3c0e0a3b059d85d9c1ace2e0aa891c7ffc12721e393ec491944735e176f0ef791224f0e20baea311c3004180e0b471827824e43c72177505ba85c9c10421da11aa45b08e12721e393a11c5fa48d11542385a38c67c3e8d4423860087a7419260a7338e1821a418d21e8f05278253c119e1e5d0f0787c1414720c0705038581c3c0e0a3b0f1d834ec167617670b5382e9c1ace08c30fa19670c12060d530b99856b42e2559c386498220c3ba64b42b8e1c30043d3a7343050f8217c2cbe175f06c0859743f9e1f05366151b0e1926167505a387d1c118e0a3b069d82cec2ece0ba706b38a73ad9874f4105a385d1c3e8e08c70663828ec3c760d3b059d87cec2ece1ffb05d38359c120e1f43049c8346419266b4306a985ccc2d5a1712b5a1c5c8c968715ad0f895cd0e3d3a0c93232187bf413fa16570bdb831742c5e09430f828569c3b4e0ba7051d878ec1a760c3b0ffd8581c3e8e09390ad69390e18020b750bba880bc7ffd46438f4e8324cf08609c30ae18314c14a61f570f3b8297413260d2f0f829d994e401))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba7047387d0c665e08c2a51dc20243c1e0a393c948301c2c0e1e07051d834ec167608fb043d85dec3f22085105f887d247241703b842885fc417a21610a01dc32b4e1e60c010f4e82ea410d20c690534859a43fce0c1704eb8775c2d1e0d8f06278793c3e9e1e5d34ed82aa4e2b575db8f238251c14760d3b047d82deccae569db93c892624110a0a390f0798e6c9736170f05d299acc2f1e535b0bb282f542daa1fe53f2d9036ce2b61671230d9fa947e0a1e731a468363412e616150f0a8230c3db60d0f15c6857f492e6365d0be187c4a81b70805068783634e88a08c3304d828ec17720ce70bdd85c1c3c8e1f3b0b7d8858aa6b70c9324ad820141a1e0d8d046187d0c1a061f8306a985d9c8e020a3b0b4a9c91292b7515b38add866c2eed515b8b389b96c13aa57eabf2dcfb5493ca088eb72dc2024f8b64db5230d8fb54111e171335b683254152a16672268828ec3fc2367ebe2dcfc143ce60d730bb98363412e60b730fb98ea0414360a4b0b458336c1a7609672f4485d9c19ce47010546828ec3e760a15100f85eec2df6097121e552e6e19462cd50af299482c737090f363983014c33617770432836341186719b0b878b3549dba0d6718608d0a2e3371f6504b49066ac3376e7329b95066e3fe23f050fd0879cc2ee608f31a468363412e61f73067983154118617f306c58772c2e5615ab0fcd87b6c2d1609cb066d82cac2bfa44f31c2082ae4109215e1124282ce2c1370c93398d8354afe370c93047d833ec2df60a3b0f1d87cec2e0e0c87067387ee445e631ecb98ddd1143f0639f2b18dc7ffce1e61e570fdb8353c3cbe095f390d9992aca3709053cf55146e140a4650bc8dc5a1c2f0e168506525246ed8e60d711f82879cc2ee609730fb98772c2e5615ab04e58336cd7a5461b862a8255411aa348d1f82932c2e43748cb310d5486e3f621788b10dc7ffc41ea1ff7059688b249fd66beb0b579bfacd8e61e2f2ba99e0543ff2166706b382ebc14760b3b04939e6cadfd753f337d553fae13aa0bd52bf5caf8c8e0208fb051d8599cbd116beb8fff9e0549532166706b39beac14760b3b04938781c93d6176f0bd2967acf3d72ea90f1c567ae3ffe6f6b0f17527ae194615e5060087a748092781524c8881f4a3924e330b338799c12ce2b590f468790414761e3b069d821d42d0e16470be38329c3d4e0d8704538251c80fa0a35056e9a544aea21f6305218ef841ab209a11bff858b2ded70c01040487ffc130a394920249e054932251c90b338799c12ce1e8d051d878ec1a761edf047d857ec2ece1dc705738251cd8d61def3c9995ed4100a0baf3d35828d4a8d616950f5a85e243c821fe1064883642f4d70c0104048324c2fca1fe50bc48354c15220d9126198e542d8d742950671964d4d969546b86008202419260a350f4a85a541aa61789059187f846fd20d912b198fe42df57097106b885dc42d3a1fff1ca490124f02a499128e48599c3cce096706b387a3414761e3b069d82cec3dbe08fb0b438249c194e1ea70bb385b9c1b0e08a70b5382b9c128e1e0715f19bcac3c5e6d892328878e41272176f05d782c64735e1e691ce4877bc2d5e16150ffc87d94691a5e130ad9876cc40521f5b046d825cc16e627f505558596c133a6388b795c7fc410121fff1f82879cc1ae61773047982bcc12e60b730fb9833cc2de60d8b0ee585cac2b560d6b050d87b6c14960aab0b458272c19b60b2b044d880a4a59659cb0bb7940ac87961655040282ebcf8560a350b4a85e243f121fe10b84836443c222084be15c7fc410120c930bf287f942f120d5304e482a441866170915c4900cc1b21502b8ff8820242d3a0a1505ca9f8cc146a089d0bf29c0e474d21ded0bc487e742e120cbd04a492f4c188543cb8ff882024691a08e50b8482724410a17890f0887f841b2159cb860087a743ffe09850651901f42bca0c85056e828d49c661fb52ba89a5443c820a4305d78ef84560a0d590ef754b2e11260c930fff85abc180a44f30bb78328c80fa6d350f8185cd4b0a244512db65232e3fe21fff0bfc834142c0a7d930b5782ebc996620f50ffb821947e0a0b2d0f39835cc2ee6097305b987dcc1b161dcb0ad58286c3f361edb05158596c3fb6168b066d880a4729240493c0a8599c147609271253832343d1a1edf1df49ef42cc971fff2d25883d43fed5a4bae859f12c191a63f33ec9833641a0a5c4abe25dd12ca8955c4b8fff85abc180a6d5cba25c5fe4c5e5544b8fff88b248092670b0f1782194a09657f312535412e10020c010ff887a743ffe081d334c87a343dbe4859318582bc42de2176f049885d4419462cd50b338799c12ce0a3b0f1d834ec11f616870be38589c124e17670b738361c114e094715f19022c520a0a1b04b98322c14d60ceb3934901f415ba7b35065e87d8c3f6a1eb50b168790415da0a21064085ed446261f510f8685c24190609c905989c5443fda0a950ef75022e3ffe08d5265985abc2bca0a353c749f3a2ce171fff319187a343dbe630b0bb78b354b8126c92b185c5e94998a202924345742e9be653f32685c7fc43ffe7bf3334c87a347e0a1edf1164878bc84e257f336499b3cc2ede0a3b0bd285d9c5c160d67264482cec3cd21e070f1c91944735e39c905d7877bc2d5e1ff90b0a87d94bc261db3101487d6c11b616db04b982dcc2de61df306c58292c131659590b8494f6416626720abf9c249c147616673c0a5efce3ffe3c0f20b887b7ce7e754231a1454fce191a63f3b4608e52480927cf31cd98929a9be71fff0bfc90bcc3ce6177304b987dcc1b161dcb0ad58286c3f361edb0b458336c40527d93318e834142c0a16af05d7967948fda1edf0bb7892148da562f38fff9d3ca85e73f053ec95f3ce3ffe0c8d2e4c5b3ce180e166732d95d3cefb264cb3068285aba89e753d30fb2825a470c568f38493891644da170f3860087a7414e644730f1a824d4143e085f0b2f85d7c110a0d8d32395edce101208fb04038221c677a1788a9b9df5cc49225e88a1b9c2a643f39) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd90ba087e14188a0c81056a87884122a09253dc885a4a932f169d0449879cc1ae617730579825cc16e61f730b798796c3fb60cdb044d89dbc1026082306118ae342d261f9d0ef6878545a856c978567916b482757497b24b83634f12d649784d982ecc902d7897bc0b857542faa0c3522d68b80418ca17670fb3828ec3c7609870fc39705c2d3a44170bbb9145c2b461f25044785e8c10c657e7200b9579c3f3a1fc33ca08584c5ffa3f04a28bc7fc4997664872a4387dcc2d161e6b0b758306c2bb6201f05469ce1c3eea4a470f8e85bb43bda17093ea3825cc3cb60c130be18208c118a170eae0bc3014100a090f068792e043c867d80a20bc2ab449217817b40b83194902d6817a4f39205e82760aceb80bc2a34c2723fef1f825005e1a36089b04b985bcc15e63f051e9f55f9e4ede177d068d82c6c1136097305b985bcc1a16165b05798fc14e4b20af104b182cc4fb8d55e7ad339ab9c2d3a58671f8289dbc8dcd49e78b4e9fa1c2eee41c70ad19de9cb0ce276f25b39539cd5ce3f052373dfd14ba0279410fce5ab9e3ce6177304b987dcc2b561feb050d85a2c19b6201f05468fd7aa9cf0c053f338243c12e60d0b0ff58286c3cb616130be199d9c2de23f052c3d9d1042f1e0a8d1ff759d9e3fe20a4929ec85db4151a0c9ca5b3c224ce10e5a673f33825cc1a160a1b0f8e858cca7b21693046d8336c16e61f730b2d85dcc7e0a7f452e809a88412c57e678449879cc3eb63f050b499fd142f46170f26938223ab4cf626704b9879cca8823f053ca05899e11261f4b050d8796c3e3a16330b498336c3ee617731f8293e22b0cf0893068d85c6cfc5209730fb982a343fd60a1b066d9661c65a577a78ff88224c152642a70fa982b4c16da096d35e085e3c3ee6168b05d585c24fd4e161313b791a941a36089b0487825cc2de60c05068582bcc15aa3f0524d85fa9e3fe21e5b0bad825cc2de61e7304458fc1415e228633634877242e1e088f269382b52854f169d3093825cc3ce60c8b068d8296c3eb63f0513b79fd14dd52170f2b938584c16b66c6906798223c12c60acb26938817aae4f1ff10b4e85f0c3f8645bb0fce8223c2f7a4d273e8c8bdcc924e0af113a487c729a4f0c0504028243c1a1e15e5044a9adb4fe362be2a493df46443c66fc70b785849e2d3a08930685856ac14361e5b0f8e82a742dda1ded054685e3cfb8e16130be18234c10461fc30b8795f1c3f3a2a3304318fc142f42587b0447835cce8820b7304878242c180a16b1056a833c4df8f0a150ba890d1c3e4957c7840085c6c11361f730b7985a2c15e63f05156f8fa8c79920af0bee3c7fc44ede177d058d85c6c11360b730fb985bcc2cb6168b05798258c2e123f0535105071e3fe24cbb32439521c3ee6168b05d5879ac2dd60c1b0aed8807c151a178f0fba9ce1c948e1f1d0b76877b42e121ee53ea3825cc1a161e5b06098284c2f86082313b785c3c8d4a089b048785bcc180a0af3056a8fc14142a6a210b7882bc4111e1751049885c94868f4c4105625f51e1002169d0f398782c1a363f0513b79fd141426095b05ad85d6cd8d20b73067985bcc1a960acb044585bc415e216b10b9085f6464c61fc30bee8a2a2948f08010b4e8224c143a1f5306698304c3cb6095b05ad85d6c12e60b73067985bcc3ce60d1b05058326c1596088b1f8289dbc51be16f1066088c4c1582163d0bec87e743b7a1fbd04465ce1e112616930af687c74b30e276f05098796c2eb609730b79879cc11164186acc3c346c113609730b798342c15e641879f829ba02fd0f089339fd932ecc90e54870fb985a2c403e0a8d0bc7876a4155a5b070be19021c2d260c3306499e9cc1186090311c95521e2e3678bab243c7d6c19b609730fb98796c2e3658bab843c224c2dda7cbb1f395021e1046170f041882b14130e0d87051d878ec11f60d7b309456c1e2d3a089335e08304c3ee61e5b0ff985a2c139617cb04d582eac18361e1b066d8576c12e6201f068d82a6c151a276f0bc79ebec3b52744104879201c152616e5056a9301c2da61f1d05fe820343bda0c0d0fce821f411320a990f8a5301e11260a1d066982db4d5020b390f5c8a7bc2bc14807844985a4c186615ed0f8e8324cc602176d3aed8924415aa20bf06a98285412d20a3505f285c3ae7f715a3217d85c3c95f6178f0ed49ebec155a71fb04119af043ee6168b05d58786c2bb6637ab8fdc224c3b527441048787d9484f66bc10fb982eac19b60ad50f1985a4af5f70c050487876a4e8814afb854690f04520a39612f7850beefef60c0504028243c1a1e1da90af28ee04e1f60d3b05c3823142c9a1f44b87dcee041a760b7b207dc20c42fe17f7b8556925ececf66bc10fb985a2c17561e1b066d8576c403e0a8d0bc7876a4c6f71ff10449991ecf4e6088f2abd82b4c8ae5557b8ff887c743bda17091454857f41185497b84499d9ecd7821f73066d85a4c2f46088f0ed4991eaecf717c3041882b14130e0d87051d878ec11f60d7b293dcfc44cae5627b85b982aaa84f715a30ef197bc412e61e5b133f951ee111e647b8bd883294535a0bf0ac3dc2f5457c61da9047d85ddc14763f0504c3879cc2ee60af30462825cc3ee616f30b878796c19b6089b13b794164142563bb8b4e8224ca0b208630bd187e742d26096d06729bf628b77169d335d8224ab3771fff245d8795a937708930f2d8880c1ab561bb868d85c6c12e61f73050d8336c98a176bb85568b164cae566bb843185e8cdcb17abb9f829d662b5771dad28ba5aaee724643c118018284c1436263130ac5f2ee17461eed0f8e932ee14361e1b04b987dcc1a3678bb86ad962ee4ede0a12b45dc2a343d2d48bbb8798235ae1774e990509542eed1826ba51cf394724fb4a0b470ba387d1c6c420a3b0f1d834ec18760abb047d8591c2f8e1627065387a9ca2915d3b8b768f80c193a276f050d8786c12e61f730fad8356cd78261590509544ee3be64ef105f9504ee2bc6403abf1dc5bb4151a728920b892164ac773f053934598ee1926) (ReplayFast.packedGroup 6 0x915056a987c417560a830fb987e7418464796ba77c224c2b561e5b056a8204c122a0c233c5b85a4ae1df656f0449543be11261fff1d248b4144eda4baf045c87d9412d21da90f469474c58b21edf04bd835ec14761e3b055d832ec3ff61dc728379f1bcfcde656f93b78abbc1a36171b048a825cc3ee61edb066d91bc42d257e6f8400830043ffe56753a3782f64932e0b190b8c82484175e0c8104a08790410ea426f864882e82f8df08cb2aa782dcc13b646f0ba37c224c17c617a304319935c89ae1f730b498576c8de1506f8600820243d3a0bb10ad8879042f121eb50fe887784184216190b9e8f0342e994baf8fff85abc3b5241b128e98341449222c5904bd835ece29a0a3b0f1d82aec2bf60807068385f1c2c4e0a67065d87fec3e0e7e2f3f979d4bc10120c930b169cabc3fca17e519ee8354ae55f0c01040487a741926081d369796cbc1aa61fed0594834a4e71e0d9104e982f843c820d750b5a82b7412b27272bf97c30043d3a08750fda829d43c820add2397c7f4417c23fdead97c30041012081d0b169b4bc3fda0d2905d08c1041b216d2fafb49dfa4e71d752f8600820243d3a0bb10ad8879042f121eb50fe88284418420c191f765f8be180215a32fe7918bca45e0bb10be68e8e28c5f1fff0bb29e9acd05e0baf0b0a8abbaa45f0c013c178278c3f6a0d750f5a8790417421e91064887ce45de9782f8649834cc8611682f8fff85d94f4d60baf3a9b85854e8020812afe7c7a741926097d04f182d643d260d333d3588c72b79f0c01040487a7419261fff0ef785ec474922d0513b6876a4a3a62491162c825ec1af60a3b0f1d85a1c2f0e09fb0ee385a14c19e16af06829d33c114a538f0b7187b8cd63215d30f6982b742d6a5fe904a682f443fa215cd0bc48f1cc82d974cf84048324c2daa15d5054a832549ad20d530bc4823b4d36160cf8fb2825a4fc9e0b1923a782294142a3cf5157782f628e9f0c010f4e8324c2dc61ee306a982b74154616b506ba821d43b9a1e410fe885d32aa9f08930fa58332c79ea09730fb98322c3eb61e1b0b499f8cc8b617e4f840487a74192623ad3c8d828542daa1ed50aea82a54192a1ee33cc7935a41aa61789056e85f0c11da16b504665d13e3b520bf104bd82dec14760d3b320a5a13e12f60b7b051d834ec124e176705d38b80473016f8f952182dd410ea3670abc7c76a41b1a29611d169a3cc4ab16b8f86c69563a971f70f3066b5ce3e3b5261b0a9c7c76a4836251d3051a825ec3fca17e5051d9f5a2ab1f28bf0ed48c5846f25798f8fb2825a48da6278b31c85c63e180208090ed485fc410a215c10fa497d029d1f70f30edf5da3ea9ee57f704118308cb91e0a150b9285e1c3f0e0a3b0f1d825ec19f6527aae47c5a74ae1e1f5b066d825cc3ee61f4b0ad585c6c15aa1f9d0bb28311417b20899068789c14112a1da93aed828d2ae1f08930b499243c1a1e0895357b85c94190617870fc3828ec3c7661f10f23833ec3ece09731f888b8042b560a350bb282b52921f169d350782b5479ea15ab04b985b2c18560d1b0fce822642d060bd90bbc825a41a716a0f8b4e82394188a740f05ec87d2c12e60d1b24b485a0c3f39740f8ff885a7411321f190fce82c6c2e360b730fb98242c14961fdb0b4582ac42e120bed1b39824caafef1ff1044991e5c10261f730f2d8256c16b6168b0b1582eac19b6083b04b982dcc19e61e7304958346c14161f2b056582a14c5ee0ad50672823942d2617091281824cc19066af70687989a48a4238ad0b685abde112a17250afc8bcb4108d62f7850a82e542e4a09450bc387e1c2ea235fcaa7bc9dbc3fc60d1b058d85c6c3e36097305b987dcc19e6172b0ad587b6c3fb6168b066d82cac150a4ed30487995dc1a1e08950b9285e1c3f0e0a3b0f1d8569c3ece2e01304d8340c118565778449959dc142a0b95058a85c94587e16930bc382db451520a3b0afe8569c970208c2ab3bc7fc411260ad50672823942d26170905f68260c12656277beeb9dadc4ede1fe3068d82c6c2e36097305b987dcc2b561edb051582aac3fb6168b04e58336c986e1ff104499b6dc2d260b5306728abbc142a1e153a2285c2414760b6d14548569c2bfa270504615b6de3fe20c930619824548da60ad5048785d9411ca170905f6824cc19067d810fa1932942b4e0d0317495dade2d3a08932f1b8208c184675370687952dc3e960973068d87d6c3f3a1693054c82454a26e3cf4aa5bd3f44f16e27053f9b5e2de2d3a1f5b066d825cc3ee615ab0bb985c6cd72d7f378b4e8224c2d2609152e9b825cc2b560ad5289b82a643f3a0b1b05b987f6c3b5224913aed910daba6f169d06558346c972d75378b0a85c64a26e0ad51e7a856ac17b209730fc29e55aa26f0b8506228789479be0bd8af1bd1e5c10261f730f2d85a2c1396162b05d58336c10760973065589c143b520d8d12489d76c886e4c37868785854c2d246d3069c510de112667d705a985a4c122a38f3236982b541906090f0bb28340c146a17432a9688782cfaf0c9306a987a5445e674450643828ec3c76097b067d995cafbaf1ff1044985f8c2f46086305f19135c2d260b5306729935c3ee6168b0bc582eac2bb60ad51772828543c2a0d0f372b9d1142e120bd5051d87e2416da28a904bd85c1c188e15fd060a821e419c209490ba885fc2c9af46570b4e5135e2d3a1f5b066d825cc3ee61df30fa585cac2ee6171b38ab9655adeaf0c93060282014121e0d0f0ed48363477022491069d82deccae608fb067d828ec3c76170706439155c1aa60d0312665155e3d2a22f2bcabc32ac3c495957866585c6c4ede3cf6b8abc7e743ed20bd9064c82094715a0860b72bc5a7416a60ce5312b87dcc8caf0ccb045585c6c3f3a1f6927ec8209417b162578ff885a742d1609cb05d58576c15aa2ee50f0a85f141a1e0b390b849d11416da28a9051d857f42e0e1fb904879d50417fa096914e69234a8f2f171b06ad89dbc10256b97a1b990e5a972f1f9d054c82f643f0a1e24a1cbc20041126))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5518988322c1516168b04c5825cc16e61f730b798796c3db60aab0b8d85b6dec827d937320878bbec831fff35c4b5906137e2e7f2066799061802169d0f4e87ffc19b2ec4104df8b24c3c720b196b80b32043dbe63bb06928304cb2e60931061182884705a1f9d0f20832f453a9ec41973f90e2358831767122c880c3188374cf04527d1062fe20bf10ee885f45c8830bb134d66910610121e9d064987ffd27020c8d1c0f8a414143609730fad9f6243c5e43c1265d8568c8b7608313b5d8b164492249190ef7825ec2faa16d505f287794147637b306a985e242bf617c70b7385fb43d669c010b3e97943d7030c3b1c16828ec176215b104bd8f0c42fe193818f4e87ffd3b021e2f0bba82dd459261fb5191467606103a08313b5d89db458b2491906bd9c534f9e60be50ef2878ec10a243c104dd8771c144e17c354c0c584419da3a78c4c0c300410121e9d064982074106276bb13b68b1644922491904bd835ec17ca1de5051d878ec1aa617890afd85f1c3b8e0a270bf6856c472a208910f2087ad525020ced046687a8c15ba0ae30fda858b325031e8d171f78a063ffe09855240a3204af1e1edf0f469daedd903097b18cf82deb99031e8d1b0c632063ffe1ebf0aefb52064eda2c5938a69b14349030a8d044987ffdfa02db01498095e3c3c5e16af0fb28e92460da276d232882ebc3ff21615056a856ac3b56097305b98346c3eb609db237898eec2d26098330f875c063ffe578f0f17877bc2f622c930f1c8e0b4735ddb01c9809cffc3ffe1e2f0ef78e92459262f0313b68e6bb26031fff0f5f89db458b2714d1dc17f4063d3a0c93066cba4042b861dc305e185e4c3d5e0c050fb2825a5c2020bef1a1a825ec147617870be38589cfce9e901b9ff87ffc2d5e64ff060287d9412d2f6017080dc3bd1c02746f0449959d5640276ef0ef682a4c12dae001044e638067246267efb00c7ffc3bde17b134798e8b4705a0bf118b0825ec1af60a3b0f1d823ec2d0e17870ee385a14c19db201840087fc4f8de49973af7be004acea0bd90b8482484ab7d9c01840487c242b620a910b94857ec14761ebb0bdd825ec1b221df10fe885843f0030d8b05c58212c12e60b730b798346c3eb617db0b0d8256c17b64474f000c224c1436161b0f0d825cc16e61f73068d87d6c13b6169331dd8208c8f2d5bffb9ff9affe3b520d8d104f5cffe443a270506c697d2287ff6dff04e787e94165d6dff863282e9419dd75ff8449832a410aa3131064582a2c2d16098b04b982dcc3ee616f30fa587b6c3fb6171b0b6d91bc44ede169329ec82f64aa020983049985c6417c66390a17fc7e742d2630cd04995b3fe3ffe09bf3a7fcf5d4c63554ffb87982afac9ff0c010f4e87ffc12ae0c3f0b9f9afbc125a172d2c4c834b4bbde17f90fca85954180a08050b5782ebc3b521e8d0f6f9e07c3bde5c7f0bf189dbc3fc61ed90aec8346c1636097305b985cac15560b45069285d4412621df104bd835ec2ef60a3b0f1d82cec18760abb0493832ec118e7f2f06ba85ad43d6a0add0f208256484dd5c7fbaf79dcfc2b460be3043185e8cf57e4dbf04e485a5415222b8923df82bb4113a0a1b0b0d825cc16e60d1b0fad8276cc77547bf8b94857ec3bf60bfb051d878ec1a7608bb0b1d8349c104e7f2f0b16536fecb7e1f73345f556fed2ea0c80b2dfc20041012169d0b058332c1156171b0fce87da49fb20b45041285d442fb21df105a0825eccd1216d0bd5fc20041012169d0ad89a2fc3ee6160b0665822ac2e361f9d0fb493f64168a08250bec82d04a07e16d0b45fc7fc4101208930f0d8336c2d26096d044e877b4a07e1708bb9fd00fc12620bb10ad898cfc10466e5f040985b6462a61e5ab19fc7fc42d3a703f29ec85c24b47e0c23349f87dcc2d56171b21b983492d27f0801060085a742c961e1b066d820ec410a7e390f08834443f3a089b0b7982bcca87d5a3f8400830048f2e08130fb98796c2c9609731042879cc3c220d112a1fc320412821e412fa0830ec3fc20a3b31695c0fe1012503f8fc48b1642f11403f840087fc42d3a08930fff9d67cdcbe675f04b98362c3e961fab06b58286c17361e5b04098308c180646df0b849a5d41ada1f35044e85bd42bda0a0d0b0685a4c11b60cdb05b987dcc2d3617730b8d832043f3a0c99043e51b7e100209c90ef682274b83e08fb067d82bec14761e3b069d822ec12f616bb049d82c9c3be27f2f05e887f44be820a21064882e84163217d90bb487e1419021e25313d835cacebf1ff10b4e8224c1a361f5b30f885a4c2bda0a830fce87da418464797040987dcc12b61e1b0aed82dcc113a3aad0f9585c24168a09c90ba89707c5f121df0b72fc20043fe208090b4e8208c12da4797040987dcc3cb60b5b0bc58786c2bb6097306798227459521e7306558346c15360acb0ef687e742e120cbd054c87e24d2ea17d90f12832043cd21785051082ed41292087d06708320cdb3e0a910bc497d0411f61eb50fe89bbbadb3f0d9112319edcaeb3f08010b6c82764cd3e082304b691e5c10261f730f2d8786c12e6089d0f05832ac3bda0d250f10832c2cd3f08010b4e8224cd13e09730f39832ac1a361f5b30f8834942d260a830f1087e7419020c2305a08204ce7120b44b44fc7ffc1ad60a1b05cd8796c10260c23060189db43fe20893040e9f87c2d260c330af6822741ada170904e48afb4b83e08fb067d82bec14761e3b069d822ec12f61fc70f1382c9cfe5e1df10ff6820b4189a0d74bf0fc200411b60cdb05b987dcc12160aab0bb9834943c420c810658835043e8209c90afa8b164b83f08090bc482f443fc217e50ef88f76442f9781f860087a742f62089519868d0d44eda097b06bd828ec3c7623ad065d879642cb20add0f2085ad48e5d6bef8fff87a343dbe53ef977e8e48c4ede4afb0509577be125a5bcf04e2943baebdf0c8b054585a2c1316097305b987dcc2de60a1b0f2d87b6c3fb6171b0b6d911d2dddf0a3b045d83082eddf169d04499553ce9de0973068d87d6c2d26) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd370f478287c133e95e13be47fc475e22bf118b6b87bdc2eee0c0f33e46bc461802169d0f4e8224de6221e35049a879d4118e0b3b0bbd903ecb31a166f0f7798eec1026cb1186118208c85fdf3118600820256a220a410f28825443cee1e810444af4463be2dd1186bd82decd09e1e3b069d826ec10f6492cda88f5b8418021e9d0434831a42cd20981750885c3df38247970ad198eeca8f5c911860087a743ffee2110434831a414d21669060b8775c3d1e0a4f05a78233c1302177779088783c18ca0d8d0442876a4deaeea110b87989dc111e17b1323d8568ced1dea11841891d0481f615e522a07c8463e0a0a396908de4a417a237c8f108c30043d3a1fff4c08878d4126a16970f9b8287c10be095f0f7bbd0463b520d8d0f3a82d1c118e0a3b059d823ec2ef66572dc08d93e47b3a08c2cc08c7ffda0220957043b8327c187eb011eb7087fdba02389e10442a2f843f2e09b70f1fbff868ba61da906c6ae784c3a65f891d2c73f863d3a09390f1c85fa450d9d7e1c3f0830d45e6e34b714668d6a30fc32a351d2c82d1c118e0a3b059d830ec2ef661d2c5f0c30041012fde166f087d8411c21f5706c6a0f86d2660b90fef0c300410121e5104a8879dd73c21df0e6f0c324d6bc20a536b706d7861b1a1da94af0ee784d74a3a5905a3828ec187651d2dcf0c25ec2ef60a3b059d8249c118e6778c4f0c77dcef920be70b6b8303c110a0d8d33e4707862d6a1ea30bf48ca4b7dc30c01049385c9c14761f3b060385cec3c727d53049c75b862ce2cea0cb70c2d554f41e6e18ef982fcc12e61f7306458c4c49d11dae18632b568335c3c3a10b4e7ab87bcc27d936e70834bc2b9e1da90ed68b414686a3a4904bd828ec18760d8d12537738618021e9d0649b958413860bc3052e825741326179305f7823bc3b520d8d1621abd84180e0a070b038781c14761e3b069d82cec187608fb06c385a9c10f6177b365987e4410a217d513a08f1bb5ec37c0113b8824e41876163b05cc827a414761e3b2dc88269c2c860b42ddb0c300410122e4347508bf54180e0a070b03828ec3c760d3b061d823ec2d0e176706c38251cd9323f11041887bc413621db10bc4879043bca0be93fcc7958792c21faf0ed4836345886296110118bcdc5faabe612314725863b5a57e2c4b0cb90d1d422fd506038581c14760d3b047d82e9c7e22be6186c68970bbcc31fff0f5f878bc2ede1def3ec987a743b5a08311d249e4a4d845a6618496834b43ffea6a10f5f834bc17de08ef183687c144eda36c8f930c284cc2b21612e930c2a35b342d5a13ec9a9e845dfa392327448c00c3ee6161b04f582fac1b360b7305c682dac13b6fda10b4e8224c3ffe0ba30fd1985642d261f9d0b09825b4ea82ada10f6e857744b3a17650afa833853f421e2f0b6783634b5759fa18fffbde842d5e176f0ed6ac683ef430d8d0ed48d3fcb1127e092e8469e862d3a1e5518988322c1516168b04b982dcc3ee61e9b0f2d87b6c3bd609eb0b8d82e35fb42c3a18fd1ab6843f39fda18fff8284ddb423143067e7b686afb2169cd6d0c224c174661590b49877f46cb9d5a1e0d08c4c5c341e5a18ed68b414749224a730148bcdb734337890603766863eb616db04b985bcc1436098b18988c00b634309e904189e4a41271e1a19b8f89dbcd575c1a18b458262c3ee616f30b8d9af04a90e16db30ac73a86199aeaa0c750c7a744ee27423049c75a86155aa6a0cb50c5a2c48fe6b88d350cc1b4745a72d10ed4926b5d682ac416a507aa86155acaa0d550c24b59543306d1d16a4a83e543201d2bb487f44f15192a18ed4926b5d68268f35620b7284cd5a9300ee50c7ffda942173f3756a328399430d8d1b5f632861b1a6f8efa50c30043b821e18ea50c7ffd4942f0a1044f692863ffef8a1785085afbf1431fff7450bc284107d98a18b10962cbd1431fff4450bc284167d88a1c850bc286110a578ed850c2f942d460cc4c850c7ffc3cae1fb706a78797d2c4217f9041a87b543baa7d930b82858141a0a0baf0b57a9c84819a09bed390c7ffc2bc60bb30632be484130a09693b5d89db458b2097b06bd828ec3c7616870bc3832ec3ff61dc70b42941bd0a423131064585a2c12e61f730fa585c6c4ede0bd9058c85c642e4a1deec290e8d044631f9218fff85dbde882eb8104bd835ec14761e3b055d85a1c3ff6083122f48c2a413220d75060087ad4dda60c010f4e87ad42d6a1e41056e8786470320ba0cb10c7ffd30420cd97620826fc1766cc816b80a75043dbe1da50b57b48842edeeb813ec47488611261fff61a087d9410aa3131064582a2c2d16098b04b982dcc3ee616f30f6d87f6c2e3616db13b691bc4c776451b0b4982ebc130638f2cc10c7ffc3c5ed6410fff8578c17660c657b609daec4eda2c5904bd835ecf9e60a3b0f1d85a1c2f0e09fb44c085dbd2e821685042a879543eaa3131068e8787419160a8b0b458262c12e60b730fb985bcc3e961dcb0fd5835ac3db60a2b0b3582bac3fb617730b8d85b6c4ede81c10f4687b7de38216af7ce091e5c2b4663bb0ef785ec51881f9c18b4e8224c17c60c23041187e742d260a831c797c7061002638104b482f64ebfe092134598c4b303831fff0428bb204d02a0ce10f6f85abc12d22d9918967db063ffe081d68608c4c5b282168b04c585dbc3ee616f37a20bae042e366bc12a4385b6c12f60d7b0be18568c8b760a3b0f1d877bc11f617c704dd8771c144e17b1626082145d902681504189246417ca1de554c0713063d1a08090649820741062491905f2877941aa61789067685fb47b51d0c18fffa5d05e882eb8104bd828ec11f68f410f4687b7d488215e50418924631e831fff76409a05548821edecba0c7ffc2edee28151a0b2d0410a2744f0ff082f85c881eb418bdd8de24e299cb41861d8e0b414760bb10ad885eec12f6718ed1a0c3234c9fdc3418fff85c15d88209bf7140a75065926651b10f6857a41876163b1c16828ec3c760bb10ad885eec3b765f410ff09ed43b2831fff04548335410aa) (ReplayFast.packedGroup 6 0xd4b05e587cac10d60b6b042d8276c2f560c010f4e87ffc115ad5710f17ac4c42ededaf17cf887ed410eaf1f1056e85fa583c209390afe8301c14760c3b0f2082504cae22edd0b787e7c61aea16b50f5abc7c523e2b2f167b8ae68457c5f1f18fff8d24d7dc2f6f0c8f8c5a743d3a1fff056e832f43f3aeda10ad1a9bc414760c07049cb3f85ede309e905d785abc3ff270f1340469bc618020c3b06538790414b20b7ced78c2d1c198e0a3b0f9d830ec124e09073ec46cbc610020c010f4e87ffc2d6a1eb567b88301c140e1607051d878ec1a760c3b055d823ec1a0e09270f83821ec3c820add0510832f42cfa0c81607885abc2bca09e9687883244910a3392e878c20241b220ba10ff09486b81e3680934b89da042dc27af10b2a87fe4167209b8e7b8c7a743ffe09390f1c827a42cfa16af056e9a0257dc26a993d786edc7adc24998edb8c7ffd56e20aa958086adc63ffe93710f1787ffdadc2cb510ffb64dc6115a68c128e4b0dc618020b470fa38331c14760d3b0f9d830ec11f6087b04838af8c4785d5718fff94fbcf576eaa10ffb715c63d3a08854b3882d742eba17b706c6822b5fce2087506008a90c2b4e0ba7051d834ec18761f471da87f9c6115a2a431b8682dd33ce30a654ec87b9c62b4e1fa7051d87cec187608fb053d97ecb2ce30c010f4eaf1c43c6a0935059a8287c10be175f06c6aa9c612ea08ad05a385d1c3e8e0a3b0f1d834ec2ece1dc705d38b8057021bc71860087a741b1ac9515ba8aeec410d20c690eeb87a3c149e08cf0f0785ddc1552163906038581c120e0a3b069d87cec11f61767043d82e9c198e2be3170087e443e861e110641822b42eea0b750b9a856d4151a2905050d8586c12e60b73067582dac3e1a2d033d696eec7c2620c01040487a741926d6b104e182f0c3cee09930607834bc10ea0aa9053282a34520a513b242c8bbf472460a1b0b0d825cc16e60c8b049587d6c2fb60b8b0f958276d626208ef6f588790418760a3b0f5d85eec180e09875758824e42faa0c3504f48d34c58720850ef58c2fa42c62289305626bac6180e15a7049c8230c13d25b90eb58e52c4136e1df7051787ed4115a0aa9053282a34520a513b242c8bbf472460a1b0b0d825cc16e60c8b049587d6c2fb60b8b0f958276d62620d6f1aa18249c2e4e0a3b0f9d85cec696d94b18600820241926d13171988794412a20d5105a887a242dae0aa9053287ed4115a0a8d1482944ec90b22efd1c918286c2c36097305b98322c12561f5b0bed82e2c3e5609db5898830dc6a860927069382c9c14761e3b069d8261c2b4e1fc70473ac2841aa62e011d1887d0bc663cd3106008249c2e4e0a3b0f9d82d1c2e76087504568ed439a630c010404aad441912087504568e96473ce0b470ba38331c14761e3b0f9d830ec137609070f20bf7445a11b131c82898c2ba2630bcf0bebaad43c2630c010404bf3455862095105a882a242dae0aa9053282a34520a513b242c8bbf472464171050d8586c12e60b730645824ac3eb617db050582e2c3e56086b05b58216c13b60c93040e822b541a20b7505a3828ec2f8e16271b746b0c610121e9d0649820750fa215c30ee185e4c181e08ad055482994151a2905289d82dd490b22efd1c91905c41436161b05a3825cc16e60a3b0645824ac3eb617db050582e2c3e56086b05b58216c13b617c70b13a8344145a1e290ff661f461012e5d176e883224115a0b7505a385d1c198e0a3b0f1d87cec1876092704dd8241c6b52fdd18600830d47d52f751049c7b74640eeb5d1051d82d1c115a0b74dae8c30ec2ece2e011ad4797463eee3ad305e782aa4115a0a8d148282dd4fb4a39e734609216472464171050d8586c12360b47170087d0c118661c904b982dcc2de60a3b152e85b3c19160c4b0ba585b2c1856092b0fad8282c17961f2b043582dac10b609db0bd587b3cd0121ff93d7874b463e8e0cc7069d87cec174e090716847f34610120c930636829b43bee0aa9053282a34520a513b242c8bbf472464171050d8586c12e60b730645824ac3eb617db050582e2c3e56086b05b58216c13b6a0d1845682dd4168e0a3b0be3820b43f9a09310ad182bc520a27ed8fba8df424c781b7518632b55454ea2bb510b6b69d470ea2bb51060761d47b6a21df75da8c2aa596a1db51f6a8b2d4415eeab51845690f2396a39d5145a8d01647e0a1e730bb982bcc12e61f730b798796c19b6089b13b7ade433aa30a8d2fcc7b5463e520aa9057b822b4a1767da517007554618021e9d0434831a414d216690eeb87a3c149e08cf0bbb82aa4e92dc9518ed4af94312a30c0104048794412a21e8904c4879dc3d0208890f56af4437ca30c010404a994414821e5104a887a2413121e770f4082225ba221ef0d328ec944149e1e3f7d28c7ab573c261d3061d85cec14761f3b05a385c9c74b1b251d128b5b84133e1ead4af06894618021e9d0434831a414d216690f478233c3d5aa8510f0783194e92e31310b458262c3ee616f30b8d9521cd78216db0ad1916eca8f5a851866c928eb90a30a3b059d823ec2ef60aad32b9641463fe2169d0449965642e127dd905098304ddb4208230fce85a4c157a17151c796de46142650590b0965e46180208090fff8210418821f6104708595c12ae1f573b5683634115a83e0f9c8c24b42e5a1e9d0649bb64416ba175d0b298794c2cae17b74ec8f5b842feded91e48887ca410aa0b550faa8c4c43c3a0c8b054585a2c1316097305b987dcc2de61f4b0f2d87b6c15561fdb0b8d85b6d3d221fff04ab821dc169e0c9f04af830fd55421ff6cf48c22141b1a8a915148826dc149e085f0f1f9172573c240fb2cc6835bc13de63bb7548b5f84145dea918b4e8224d96224796c548c300410820c410fab82f9cd266596cd148ec245f92277c95f887f247d122cc91764887cdc5dd9ec91f248879dd2601cc91860087a7410d20c690eebbc8443c1de4918600820259d421e5104a8877c412f630170bbd7a2461a6e1e8f050f8267d0fc20bced848c9dbdfe22)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa656b647b5a62eee0a390ed68301c147608fb1f88836349475e5698fffaf9a43cae09570fdb821dc193e095f061fbe72472462efd20b892165441230035db88286dadc209735b6487fdb7cd30c010404b3ea418821e610fb0823841b120b890af38595c3eae16817ce48e48c5dfa4171242ca8824600676d30b0b8286c3ee61f0504b9827ac17d60c8b6a34829943f4a1da505f382c5c1b1a1da92d488c48c10f60c5917ff751a62d3a0b8d6b6482f9c3b5a2bd906c6876a4708631430bdd87eec10f60a7b1c3f826143f3a0a3b0f1d834ec3e7616dd049385d9c3ff616070fd38e6047719cfa98f4e8324dfb920cd90f82b5f2527521f5d06298294c16ae1e771c918bbf482e2485951048c00dadc20a1b5be48303b27530c010404a5aa42c821e5104a88262413ce17b705c082a2472462efd20b89216544123003050d825cc1916a1a9053287e943b4a16d7061b828dc8c02097b0bbd828ec167609270f03a3a834353d6c90b6b876b43be22d6d06c6876a412f60b7b053c828ec1a7615bb043d8f0e32d531e9d0649b8aa416ba16530f298315dadc29e711c918bbf482e2485951048c00c2feef6c9050d78aa618021e9d5594878d4126a0c97050f8217c1b02165d1c918bbf482e2485951048c00c143609730645bdca5ad921ef70ed6835d41b1a1da905a385d1c3e8e08c70663828ec3c760d3b059d87cec2ece1ffb0bbd8241c5c0240fb049c8ea041a31f729853287e943dee166f0ed6835d4168e08c7051d82cec11f6177b1f88903eb565308090649a68a410da0c6d053682e5c72462efd20b892165441230036cd0b9b84eda60a1b0fb9825cc13d60beb0645a14a414ca1fa50ed28b60b0a530b8d0fdfb5b243bee74b30ed683634177e087f0bdf859fc3cfe097f06bf82dfc2efe1f7f047f833fc15fe16ff0f7f827fc2bfe1dff0b4e8224c2dda3143053f87e742ffeeda105ff82e8c53120c7ecd14ead242e2e3923177e905c490b2a2091801b6684eda60a1b0b0d87dcc12e60b7304f582fac19160b6b04ed82e35a052d6c90b4e8224c15ee0d8d39e08338462861f9d76d082e8cc2b216930b09825b43bfa15dd0afa740a614aa0a650fd28769535c20af7063785bbc3b5a083117218bf543be216ed049896f636f930a657b6475f2610021ff10628829442ca21e37059b85adc3b6e0a7759e4829943f4a0ad764b0820db67934271067882b5c3d5a72d11d168c1b5d111fdc9dce4b17256b92f9c90628878dc166e16b70edba27236b9309e70b8b8325c172e0c5759647172616ae0a777ce4f6b854411b9c98beb858bc145e0d2f05e787f3d1393b2c95364926ec7c06fec9063287e943b4aeae11ad17fb272d92e6c920b8921646006dae1050d87ddded9309735b64c322dad935ad9393465b27a4c2e6c9ae9d82f5b4d9308010ff8ab52414a2165105eb83194115a08852138833c4e7fe0ad6d964c20043fe2090106b082d842ec216010f00828242c120a17063282214ba7608ad30dd909c4e7fe1de778648286c3c364cbb6ba4825cc3ee60cf10f0587d6cd78245bb0b587c3262d3a0c9d3a28857b411b6648705b9828ac2cd60aeb0bcd8596d6e920b0d0ade8258c4b0277d8dba4dcf642d39d749850d8586c3c364cbb04b982dcc3ee61f5b05059af04a0b209d0d5a4c7c1596930d8d55a862d262d1e089f38798567ba6930c010fff82104971e0956e1a4dc3cc11bd834985d69b3fbfa9370f3049f6f526e1e615beeea4dc3cc197d9d4984df826b4e9fdad4985d9a88239a93d949050782aa4115a088506c6a1524d8e658c904d7615267e0a69993c42905c3b29316716b50665263ffe1ebf04ab8257d291216710554821942d5a631b0aea85f54106a0c35173f821cc2ece1f6704738339c14761e3b069d87cec2f761efb05a38599c3bf6093b059385becf9e61fff28e4a49242ede6c6b6e249c05c3bdd924986009c26419461631058987904c1064632ee24c7fc410121fff04c29b1ac3bde491b0b57b2e247e0a17a10fd0825c41ae21e7306b985dcc12e60b730fb98362c14360a4b051585a2c13960cdb069ca5e24113a1ded0b8487e2411ca09490bc4833841b221e11054889604175d9789840487ffc3cda0d6d3f198dc04879609c9040285e2553120baee5c4c30043fe208090fff936d43f2a080525199ff4c175eb1890f36835b55312178904e482a442e120d91064585a2c19c20be104b987dcc3c821ef30bb985c6c10ea7ec906ba6a62618021fe10f64958cc1b21b189860087fc41012089d0576877b491669e890b8487e2484659e898400830042d3a1e9d064585a2c12e61f73068587b6c2ee6171b0fb89c0e43e621f9d0640832f412827082e544c7ffd9112dc890f478293d2513094f05a7a8a26119e0acf22d68783c3e0a413aee44c7ffd49121ebf04ab8327c12be0c3f0b9f826fd29131ff704d6a9a8349139089387993a3c971e0abf046f8767d5111e8898ed4bca835113d6a10507722263ffe0aa97044ac226149e0c3f4844dc3cc1a7de089bec9a0223411370f30f8282cbb01131fff7904a18243d7e0957064f8257c2e7e09bf0f17b6424151a41710b56a9c263ffea309173f85d9c11ce2193051d834ec180e093b0593878e4fb1239af0bb7912258611a309a6859512b86131fff0bb38239c43260a3b069d879a4180e093b0593878e48ca2651b1cd782ebc2d5e1def0ffc87d942c2a5e12ec84c7ffc125a631b173f85d9c11ce0a3b069d8301c12760b271a5b9194412721e39328d9f624191a0baf0f348e6bc2d5e176f0ffc877bc89121f650b0a8d234bc258609a7479c3cc971e0abf046f8767c165e0d8d49b862826115a3a58f904c7ffc3d1e094f05a78233cd92da2098af1bce4504131fff4bc8b15c43d7e087705a78327c12be0c3f0b9faedc5f0127d936b70aed443fedc4098bb990bccc701f809edb8832343ffed6e10ffb82aa490b22efd26048e48c82e22905289d8286c2c361e1b048d825cc16e61f730b798322c1896174b0b65830ac12561f5b0bed8282c1716) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaad6908830e39973387f3e69632e6186a51691f886d2e618021e9d58ecbb4e4175208690634829a42cd20c1704eb8775c3d1e0d8f06278293c2f029d39505c826358171a0b9ba4b8783b81730c930b1c8301c2c0e0a3b069d856ec11f617870bb3821ec174e2e01046187d0ccc760b0304818243c1aa60c330fc182acc1a1e1ff915f187e44754216910b5282724111e30990b0a82b5476e679890ad5674e76ed2178ef69cc30043d3ab6390b1a878d4126a0b350b4b87cdc131e0a1f0fcf8217c3f02e9395bb482e7bd2730c9304c6825d4168e1f47051d834ec11f617c70bb382e9c5c0208c30fa1998ec12060d530fc1832cc57c63aa10f166d8e618020809551c87d8411c20d8905c48579d65b2098d2d488e1fc6addaa398404bf0e43d1209890aeb85cdc3d6ec2395bb4832db8473098d411ccf0746851fc3984048324d8fb21e6505b2878dc151e0c1f048fb3b6419ea098d621cbf364179dc439eeecbff6415eeb8398ed483004df121dad39e082d1c118e68c10bf0828ec16761f91061d85dececea1e40ffeccfc1478a6276f1a1485d1c3c761f0744ac822bc180a3d3f2ac0825cc5ee65988e3ecc20241926d9990fd6821b414da166d0b5b8213c2f3e0d937d2c828bc1b1ad5995acc877dc116ad5d91f82b77663ce617730579825cc3ee616f3050d8796d93b1d5d99e2989dbc685208ad0ba3878ec3b8e218d0be1aa6642c25e9d98b468f074df11c9d9866d8226c4edee998d8ecc200416021e6104f387f9c2e2e0c9705cbbc665bdb308010ff8834041a12bad8e76cc59942e2e0a8f060f8247c2e3e84d8f36cc5cb41a5a232d1bae82fddec31bad9dbb487a5bb5b31fff06a7820fc167ee5690f6f62b663ffe0c3f6b706cb663cc208170f8b82a5c2f2e0a577c6c8265bf9b308090649be9643cca096505b282a3c183e171f0f4f87e4d0e3215e305d9ae36509b3161f7c6cf4c656ed1b8d984c6ac3641876173b051d87cec168e172745046c367aeb2c0d90493828ec168e3428e06cc300468521f470663b4b441a761f3b061a821ec120e09390ee082143aeb30c010f20bc5653ab20c070b038241c14760d3b0f9d8221c124e1ea705d38331d2732d359860087a743d421da1063a827e415ba16430b0182d0b3ab31e9d049c878e4ac52d959051d8249c15ba16031ed787d1c1a760ba70461830d51cb1d9598bfd85c1c168e3daf068ca256616062992f8acf6bc522b2202f49cc645663d3a0c070503828ec3c7609270453822d412ea0c75056e8580c87518e59860087a7412721e392b1485a8415ba1f9120608f6bbf4b308090649b666410da0a6d0b368213c2f3e17df0b1f8364d211215e305d9b1665ab32168d53ccaa164180e0a070483828ec3c761f3b049387b1c198e08b5060087a743bea09750b0182b7418ea56d30f206a166180209390f1c822d55f321e410ff4877042f820be905fa8271c1a760bc706338268c3e99af99860082a043b4209750ba3a0e643c761ec771cc69e663d3a0c3b0b9d828ec3e760c0705a385b1c2e4e09390f1cb8e6415ba0d7d49ccc22d412e9e3998f4e8580c3e7a1df4c1ccc30043d3a0b470663828ec3e760c3b04938241c85a61e40daccc76b52b31d599df348337b2b33168d1d74822d4b091c59984968578dffc245c8dcccc3555c331d999f8ccb2d23333398a104007a666e1761612d4ccc796c473e0d5ac4ccc7c15e3336a293e286c6662d1a6628e8ccc33d4110acb48f0ccc7ffd71320a650ad285e9410caaf695f74a3a64189efd49041f63a678d3209770adf8235c3ebe0d77069fb82238d331fff654c85afc3cae1fb7043b8797c187ee088e54cc30043d3a0c933879821a418d216690f478293c129e08cf044785c3c3c1e1f05051c8301c140e0a3b0f1d85e1c2ece0d877c4c8354c152a6dd0fc4cc2f944f7db8998fffaa864125a9f1905d487f9c13ae168f0f478363c189e0a4f04a782d3c3e9e08cf698cb7c66110a6c96cf8cc7ffdf632e3190b3285c5c3c6e0a8f060f8247c193e1e9f698ca1c66e1e61d9efd8cc7ffc3cc215e7040b87c5c152e179704ab85d5c971ed3198af1834b5e721e3198fffad4642d7e1ebf043b8227c12be083f061f85cfc3fee9d490af1b20636a33c6190af1831943f4a1da50696a33a5ec32be19548c87eb43f3e8e18d48cf84651c320b970b5b8213c3c3e163f56a478466192e0b3704c78207c16bead48df0cc314413ce15d7049b87adc2ceead48c70ce79c54cc1f619959689cb44eba7b19067b8203d5a91c619a747953fce1e60a0f046f835dc1a7ef0a0d50cc20043fe21fff760c85c043e021e0904848275c3f6e0c776e0caf066e1e60976ee0cc578d38330a8d5bb47b0663ffea8190fd685e5c3d6e0c4f048f87e7c17be083f051fbf5242bee0c650fd2830bdd1d2096ed40cc2a354031c8198fff8255c10ee0b4f064f8257c187ebb70d00cc30043d3aaee969a4abda57dd28de905d2826959bd2cbe90434831a42cd21dd70f478293c129e08cf056785ddc8b5a170f044785eb4c6d9cbe9acdd93a3ca9febd4938798283c3ebe08df06bb834fc3b3e6dff0bf782214d71e766d04d7737a63ffeb5e8c6f4c7ffd0bd2b5e9843b82d3c12be0c3f04df96d343fed85e9ef74966ec9d1e54ff5ea49c3cd41120a0f0faf8237c1aee0d3f0ecfb2a25cdc274b335c795d4c135dbee98fffa2d23bdd31e8f05278253d4511aee98fff8578c18ca1fa50ed2a2ba4175208170aeb82a3c131e084f0b278353c2e9e0b770b07ba3a4161d8ae98fffaa3a519d2b769066185d5c2cee1f4f0f4f82d7c2c7e08bf0b5f824bc101ee8e90fb7633a63ffe1635054b85cdc1b1e0c1f0bcf8317c3cbe0d5f0b7b85f3c14dee8e98f82b258351d31fff0b3287c5c126e168f040f8787c163e089f0b4f8773c10de0aef067b87c1512c1ef69b87987d7b5ed31fff05d48353ce1e60ccedbb4c30043d3a1fff72b4821a418d21fe7060b8275c3bae1e8f052782d3df3923923177e905c490b2a20918018783c14361f0504b98322ddad2) (ReplayFast.packedGroup 6 0x8ac5056185b0c3d861e9f0ace87675633209df50e287ca419520aa90f2a82d546262080f0645876b41b1a09734edc8302c2e562cad0fb7825143c8a17690b6868717710a0bb34ffc82a35f4b2092f67628203c3b5a5bfee762ee2141766172d14898796c1ab6175b04b987dcc2de61e7306458786c11163f055562ee21417663be2c562ec114116a168d51a2822b5058a66296bf082f3b058b08090649ae2142bc6442933148799416ca0bcf057b82aa414ca08935c4282ecc2eea0b470ba38331c14761e3b0f9d830ec158e09270f8387b1c120e7d890637a2564115e1f65228d89dc4127215af058c879a4735e1ff9366985bbc2c2a7601056a9d0042b561dab0bd5825cc16e616f306558346c3eb609db048d823d5bbf21e6d2dd88cb4b468b08090649ae2142bc60bb3066c83195508a66290f32825941aca0b650b4487e4d70720af73be4a2d4418de08ad1329820742eea68c105a385d1c14761e3b061d879ec110e17870be38589c124e1ea7053387fec3e0e0d8744ac87fb418021e9d5c428578d448a0c3531e087e442fc21e4169ac82a842d42162d041685c9413c6085d7a5087d14149a08c4d122c30043d3a1f4304618580c15ba0c7d0bc1859f43f6a1f250ad7858b42dde17190b0a824c414e266cd0540825cc3c320d0b51dc87d13508b1f290554998a5f4a20af6d822c36359f0a9f855c428578c17669c195c4282ecc2c3ef8f8cfc2ee2142bc60bb35dc273e17710a15e305d987ca415520b5518988262c2de616db55c2aee16125ad319736c8587caf1dab85dc4282ecd870ac1a14b50a882413ee161f523c879bb870bb8850af182ecd3b0abbb104fb676163b5ab88505d9ad614105e96e151046d617d122e5a0eac2c20241926b88505d987eb410da0a6d0b368254c172e16b704278293c3c3e179f042f85f7c3fbe163f0f1f8364d250a0aa90f2a82d5462621df7064582a2c2d16098b04b982dcc3ee616f30f4d8796c3db61deb04f585c6c2db60b8d51428337d4412d3194d70b0685fb419285fa42a0a143beda285dc428578d6b3182858ed6ae2142bc695995c428578c17660cdf4642f4c653831f485dc4285cb4110ab8850af182ecdf10a9c19066f7e2162d1af5f8dc42c7ffd640a16710554afba5a692af697bfcac2243ffeb905066c82195060a16bf0f5f87edc10ee0b4f064f8797c12be083f059f85cfc137ea3050ad698c6c13662e7f0bb38239c14760d3b05a3824ec164e1fff7c7c8929c165a1e8d4ca487b7b460b08350ad698c6b060bf2794e8287a3c129edf18ce82e00157832fd4943bcaf5250e32ef696ea49c3cc11be0d8d33148777cf10aec78dc82c7ffd520a890543bc821db520b1fff0f47a4a23120b1fff4002a68142d7e1ebf0fdb8327c3cbe095f041f82cfc137e1e2f3ec987ffc2b5a631b04d98b9fd4af217670473b642414760d3b0f6f82d1c164ecc80cd02dc3cde4f2fd49438ca822411be8ff8d902c7ffd6bd20c937802b301412a6085f0fef878fc3bee0d3f0ed6829cc9ef1cc05fc02876fc157e1d9f046f835dc19ae0a0f0ed683634666df8058539b3285c00a1e9d600287d743cee35ef06077c0163d1e0a4f04a78233dbe31e005850f8267d5ff1c0058442904eb000b1fff2a7f85cfb7ff3099704c6adfe33ff30cf55ccc7bfe7c332178ed7fcc767c14e66442c7fcf11e4165df7f98ff3966eb6ff30c0106208595debf20996d3fce2664142dc7f9b3149a2eb0ff30a1f05cf82635b7f38bf90b1a82a5c2e6e179f331462fe7ebf21697042fbd3e3a7f31e7513a9b8fe610121e750fa38231c1a760b3b69dc777e618021e9d0efa82fd42c0617e16cfc7d7e610120c93411c821b418da0a6d0b3687e5c136e08b564fc767e63c820add063aa0e6412e9c9f986008d0a4115a0b470ba38babcd1820a3b0f1d830ec2f8e09270f638771cada6094d0f20821d47f32082d1e9782a84186a1f90d37cc7fc42d3a0c052ac098e04fa32401717b98da2c3ee616f1057887e742dca168b05d5824c44ce60ad5182697da415961dc9067985c2416b60a4914457d3e63ffef8f9049b85a3c103e0b1f044f85a7db331f8f98f4e87ffd3ef20b5d0bae85edc2c9e173f2a7f8578d81f20c8d04c6adda42dbdc0f9efbc85b7d6ed2ee71152177de651fe2a42cfbcc30043ffefb790520859042bae08770f3b836350ef282396e0c832db0ef370f306bb7ede610021fff41bc834043fce0c970f2b82d5cb37615e351bc83234131aded8d1bcd98a538321e96c1bcc7ffdb4f21ebf06a782d3c12bea5790af1a55e4e7e61fff4e0c87b7b2af30c8d0f46b6b634af31fff04dfa0d243feefe790f17b45e42b5a664b61b8881dc5cfe59b11253745e63ffe0c8d0ad687a34cd32a7090f6f7f9e619b208650fff856b4cc966cff061a8b9fc3fee17670473828ec1a76093b17b387a343dbe7e3b4ca4769e63d3af87957b4bc9e5a4f20cdd61a47c9e63d3a08dd2747749e798f26c973879b11e4165e0d8d33148777d58f20a0f763cdf8ed9a91ac798ed68ccdb98f36c973879b11e475a643ff0ed48363548f31dad4edc711e7f4b2f19934cc7e1e62bc6dfb905d48263c2e9ec0790532831943f4a1da505bb8583c161ebb610f87701e61b1a662905c782a356971dfb9860087a741b1a9bb90434831a4119ecdb96ddcad2e42c720a8d048385e3c3e760cc71a1476ee614caf2b8cddcc30043d3ae3b90f1a824d4166a175f553874ee610f6177b263978ee78772fdb8d1dcc5d4419e1c3b9aa11822b475d1fdb9ce0c8577db331ddb98ed69cffb3b7340fb35a68b414b581cdb9860087a7410d20c690534859a4119ea0b8d2dcf06859372276f068d8226c12e616f3068582bccac75c9b9cf5c8fc14ecb1f1b98ed6879d42e8e1f470463878ec1a760b3b04dd821ec2ef6703acf5cc79cc2ee60af304b987dcc2de61e5b066d8226de4c1e6b98600820243ffe0841062087d8411c20d8905c48595c12ae1f57665c7cae618021e9d0fff821a418d20a690b348253c169e08cf505c85dddd973))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8854fca85cb590aaa6650bfbb015390ab1fff6ac2830fbe0ab1fff5c42a7e542e5a08777a3285b5b80abb8854fca85cb57ccac2a4efcac7ffd5f299f958fffb1e555f2b0ba9040b8575c191e0a8f04278593c1a9e174f715271e563ffeb395054b85cdc1b1e1fef060f85e7c18be1e5f06afb8a93672b1fff4eca859943e2e09370b478787dfb2b0b1f044f85a7d18c99d958fffa16542d7e0957043b82d3c193e083f059fa8a543feeb8a5456c61657ab0a89950b7e8295c176e1e4f0b8f87cfdc5498995e0ca8330c2eae16770fa787a7c117ee2a4e0caeba542f2e1eb706278247c17be0a3f71526ba57452ab295734a82bdc181e16d70bfbb0a93cd2baa950b8b878dc1a6e1e8f0f8f8267c110ab8a579e26aa57f92a0b57053ba11957cc9b2958404836243eaefc9505f368a57710a0aa90532a3453f92b0c015c4282ecd212a0d5505aa831953ff2e49504208585c3e0abff8f24aee295112ad89504f38315d4ff21e96ec4aee2957cca0c510edbaef1417ad8895dc4282ecc3bae966577fc642571a2a08a90654b7c543fce0c1704eba1193be2bcf154e8a8314413ce8464e78ac7fc5714a1e610af38595ced5a170904c585bcc2db6c315698a82634b2da17bb043d828ec1a7609270fa3a2823a62bb8850af182ecd04120996e18aee2141766c1a106c6a5b85cd719d15e68aa119418aee2a4e68ac76ddc5498d158fffae214176694256c8a8798413ce171705cb8315de2ca1e56ec8ac7ffd8acad115060b87a3c149e0b4f5f32a1053a22b1fff6b0a8255c10ee0c9f061f85cfd1c2af6150b38876b5714a0ccd53506385619b2e414fb0ac7ffd702a1ff6eb0ac324dab0a86150f298595dd2498615d10a83365942abd655f32ae0542daec2a4e50ac2025714a0d896ab2ae2142bc60bb3620a688561012b8850af182ecd714ab4150f82b30541b12a414e60aee295b24a0d3745626d057714a161705e7ac053c82b7d936c9269057f10ac415ce0c8265b082b1fff060ba5593702b1fff5c52b40543c5e0a2f0b0b82f3c2c5eb0158beba2493a02b1fff5c4282ecd16a2a5b963b28255c10ee0c9f061f85cfc2ede08ad4bb287b7c116a1ff1040485a7411260c930fffae2142bc60bb35c52a55e56cca17f90fea820d43daa1dd50682858142d5e0baf620487dcc2d160bab0f3585bac18361e1b066d87dd5a5ca42f30bd0879cc1ae60af304b982dcc2de6c0e5068587d2c3f361e5b04858226c4ede584105098584c12461f9d043187d4c16a616e5065e822643bde1f1d056a82f6415da1ded2a14879a42e120cf10fc485d447066745904c38354c147608fb0afd85f1cbca21788e972ee21417667d19057885bc5558a09310ba8b03942eea08930649ae2141766b8a505a385d1c14761e3b061d85f1c124e17670b738361c3b8e78e92074858b41aa60aed0619a9be43e3a16932bf39291b81cb0c930fffae214176615a339c382d4c2dca2ee50ef785b8c1aa637511a1465d97710a15e305d9a6d938ecbb8850af182ecdab0aeb654db2c33d50411eb65dc428578c1766b8a556b2836357aca088561b285edd81f1c365dc4282ecdb7f2b164deb2ee2941a6e1f1f0442b8f135acb08095c52836242cae09976ab2ddab5f10995658f478293d22ca0b4ee2b2c324c3ffeb88505d98214c18a60a530fab879dc3d7ef1658442bede362cbb8a5065ba749322cbb8850bbb85cb4110ab88505d9be3e37ccbb88505d9a99943bae96650bc7b4c64110af8f8db32ee2141766fb78cb32c76a5564a6f88d332fd19564caaa65067a99ab43b5ab8a50ed4a320354cbb8850af182ecd190a15ded932c7a741926b8850af182ecd18ca1efd04fe9bab5d8ca8c850b6f7b1963b5a168d465ca8a9318cbb8a54e927d1962f6e1e770442876a5714a0d8d74eca254308cb0c010404ae2943e5208a90554821543caa0b550faa8c4c419160a8b0b4587a2c1316097305b987dcc19e616f30fa58772c3cb61edb040582aac15d61fdb0bb985c6c12d616db4ad2829043ca209510bdb879dc3d0208890b6b822141b1a1dad0ef8825ec1af60b7b3427828ec3c760d3b049385d9c1376087b05d38b8047452492ccad2c7a75734a175d0bfb9bab5714a6bfedcd2c7a75934a08dd0607ae2959d41c9a5860087a75710a0bb37e52b0a95c54a08690534822143b5a0d8d5128ae2142bc60bb3058e87875ad4a9e910bc775a961002b885067a822d4e8821f7569fc8243c2b6a63810686a6664121a1f110640825e41ad20d41065c78a97714a8924d152ee295a901c2a5dc5285ddd1c49fca5dc428578c1766b8a53ec9b52942eeef19904fbb9b652ce1d4a5860087a75f14a08690634bb2e43c1df8a5f5e2ae29618021e9d0fff858d43c6a0935066e85a5c166e1f3704c78207c143e1f9f042f8297c2cbe095f05af85d7c1b029725055487bdc110a1dad459265c96110ab8850af182ecdd64a1ef70b96a1fe419ea9c18f592c76b5e821ab2585a3b2144118d8b258f94836343cea0b470fa3828ec1a7608fb0bb38b8047502e3f978dc674963fe289250584858dc3fde0d1f054fa94941552b425067b69497710ae925049685cb5a84a0cf6ec92ee2141766f4f8f492ee214176608857a7c624962d3ab425609282e7410ae15b70442baf13824bde2506cb82adc3f1ea224ef12c5a751c4a179d06ab831dd44498e258400ae215844afa25511287c0415ae0aa90532a5093f44b08015c428578c16021de713ae82aa5710a15e305d983634cc52c7f96f6c68896110af3c4e112c2005710a15e305d9822042fce1ed705bb89cb4155208857c3c6d0963b5ad42584429cffb284b08010ff887ffc18a20a510b288579c13ae1e37059b85adc3b6e1fb7053baef1417ae08857de2ae21417669bc506788342c2e16088b04b987dcc2de60d1b0fad8786c2eb6276f74cc83234151a6629045b7ef17b78ab884dde2c7c15b331dbc58b96a6f17bb720ad6f5e2fcf142e3ed19958cc82b7be78bd3c5060fb6663a78be3c5048fb6663c78b169d0449ae2141766) (ReplayFast.packedGroup 3 0xae54f5aaf0d55e6a9ab558f1b8307c3d3eae54f9aaef5555aaa1fe704eb8363c3e9eb254e1aac330c14ee0d5f732a6f55618ae1db7062f822fd64a9ad55dc428578d714a9f95642ab25550aaae6550b9bad09446598555dc42ae2953f2a172d642a859dd684a080ee4aaee2142bc6b8a54fcab215418a2b4253d8c68557714ac8550b7e8295c176e1e4f0b8f87cfd3a49ae55f32a8595d710a9f95049685cb41b1a8a90f32af2155b4aa17170f478247c133ebd64ed2aee29590aab25504f387f9c18ae0b574e926c95790aafc550eeb8313c129e08cf4232b0153f8abb8854fca85cb590aab4556a2a828fc181e846553326d15790aaf054ea2af215548aa84657c2a69157714ac85505efa7493f0ab)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9370b47bf653a1ab1fff5c428578d3f2adf9563aa87afc12ae087705a78327c2e7e58995c42ae2953f2a092d0b96834b590aaa6a0e3aae855556aaeb550af382a5c2eae) (ReplayFast.packedGroup 0 0x3ffec855686a859943e2e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| pos 68 ||| neg 72 ||| pos 92 ||| neg 96 ||| neg 100 ||| pos 103 ||| neg 106 ||| neg 107 ||| pos 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| pos 68 ||| neg 72 ||| pos 92 ||| neg 96 ||| neg 100 ||| pos 103 ||| neg 106 ||| neg 107 ||| pos 116) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| pos 68 ||| neg 72 ||| pos 92 ||| neg 96 ||| neg 100 ||| pos 103 ||| neg 106 ||| neg 107 ||| pos 116)) (b8 : f 8 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b48 : f 48 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b92 : f 92 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b116 : f 116 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 72, 79, 84, 97, 136, 145, 184, 193, 201, 206, 213, 215, 232] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| pos 68 ||| neg 72 ||| pos 92 ||| neg 96 ||| neg 100 ||| pos 103 ||| neg 106 ||| neg 107 ||| pos 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 97 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 184 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 206 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 232).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h232 : (2 ^ 232 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h72, h79, h84, h97, h136, h145, h184, h193, h201, h206, h213, h215, h232]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R2.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L1Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b116 : CertH5.Sinz.extAssign p w 116 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b36 b39 b42 b48 b68 b72 b92 b96 b100 b103 b106 b107 b116


namespace Packed32Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 96) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 96)) (b96 : f 96 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [192] := by
    by_contra hno
    have : (pos 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 192).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 192/2=96 by decide, show 192%2=0 by decide] at ek; simp [b96] at ek

end Packed32Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L2Proof : Packed32Bank.R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L2Data.link m sz extraU0 extraU1)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b96


namespace Packed32Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 48 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 48) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 48)) (b48 : f 48 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [96] := by
    by_contra hno
    have : (pos 48).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 96).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek

end Packed32Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L3Proof : Packed32Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L3Data.link m sz extraU0 extraU1)
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b48


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main (Packed32Bank.R2.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof) Packed32Bank.L3Proof)
