import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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


namespace Packed33Bank.R0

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(7,true,true),(1,true,false),(48,true,true),(0,true,true),(45,false,false),(54,true,false),(44,true,false),(38,true,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(7,true,false),(1,true,false),(48,true,true),(0,true,true),(45,false,false),(54,true,false),(44,true,false),(38,true,true),(31,false,true),(31,true,true),(55,true,true),(19,true,false),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 1275158531) (leaf 2348900355)))) (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))))) (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 39035280089091) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 40133852274697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432583)) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110511187370117)))) (.fork (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 42334217805837) (leaf 81000834017453136196747268))) (.fork (leaf 86321394720901) (.fork (leaf 112709673787525) (leaf 95118293082253)))))) (.fork (.fork (.fork (.fork (leaf 112710479126669) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863667727) (leaf 87420906365063))) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 82208726765350394861289480))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 114908697043081)) (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 1220629) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 122108149311589196837830788)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))))) (.fork (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 84626873552489231146975240))) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080595979) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 103914386186381) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 17044242358287))) (.fork (leaf 34636696870927) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 1335331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 55528894341157) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 100617059360903) (leaf 127005338427527)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 1400875) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739076749) (leaf 129361999467265690067828876))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446929) (leaf 106114751783085)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307680279) (leaf 65425170161715))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023577) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 17248559295) (.fork (leaf 17248559293) (leaf 12953526449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55531042054213) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 117111747289221) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 114912455598217) (.fork (leaf 128107132035209) (leaf 137826103698209809360273604)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59928551710789))) (.fork (leaf 59928551710733) (.fork (leaf 51132727140421) (leaf 59929625468997))))) (.fork (.fork (.fork (leaf 59929625468941) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932))) (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 130305886822541)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109789777520525452) (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))))) (.fork (.fork (.fork (leaf 123709085524113) (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172883088))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 134704470319253) (leaf 141453323896930263275028676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 65426915254343) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038389123694614) (.fork (leaf 122609976631495) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 122609976631447) (.fork (leaf 135804116164759) (leaf 135804653068487))) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593)))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344))) (.fork (leaf 103972048137830297584173080) (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048))))) (.fork (.fork (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 123709622509769))) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 119311441666201)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660))) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))))) (.fork (.fork (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144474900589715786290544798)))) (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 145080544100153216969933008))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968)))))) (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181459523) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 1892455) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (leaf 62129454243913) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (leaf 66528037642313) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 147497805479605312215908520) (leaf 147498100659037338227769512))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442033838))) (.fork (leaf 1974385) (.fork (leaf 70926084153425) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))) (.fork (leaf 64328208916533) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975162423) (.fork (leaf 65427854778423) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440295513) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16846250203)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245757) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))))) (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4227341) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4227353) (leaf 4276505))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4260135) (.fork (leaf 4210987) (leaf 4243755))))) (.fork (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4358447) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685)))))) (.fork (.fork (.fork (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4325697)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4342095) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4276569) (.fork (leaf 4342105) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4309349) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4292991) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))) (.fork (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4440501) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4473289)))))) (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4424145) (leaf 4489681))) (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783))) (.fork (leaf 4424169) (.fork (leaf 4506089) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4407807) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 1138723))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627))) (.fork (leaf 483339) (.fork (leaf 1138747) (leaf 548875))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14362001419) (leaf 1794187))) (.fork (leaf 15033171979) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 1204259))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))))) (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 12080021523)) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 14227767315) (.fork (leaf 14362001427) (leaf 1794067))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 16643981331) (.fork (leaf 10939990040) (leaf 92369177608216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 14698086424) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 16308699160) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1532067) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13690830883) (.fork (leaf 14227767331) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1925155))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))))) (.fork (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 14698217512)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 11275165736)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 98967589650476) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 11543273516) (leaf 112161729380396))))) (.fork (.fork (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 123156845821996))) (.fork (leaf 11543601196) (.fork (leaf 11543666732) (leaf 136350985551916)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 112161863598126)))))) (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 116560312827956))) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 136351522422836) (leaf 12214296630))) (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 112162400469046))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))) (.fork (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 14227767355))) (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363))) (.fork (leaf 14362001475) (.fork (leaf 1794115) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1597555) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))))) (.fork (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 14228021332) (leaf 136353669906516))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176))) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 136354475212896))))) (.fork (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97)))) (.fork (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 10939883651) (leaf 13087367299))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 108312969388163)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 110510650499207))) (.fork (leaf 110510650499205) (.fork (leaf 110511187435657) (leaf 118482109776551452418818180))))) (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 119691183188135269071143044)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 43433863536647) (leaf 81604190059559036492267526))) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177464438922)))))) (.fork (.fork (.fork (.fork (leaf 79724190736521) (.fork (leaf 97316511015053) (leaf 114908697059469))) (.fork (leaf 114908697059465) (.fork (leaf 97316510998665) (leaf 114910844559501)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 116008879808643))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 117108525670533) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 118208171532423) (leaf 118209782145159))) (.fork (leaf 48929945346057) (.fork (leaf 48929945329673) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 3959676955) (.fork (leaf 12550627467) (leaf 14698111115)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 18144022454287) (leaf 52228882915351))) (.fork (leaf 52228882915343) (.fork (leaf 105014032031887) (leaf 87046200935750735069642768))))) (.fork (.fork (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 88253503491431971867082756))) (.fork (leaf 125905692565637) (.fork (leaf 1368103) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479))) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811120685952419553314) (leaf 127005875364007)))))) (.fork (.fork (.fork (.fork (leaf 33538124898317) (leaf 59927477723179)) (.fork (leaf 59926403915789) (.fork (leaf 90671650296583557193433100) (leaf 103915460059277)))) (.fork (.fork (leaf 130303739125901) (.fork (leaf 96218744414351) (leaf 105015105904783))) (.fork (leaf 131403384971407) (.fork (leaf 106114751783057) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 64324987412517))) (.fork (leaf 64324987412501) (.fork (leaf 64325255864341) (leaf 64325524299797)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 131781917195880447467733156) (leaf 1499191))) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 65425170161687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 135802505322647) (.fork (leaf 106115288719541) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 4362592305) (leaf 4362477601))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 55530505183301) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377182341) (leaf 136617030286625992909299906))) (.fork (leaf 56630687948871) (.fork (leaf 48933166964805) (leaf 40136939708425)))))) (.fork (.fork (.fork (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 57729259986953))) (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 57730333810761)))) (.fork (.fork (leaf 57730333745161) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 51132458688581) (leaf 42336231399437))))) (.fork (.fork (.fork (leaf 59929625501773) (.fork (leaf 51132458639373) (leaf 59928551661581))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 130306155323589)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989293708) (leaf 100949364644899552838074382))) (.fork (leaf 62127843418185) (.fork (leaf 140244250521373594172883144) (leaf 140244250521373594172850320))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 46734814781461)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400518164) (leaf 119311307415701)))) (.fork (.fork (leaf 134704470204565) (.fork (leaf 52232775720983) (leaf 65426781003799))) (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 105181121531399715726983244) (.fork (leaf 105180088500219139439820828) (leaf 69825364418591))) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969867424) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7181492323) (.fork (leaf 6913024067) (leaf 6913024035)))))) (.fork (.fork (.fork (.fork (leaf 7718396003) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 64328477483107) (leaf 57731139264549))) (.fork (leaf 59930162520101) (.fork (leaf 128108474425509) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 147498100659037338362216616) (leaf 110016824868412175078228012))) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 62129722695761)))) (.fork (.fork (leaf 62129722695729) (.fork (leaf 62129722499121) (leaf 111225898279995991999184976))) (.fork (leaf 68727329300533) (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 69826975162455)) (.fork (leaf 69826975031351) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 66528440393785))) (.fork (leaf 66528306077785) (.fork (leaf 136905775554793) (leaf 136905775554745))))) (.fork (.fork (.fork (leaf 136905641238713) (.fork (leaf 152334099125940578825339096) (leaf 8523833451))) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 16846250171)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 139105067180221) (leaf 69827243532351))) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4276489)))))) (.fork (.fork (.fork (.fork (leaf 4309257) (.fork (leaf 4243725) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4243741) (leaf 4342047))) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4276535))) (.fork (leaf 4325687) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4260159) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4227397) (.fork (leaf 4309323) (leaf 4227405)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292943) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4276567) (leaf 4227421)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4276583))) (.fork (leaf 4309351) (.fork (leaf 4227437) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4358527) (.fork (leaf 4473221) (leaf 4456839)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4522397) (leaf 4538781))) (.fork (leaf 4456863) (.fork (leaf 4489645) (leaf 4506029)))))) (.fork (.fork (.fork (.fork (leaf 4506031) (.fork (leaf 4424117) (leaf 4473269))) (.fork (leaf 4522433) (.fork (leaf 4506061) (leaf 4506083)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4522491) (leaf 4522493))) (.fork (leaf 4555261) (.fork (leaf 4456959) (leaf 4489727))))) (.fork (.fork (.fork (leaf 4522495) (.fork (leaf 9664815120) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1531915) (leaf 1532043)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 16644137080) (leaf 9663832080))) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 92368640737296))))))) (.fork (.fork (.fork (.fork (.fork (leaf 94567664025616) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 117657408552976))))) (.fork (.fork (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976))) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 136349106503696) (.fork (leaf 1335315) (leaf 12080799796))) (.fork (leaf 12215017526) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 1204291) (.fork (leaf 14228283476) (leaf 1204331))) (.fork (leaf 1204339) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 11544059948) (leaf 1335363))) (.fork (leaf 13423108168) (.fork (leaf 13691543628) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 95669054717996) (.fork (leaf 13087637548) (leaf 16308863020))) (.fork (leaf 109962840309806) (.fork (leaf 13691740236) (leaf 14362828886)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 1990851) (leaf 112163608428616))) (.fork (leaf 15772319828) (.fork (leaf 14698594390) (leaf 16644792440))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x763036340b1a198c098d806307a341d1a068c1a8dc1518051a1c8d06460246c1118011a1f0c0f0de070c1b0d058680c3074360d0c050d0c860486e010c1e0d07068183068360a0c020d0e060606f810302034001a1ff40ff581fd06fd417e807eb877d037d40bea19f409f5807d07bd41de80debc35e815ea02f50e7a067ac09e831ea08f400f5c3ee81eea07750dba05bac06e83aea0d740575f865d025d402ea1e740e75819d069d414e804eb871d031d408ea0874007587ed03ed40f68376bc1768076a1db506da02dac3368136a01b41eb5c1d680d6a1ab5055a015ac3968196a04b408b5f005a0f9a83cd40e68366b059a019a874d034d7029a0c9a824d402683c6b071a031a868d028d7808d070d4186a04340835800d07f541fa80fab86f502f5407aa1dd40dd581750675413a803abf87b503b540daa1ad40ad580b50735419a809ab86350235401aa1f540f5581d506d5416a806abc3aa81aaa05550caa04aac02a83caa0e540655c34a814aa02550e2a062ac08a810aa00541f95f07ca03ca86e541728072b0eca06ca81650665704ca00ca87a541d280d2b0d4a054a80a507257832501254112a00941f1583c501c543628162b80c5074541a2a051419158245004543c281c2bf030a0d0a828540428382b060a020a8205000570ff207f281f9437c817cb01f20ef283790179786790279403ca1ee40ee581b906b9415c805cb87390339409ca18e408e5803907d941ec80ecbe1b640b6501b28759035960564196504b200b2e1e640e65033286990299602641c6506320232f0432003287e941f480f4b0dd205d280e90769706d202d2866941348034b0f52075281a906a97f82a900a94394a0ca404a58229002943e4a0f240725c3648164a03250e920692c0a48324a09240125e1e240e25031286890289602241c2506120212e082400250fe283f101f161bc40bc501e20ee2f837101714338a09c401c587b103b140d88358b82b100b14398a0cc404c586310231401883e8bc1e880e8a1b4505a201a2c3a881a8a05441945c1288028a1e4507220322c3488148a02441c45f831101114108a00441f8583e101e143708170b80e1076141b0a058419858261006143d081d0bc0d08350a0a8501420e42c1908090a08840085c3e081e0a07050d820582c06083a0a0d040505f0c820482804143c081c0b03020d028281008170e020602810141008000b0ffc07fc81fe06fe782fe00fe43bf20df805f9867e027e403f03df383be01be435f20af802f9873e033e409f031f3f823e003e43ef20f78077986de02de406f03af3835e015e432f209780179879e039e40cf034f3c14f004f21c79063c023cc10f000f21fb80fb9c0f7037720bb901dc0edcc1b700b7219b809b9f00dc0f5c83ae40d703573055c015c872e032e7025c045c802e43e701e73039c0d9c82ce00ce7874e034e40a7219380939804e078e41c700c73868e028e404721c380c39810e020e400703fb3f07ec03ec86f6417b007b30eec06ec81760676704ec00ec87b641db00db30d6c056c80b60736783360136431b208d800d987d603d640eb036b382d600d643ab20d58055986560256402b03cb3e0e5806590d2c8296009661c580c59022c042ce00581f9907cc81e606e660b9803990ecc06ccf02cc0ccc8266403303d33074c034c86a602a67014c0e4c8326409301133004c0f8c83c601c67fc3630163203190e8c068cc0a3032320919008c0f0ce0e1806190d0c8286008661c180c19020c040cf000c0ff483fa40fd037d305f401f4877a037a702f40cf4827a403d03dd30774037486ba02ba7c05d039d20ce902740c74c11d001d21f680f69c0ed036d20b6901b40eb4c1ad00ad219680969e01681e690734819a069a60a6802690e340634e04680869003487ea03ea607a81ba905d401d4fc3b501b5205a90cd404d4c03503d520ea806a9c3550155202a90e540654c0950115200a81f29e0f2807290d9482ca00ca61d280d2902940c94e092801290f14838a018a61a280a2901140e14f830a010a4105200281fc983f201f243790179380f2077241b9205c819c98272007243d901d93c0d9035920ac901640e64c1990099218c808c9c01903e920f4903a40da4c169006921d480d49fc0a903292094900a40f24c1c900c921a480a49c049038920c4902240424c00903f120f880789e1b880b8901c48762036260588198904c400c4e1e880e89034486a202a2602881c8906440244f8222002243e120f08070986c202c2406103a138342014243212090801098782038240c103413c141004121c0906040204c101000121ff00ff1c0fe037e20bf101f80ef8c1be00be219f009f1f807c07bc41de206f01af182bc00bc439e019e3813c063c411e200f01f7183dc01dc436e016e3c06e03ae20d7102b80cb8c12e002e21e700e71c0ce034e20a7101380e38c18e008e208700071f0fd807d881ec43760176301d80ed8836c016c70cd804d8806c43d601d6303580d5882ac00ac7872c032c4096208b000b187cc03cc40e60366382cc00cc43a620d300531864c024c402603c63fc1c600c621a3105180118c38601862043104180018e1fd00fd103e886f402f4603d01dd106e802e8f0ce804e8807443da01da303680d6882b400b470e6806688134431a011a300680fa883d401d47c36a016a203510ea806a8c0aa032a209500151c3ca01ca206510d280528c04a038a20c500451e085000510fc883e401e461b900b9101c80ec8e0d9005910cc88264006461e900e9103480d48fc152005221c9106480248c112001221f100f11c0e2036220b1101880e88c1a200a2219100911e01101e1107088184068460a1002110e080608e04100811000887f803f8607e01be105f001f0f8778037840bc219e009e1807807b841dc00dc386b802b8405c21ce00ce181380638411c001c3c3ec01ec207610db005b0c06c03ac20d600561c32c012c201610f300730c0cc034c20a600261fc38c018c2046104300030c3f401f4207a01ba1c174007421da106d002d0c3340134201a01ea1e0ea006a10d5082a800a861ca00ca102500450e00a01f21079081c806c860b2003210e900690f814806484124201201e2183880188434401443808807084184204200821800807f041f800f83c3780178203c10ee006e0c0b80338209c001c1c3d801d8206c10d600560c058039820cc004c1f86300230401821f400f4181d006d04168006838750035040a82194009418050079041c800c83c3480148202410e200620c0880108200401f81c1f000f021b8105c001c0c3b001b0205801981f04c000c087a041d000d030d40054080a007207064002408220401003e030780038086c002c0780c0074041a02050019018240004043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20498b88829427f1309ed1cb08218a6f130833072849e263f120ee119444ae2614da0e6304118288c13c609ed0b9382bac1c8d298986d687eb263130e6305b5833ac2ed60aeb045385c9c6ee12a8984da830326513177d0fc487f8419692c899f048dc02691317110b844922646121efc9c44c398c6e020c6d05758361c5d42176b06c18349c13c52b0984e682b34126d2309853185e4c59812d098ba9839aa6a131fd106f8494262f622ec09c84c2b943e0129098749836b262133701054a8f82615d60afa9704c22b413c53609851a82394641216fc9504c324c13c53209871585d4c15160d8b05ca82f5248130aab05d14e0261812280996b08dc0260130801070482dac18b60a8107708222277e308010fb5832ec1502178105c0827626be30ad304458345273e3092b0f7e4a7c61d9a0ccd076f487c6141217c906e485c226de30d9b0bb582aea75e32ed10f8c4abc614c60e3d047e48bc63e060da911584b3c658c21efc9a78c2ccc1be124f19540822aa71e30beb0f934a3c6177a08e29878cca042ee520f18fa087c027ee31f4d0fd28d6c26ee3091304f149dc614120dab043585d4c17a60a0b04d9895c26ae317050b84495c62e12170504e24a5c614120d2b0b9582b4c17a6173304998e9c61be20a8907284c9c67c421f009138c7c94114a1f110b7e89a0417a9387186ac85ce250e308e915004c1c66aa208e29038c298c11c60bc305d58234c3e553bb1862d8396c2ed60aeb06838381c4bc135b19f588e9046e020aeb070385c1c65613eb1862d8396c2ed60aeb06838381c65630db5073a48ac62f460e1d06558234c3f9524b1853687e946a420bad06c385e1c2ed60aeb0f838311c15f60d0d04f68317419292d319ef085caa6a6308d304c5494c61a6608ab112885e8a62631f730f8c484c62ea60e2a9f18c22ac1356175305e9822cc3e66323190c8837c24463081d0ff68b0c62f4634319e7087bf248630ad3069585bf2506308011b8082bac19d60a8104f087d4416361f1b0bb5827ac1a4e1f871f504d7463ed608eb074d4e7462ed608eb0f7d85fec49c13ed18ba982cca5da308c1058c4db4654a20a729368c5d4c14e53ad184448349453420c5a9168c2c0c11c53cd18bca8335259a33ce10bd14d346136217089268c222415020e5b0575833aa41a31f1304714fd4614c60b53066985d4c15a608ab192885eac49213d518ba982d4a5aa3219104f84d5462ea60daa92a8c298c1c560d2b0ba982b4c1b560aab047185d0c17453a5185a98a9462ea632518715823f244a317030f81828c258a317a30bf685db248a30be104444e1463e0a08fd1828c7c641c5617530fb94be46146a16fc9bc8c5c244f230eb10f804ee4641222b91853182ccc2e661f330ba982b4c17a60dab0695826ac69212191850482f24139217089b48c298c116609b30ba982f4c1c5608ab04358d24611fa249185d185e8c2e860be304714824616662ae10f998b84417a617ed04d585e8a66231f210f8048c4616a60dd30ba982f4c1c5608ab0be585e8c2eda17ed047e4b8462e660ad30695823f27423090304714a84615a60dca9908c29b43e3a2be09e08c8f842e1d2c11859087c0268230cdf0b8b82ffc17ee0a9f04ff85f5c147e2de1059749f862eda17030bd14af86193a091299f0c2d4c3e0123e186ee87e3a7bc30bd304994b7861a6a39e09af0c3b2c2ed925e186da829d273c33d4117a08d30443c30833049985d4c17a60dab0b958e70255c3176d1970c5d4c1d9522e18f828238a79c3306105554b3861986176c9a70c340c2f4524e18bca82b5271c31fc90450834d414a120e197b0832aa7ec317530ff94bd8611a60c4a9bb0c398c2efa21209db0c21f412252b618f8d827ac3f0e0c6c9eb0cd58415012d61857585e6a6ac30ceb12b0c2bac6e01396185368317410ba0d9290b0c316c7cc3176b06c3831b26cc30e0906648349454c30e7b063682fac108d3c6186a987e3a58c30b15069582b4c111538618bb683af43df930618569834aa40c33c8104444fe8614f60d2497d0c23a43e3137a184c9834924f430c6d139082b525743099304f14ce861c120e6305568332413c60d2506938a6862ed6087a98d0c2bac2f0d21a185568278a7d432c0106364ba8614da0e470713827b455431fa3062e8318a45430cb506364f28614121f010b84833041b920a509450c282410c20c6104284fc8614c63581166087bf24e433ac10bfd4ec863ec217089590c38241cc60c5b046d8349c5381352184928b0042f5a292186938c4862ed60d869090c284c14f93e21853182d4c64422f409310c298c11663d411910c5d4c1c7a25009e10c29b4123a171d0631490863e0a0b189c10cd6042dfa2ac1072282eac3f5608d304e9823cc1ae6228099e0c342c161617530469838ac175639c19ac08ab025383088904f1887061ce2178505644bb0668020a089b60c5c843e0126c1842a82e52758308eb05c34ab0614c60cfd0b7e838f459831f9304714d30614121f01048885c8414a23c410be485c225e830a6305a98334c2ea60ad3071585eac42813d418531822cc1366175305e9838ac10d621419ac08238c3f2616fc9b20c28241c1e17089d20c382418520e2904444890618b608889e20c372416220a509a20c2e0c13d924419fc087c04122217211dc0829427f030a0904308318418a23b81876285bf257030a0905318342411c53d818fc982af43df935818bc985bf24b0308d305c54e60610120c0906b8886062e620a809f40c7c4419fa17d51340c38ac2ea60d8a9540c5d4c1c9532818469824aa450308e9058c4f2062ed60c5a9640c7c042f960bd306e94e2062ed60aeb05b585e6c7e030a8106b8820226e03172716008b40276030801067585e6c1502097104044b4062f0e0c6c9a80c5dac16d525018715833f2720316f9055c8271262030801067585e6c10120c0904b88e80616620a809500c7e641a3132018f828226244030bbd04fc85fa25803300107314d0063e021709066982b4c1565300185298254c13c5) (ReplayFast.packedGroup 6 0xe3b04f1830641dd229a51ad2c7e8c10c60d1d06a14a6961cc617c3044985da417312ea58704824b4195a08c9063f8366411ca0e2f1cb487c44139625810fea4a2963e461fa29852c38241b120c0906368dc966342179a9392c7e3c1cf208369592c36947a4933259c10884c47ed13d2584728c4925a4b37011c0482bac19d6179b1f124c4966c4a35589092ce0247c4b080915b08f4e26c4b2849068a498966cf208e29d12c36ac2f561753056985c2c19a63311058a4909614c60e2b069585d4c15a60dab05558238c2f460ba305818d7141bf20e4f1ce282d3a6b8b08af04d78e7161986320494e2c5ef464f21efd060e8ab841c5536c5996287cfc2e7e2ac59c6c85bf2658b0da50bde8c314768a1efd043f834ac11ca35f09862c298c13fa0dfd05ff8368c10a634309da2c214c71b21efc99a2c2ca43e520bf705bb836dc146a085306ee8b9e2628b0a090bf4837a410c20ce89b22c253c109e0ccf061a8220c10a63c4597bc85e8a588b0ae9049d8331c6ef13845847587daa508b216104444c11619d226d107154fe16126e1f4d059b4de163f620e3893c2c2c0c2f4609a3076e83b0c12b20ba9189c4d616430a17a305d187c0c59c131859b428277a430b0edd066e85db25d0b26050f8b4da16400a1f4d055f4ea1619d20be89542c27c44f223c789142c23ac194d3c858fd283352590b1f430461835ba490b0c0504894e2162ed608eb0f7d85fec79a13f0584748a5e25e0b17cd06094dc1614c61f7306d58238c3e0a1f189182c298c1d960dab1c024d41614120cd1076882362520b17a3139c82362420b0bb905d14f81614120a630bbc825624c0b0a09066882b4415e13205853183b2c1b563bf89602c282419a20ed10bac4e01657f208e29402cc48418b530059608827c2400b0a4d04a683b7a5ff30e63069383a9c6f713bf99d0885db257f317a305d187c0c2e86176c96fccade452f20bb692fcc38ac115617a307018244c197a08fc977cc398c14f617271ddc8349255f31f3b04dd8356416713cf984f185e141a4934f99030821ea49f3267904594e3e657720a62947cc298c10261fe316184fde617462f799e7085bf26ef30d99054c835741af92b79870282a145b7208769ebcc382442c2088906c28d98444312979853187dcc1b562e389f3cc36ac11c52e798bde8c9e26cf30dab133cc84c42df93a79862e827b254f3293906d54c9e63dfa30f106f44f1e6141208ab1f1885d4c2fa23aa8943cc5d4c10660a50903cc27141746171306424dee61b2609e293dcc7d0c11c53bb984028278a57730e2b045587bf417c617a296dcc298c3fe60dab041c8230c11c531b98731830147d732e090fd64bae617a209310fdb82ee47e712ab9840082d346ac20a81165cc38c4701134b98400833ac2f360a81059885fc24173084910304fce6110617a3066c89ce6195608d304f94ace610020c210be082e627a7308010ba887d442f820b8105404a4e62ea60ef2989cc2ee4160616f90fac4b8e6484208e29b1cc200410120c0906388e80264730cc9070485d24101234398bcd890e615d638398bc387eb250730a630fb18205c1dae36d915784df667bb216fc93ecc2314188a0c51041985d4c62613dd986958e36415a61f4312044e76611560aab075585d4c15a609d31ccc4db661c560d2b0b9585d4c15a60bd305a9822cc111609331f4c4e36614c60e2b069585d4c15a60dab05558d38411c53b5986d585eac2ea60ad30b858334c68b1355984728a4645f213959863883a4415913159958c82e8c2f460cc30b81899662eda3a59876585f2c2ea60bd30b858374c68b336c117644916614da0a710b9c834e42eba0b229fccc22ac15560eab0ba982b4c13a60b530765836ac1a560c8b1b608cf2273330b530459828cc19163e998f808db0443e20b1506608294255330a6304fe837f4125e083f0551834d411560aab0ba982b4c16a60a330695891024e3309b9076182e8a563308ab075585d4c13a60b5307658322c6d822148948ccd7c41a5531199e10884661a862ea09f0cc38246e020aeb0bcd820243e921749110cc21b41a4a084705f5839ea48331f8f05dc8303a50330a6d06ca8bfa4123a09ec97f4c29b4152a0a5d06ca4efa61dbe1f0d04ef4cfa67ea2231091f4c38241a4e1f270bb582fac16b60d5b044485f841c621f889774cf98416d536e9840c82864113a0c7c9574cb7842e1d32e9840083b34181208090436831042ee21ff5054a4c3a6782239e10b874fda614e61f7314384dda614120a6306bc82a7c10a609c491b4cf9a42f353d69850482d4c11662569952487c0272d326491cf04a5a611c217bd05f4485a615f63e69857585e1c625136698f808bb0472520b529534ceea4173a3da89134c39442ec239489634c5eac4611346985f682bf248d30b1306a44e1a6173a0c689434c20cc1c66175304e9836ac1c16230904e24eea63e020c690fa98234c18e53da997a087c025b5323090b7e4d6a61cf60beb04238c4a253530833192485d4c1d7a35e09754c251c13d936a985a985d4c2fa53aa9845985c2255531fa904ec4caa616a60cd30ba982b4c16660ab316a84e2a6141e0a97075b82e3c131e0d0f04478323c1d72176d1d1482f241d963a290ba987f4469e139298ba985d846f1131298566831b2425317dd0fee827b25c53178304f64d8a613e20db112844e8a614120ecb06e585d4c15a60b3305598e72248530a6307658372c2ea60ad3071585eac6b0228f11f904ef2614c60e3d057e4cf264c9223090b8a82c543dfa1fed1b244e7262e12219106d8827c243930b331970899225d930b1510a48279459013ac99c6485d4c1066170b1c7082c541982171117604e32614120b530459836ac2e12230919a489d2612660bd30b9585bf2669338e1070887c027a9326211f10833f45a6234c09ca4c29447882314984888bb0242931715058a82e946c930ee50bb64992613ba0add0bb64a9261c2217089924c20cc1266175305e9836ac2e5624889c24c5e5413a9284991848d5442e15)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x337d8704838c411120a7105378359c6db1397d9b6082c5252fb0a6d06cd8216c2ed60beb06238249c53393a7d865687eb254fb0a6d05b5837ac2ed60beb06138251c5339387d8fff88f74507a0aeb072d829ec130e1787169e83024101229bd0ff38aaf25b7b0a711a6e4d6f610020e0906b88f372537b080107048398c627a0a810638835c4657a0888955ec92f47b5132bd85c487eb41a4a2cbd84c9836b2697b37a10fd6492f610020e09072082a041c6208890538839c42dfa0e2b0ba983b2c2eda33dd05074b4f610b63a3d05f585f74124e0862989ec3824181208090718822243e921fac9d1ec29b41b36085b0bb582fac188e092704f687f7410c5283d853682dac1bd6176b05f58309c128e212904314af7613863ccc99eec370c191d23dd87138d6742fba08629aeec2414113125dd8400838241a4e17270f9385dac15d60beb06cd833ac1ab60c0904048f37615020e711a6ec38c4111124dd850485be472020c830fec8341411b2375d861885c224ebb0d1105ea4ed7615863ccc95aec382416d60ceb0bb582bac1b360e5b0604820241a62215d8738822227cbb0cb9073c87ee418f23ccd0b7e838ac1a5617530569836ac15561f8f053182b0c2e8617a3116885cba6f3b09b905dc85e5c62020b9699cec330c3e86291c9ececc6e41a492d9d86b882a026b3b0a6d07238389c533b09ed0431834743f453e9d84f68ba762ed60c469b4ec7e9418da0d871c4282e1a653b1fc9062848a7610021fa50b9882a54493b0a2105404e27612720c45051c4c2762ed60d9a904ec22843f920cf0978ec243c6a39371d8f7e8ed141a560ad3055582e8c2f3a2fad16784d47610ce0b0f1f0e4e4761b7a08e2948ecfb344799311d92368bd0460393e1d85318ffb41c7a093d04ff833f410a60e2b069585d4c15a60b53044588074603b3909058a48076679a38cc9ff6ced343f1e085310768cbb463da0ce5123685bf41a2a0e2b0ba98e334151626c098f6c91b45e8216fd071585d4c1d96176d0ff68af3265db2c6d1676891b416292ced9276837947b5124ed8bb685f2c17a60dd31c84483b652da1efd0715834ac2ea60ad305458222c4cda088f16b6ccf341a2a0da505ca8e33252db0b53066985d4c15a60e2b163487bf24cdb08530f7e8b3c41c56175305a98e42258db1fed0b8a891b62e16088b0ba982b4c1b560d2b16d44beb614c608531c16839b47ea2384d04b18a3e471f217530459829cc3ee60c0b06c58332c14120a630b7e824ac1a560b2b046982b4c13a608730bb98242c11160aab070582e8c2f46179d066187e7415860be30581834542f4a1f010bd482504445a362d11008c51419c235709b16c282411d217190642825243fa9222d850487ffc138a1fd5062487cb2705b3ccd11188ff342fda3c449fe6c7bf474a20d2b05698222c579b0d1519e6c5d043e0123cd85318238c71f2175307658c8142eda17a31e708f6027d9b0dab0bd585d4c15a60e2b04558372c58a21efc9e66c5db44cf20eca9a66c7c04499b267905a94e3362dfa0e2b0ba982d4c1b161f0104a082f524e9b0d490b844ed3617222de114268913414120853066283b1446120ab706d585eac10d63a25045085d4c15a60bd3041982ccc19a609b31d388f282489b36d90b7e4e1364aa216fc9426c382414da0e6306668e3546a1a0eed04018280c2ffe0d2f04298923411123ce506c282bac2f0e1fad070487d24195a0809073f8366c7f32176b138c82aec2e721f6e9246c200418b60e5b0bb582bac1b360ceb0404830242e623b01054087dbc1ae22835073f4d43610020e09181a87cc42e623df510ea8222418b60a5b072d85dac11d60aeb06cd8361c1d0e0ceb04048e9d4170a09b71ffac2a041ae229889bfac36ac2f5617530569838ac1b9638609efac20041c120a6d1c3a8222418b60a5b072d8256c1ab6176b047582bac13d60beb06cd821ec1b0e0d1b069d833ac18761f2704048349474ea2375065482aa419020991054c48dd610020a6d073182a0456720c210be085cf415320ae9173ac201413c60e930fd64e9d6100234110bdb8214c76020a810767835c46d693875935a8d0442f6e08531e7282bac2f0e21b504048366c2ed6173b055d85f1c1ab21fad0556832b448b22eb490dac29c41ce22eb587678dad6506a082e935ac29b41cc63d351e7282bac10760b3b0bc383b1c7e6a173d045e8ba943f593f358fd68bcd61c120a6d0bbe82ab411922ef905748dde27a6b08010704829b419520aa90bfb8214c586a080906cd85e6c2ed60aeb049d85e1c153208c90fd64b0d614e20e71063b823dc506b3f99138c4c0d61c120c0906cd82e6c2f36176b047582bac18b6093b05038349c160e0a7b0bc3822247daa21d5991c838227dab0d2505368398c3f5a0aad0656836d412ea0e1304f185cf4117a2ea49c6ac20041c120a6d073185df43e120d3106048366c1736179b0fcd85dac11d60aeb04f582dac3fd6091b049d85cec15761fbb05038311c1a8e0d270bad83b6c19760d7b05838371c14f608070bc385d1c3f5a0c6d164a8a25415da173d045e823b415c60e2f065a8fa54532b0d99074c87f0413213e9586e282a143f12328905ac820442eaa0b7515548390a592b0a6d073187ff418060974944ac398c2efa281506da827d4115a0ef506fa8c6e4651209e30fc483494196a175505ba8210c148609b71f0ac200414da177d0540827b41ab20c3d1a0a87e141ad21f389a0ac25a412420c990fae4a05610020a6d04ba839d4193a33e50fc487e042eaa0b6499f2c398c1c260bf907214b7961c123ce51422497961aca0e749cf2c29b461ca0e6298f2c3824184e3f6510304bb9614da0e63063187e8c18ba08031172c324c3e453ce58400833ac2f3608090604831c4430130e58ffe8200c3f453f6587048389c124e0aeb05f585e1c10b6086d0fa4820225acb08010704829b41cc6370105758326c2f3617db05e38389c623208090604831c43e920a7105a4832c410da084106c382e1c2ed608eb0fed824ec1a4e) (ReplayFast.packedGroup 6 0x22eb054b8219c3e1e0a0f05428b9cc101e3d130f88839b453520c509175c200414da1f35059a87f843eaa37f306d68a254150224850621835c4136a09ed060a824341a46179718a14d5ae1d6e23cb1bfe8a024106a0c59163585c943e4a08a50fb38315c19de095f0faf8f32a58d70a631c35827f47889386b9f558282414c60d790fbc8247c3f12380319d58a8ac2fdd33ab97bc85e8c1c06214b048987cbc17b209a90ff48b9e4149d3eab85048298c7656093d040b83b5c55e20e2b0b9585d4c17a60b5304598362c1266170910f885c4417aa33cd05284ecae3f121fad1c0182d84125a0de3127c8a6cc446225f90ba982a2c1b16382b15158279c172a3c2a9515c7d5412260e031e224f0ae14120d570b8485c442fa9382b8fff83af43dfa092b04698bde413161f4b0bd182d542e060a2c91e5c20043ffe17d7054f82ffc13fe16ff0b8b8337c50120835062c8c74c3f1217e1054088b2e1c823da89e65ce52c173e0a090fc48e00c16c224f90b848cd2c197a0913070185e8c43e22d4a99a5c7bf41aaa353104954b52e15560ad305198d34a72970b3504cf8c52e48da0d1490a5c29b41c0608830f818244c3fde0cbd05ba87bf464220e2b04f685d4c1d3a35e09425c5e8c17461f031e894fe2e17a20e310498834c46ffa1f8f13058f82c17722d0b1b458c82c2e4a0ca50fcf8862e110617a3107087ed26d170a630fff827f417fa17fd06b182efc2f460cab05558234c15a609f3062587d2c1a5608d90fda85ed41a8a0e2d052a839543df92d0b86df8220c2f460aab0569834ac18b22af09f05c5ebc175e08af19054982e165208a9175c85dda64170e351bf98cdcc50160c59054b8f44c7ef1280b862c8ffcc3e063c449ff9c3abc2e063c449bf9c7d14118a09b905dc87cbc172e09670b978840c76020caf0575829ec130e17871b808e00c1a4a0b3506f18850c150a0aaf173985dd4159e3d130f88839b41d7a29a910388db4418a238510470823a266e70a090531835e42ef21fef0f978220c52092973870e82b64105609d305f94b9ce14120a630b7e838ac2ea608b306d5839ac2e1230530471491ce2dfa38931439cc1c41c553073870482e243ff20c0905748366c2ed61fda95d9c26e4177231431880832ba5b670e630bc385c9c43421fac94d9ce134799931b386c387eb24367080104b88308413321f849359c200414da0e630604820241c620931069882a0418da370104b88361c15d6176b04cd82f1c1c4e359d062d824ec3f7608631129821744d260ce30fc24c4ce10022c331b8082bac1936179b17e9830244126088116f2832c258670e0905c48e022486728530bcd82f1c1c4e0c0910f187e8a5fa7080105368398c19d6179b05e38389c6b3a0a81060487e8c3eda0e1316fe4c74e14122a53066785ef464921efd0470838ac2ea608b31e69c5c2443e234d38b888314249a70e091ba982bac2f3608090ba487d2462a537538704829ec2f0e0d25066487eb246a70e0919d08d94c15d6179b040485d2462a70d25073d82fac108e1fac9b29c398c14f617271e7c4a94e52860b35065f4894e14da38530fd187db41a8524539a1c8302270a7359d1429c2bac7005305384428ba4a40a70e6304f18be4e1a4e3213059349e4e184e0e27049385dac15d60beb05b58316c150e1787042d8c64e181208091ade8a6225d27172d0f894da4e19062f049349c2004181208091ade897f4692617c104cc4d24e10020c210bb84e24e2dfa1f131684838aa41270e09060483b643f460c270bb58ac4e16d60c5b1b1c822227a270b431f2e8d9e41b1e2ae29c89c382410120d9b0bb58316c140e1f070444826d4195a0e0c9909c5dac11d60d8707438a622682708010704821ec18f60a7b0bb5823ac15d60b6b062d8371c2f360e270604820243f462dfd0540831c41112093110f1c34c41a853ee384048366c2ed6173b055d8e1c255c734c305e285f142f1e24e29671c3024614608089271cbd04151e0801053687ffc72c60ca90754827dc1aa62c010bfb82c9c76ba08eb063b83aec1671396387048298c7e4637fd06a98b0041a4e17270f9385dac15d60beb06cd833ac1ab60c09040482f446b7a30a31251825fc11de171715ee8370c11c6176d07658372c2ea60ad307798282c1c560ab30f7e82f8c102622a30fd78aa8e6c720931044448a8e157208d90fec887c4138924a39dae8f33419860d6e9851c38245b7a3b009f91c7ffc46460e8f06a983b342e2e244d051f48c8e14c608a31dae8f3342f3a0cc30ba185bf448da08e3071585d4c151633c3160083b34169a0ccd059385c9c13be0be706b782afc11d60aeb10768e3641d760ceb05de8c70a67871fff0ff387efc2e9a0e4d05ef8830c137d29c3850882b226387241904338ab0c117234b907348c3a4101d2ac38400825c414e20a8111f487fda6987178f13a182a3c3ffe3f4307474830e5ada0b149fa1c3b34139a21030b8749d0e151e2b429da1c2ee467392b4384db8d50a6687170906828e4027a8708091b7887ce26a873e031bfe8b90c799929439081828fa62872f1d05374850e1cc63e4386718a6225c870e9d1d2182b0c3f1d3a43908187e3c10020a6307318330c2e8608e306f18a20c7d06318304048366c2ed60b6b050387c1c1a4e09e306478920c115a0a81070685cc41369318386478860e16e20a0e9f41c398c18120d9b0bcd85dac15d60d270bc38278c191e08ad0fd64920e115a1fe506864a20e10020e6305378277c16e2080906cd85dac1576177b0f838349c13c608ad04c28343411720e21050a4840e122a2f1c9f01ce1f45e823afd13fe8f7f4799a0e9d06e18a9f452fa08091ade8323a70070e63053d85e1c2e4e0d2515d087eb26ffb1fff074749ff61cb60aeb137e8d67267fb0c091ade820227bfb36fd06044b7f62e620b3106a1497f610020e09044485dc41c620e9b1c2282a026dfb297d137ec3a7479993afd84008f3341d3a179d1ace85bf448da0aeb072d8a9f452fa0c0904048cdf41502097105378359c72f9))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178d04268d83c4e1e3f0f04c78b43a7e1f0a6304fe837f41d45270f85048298c1af217790f978220c11b12d0f85318238c621e172904548b7e2621f176d0b8183a8c11860a0e9b07c7c94114a0dd49d07c29b464220e95068e8247449092c0f8fc78d03e5fee170e9207c2ffc177e0e8d041f4c03e153e1fef0746837ba5fef0e8d04474dfde13fe17df0746836fa57ef1fbd1c244cfde14da0e63175b82a4c13da0ded10fb4e7de1002087b1c40829ea43ef080107318a5dc10120d9b0bcd85dac15d60b6b0f83829ec2f0e0a81069282e1413260d0d0ff287eb43ffe08ff057f87f9c15ae0ef7050f8397c185e0bdf0fcc8b78252ef08010fff835c416e20a8105b58ad742ed6273706cd821ec1b0e1ff506048349412620b850fd6830bc11fe0aff077b8397c2dfe09bf06d782dbc3f320bb90441838d45ef216fd0751838ac15862ae0975bc20043ffe0923189b89cdc182a17e5054082dac2ed60d9b06c3820243fea1fad0b7f826fc1d1a0bde939bc20041cc639d70bb58366c10f608090692835c41326303705404c4de10020e6306988ad7418120a8106cd85e6c1ae20c150bb582bac3e0e0a7b1bd083432506f23571bfe4c0de3ed60eeb15ae823ac13d6088704838aa2257af080106138249c2ed60beb05b58216c7e0139d7840082dac140e1f070540826d41ae2090c936bc29b4184620db1fab827b245af0c4707238251c2ed60aeb05f58366c1cb60deb19fe4fd5e1d0632bb0fd14dd5e1cc6179b14be82bac15263fa091abc29b41cc62f27041a8ce5c1c620c0906cd82e6c2f36085b0bb5823ac15d60beb05438311c1a4e175b06538201c2f0e092716138278c6f8e1f890fd6827b41dc22bc706d64ce5e1cc621bb174b8338c567617c31a09890cc1a4a093104c98914a5d2f08010704829b41cc636a706f18fd9c63ce0b7106b88e01c15020b6b0675837ac56ba176b057582fac1b360adb051d825ec17f60d870613827ec128e0c09043487eb413da0bd106c4820341d3a2187141e85e541c060a130bb2827541c320a0f170383adc131e0d0f05c78223c3e1e0c0f0ffb82ae41b4a08590bde833e4799a0da914b94c79e59ce0c591b738395c76cd36e793c98a1ec131e0867054b8383c171e31069673c245471ce0c5910734e39e1306279310c38a1ea41cf24a71db34fd9e14da080913bd8fa741b353b6793c98a1ec430e22c704c78219c1c1e0b8f04478323c2e1a390690b3c26bc2e1a0eae9733c200418460d71043182a042fba286711d38382258cf0bbf0b86829fa48cf1fef0b868207a50cf08010bbe832d43ff60c070bb5827ac16d60a870fc38ffd2474f0b6b067585dac15d60d9b04bd82fec13f60c090bb283624709136a787318278c640e17271c0382bac76013ca784cf87e7c2e1a085e9253c395c2eae170d0fab4c29e6d3637fd062c8dc9a5e4f2cb91a9d4dc9e100223c70440838c418120d9b05cd85e6c10b6176b047582bac17d60a8706238349c2eb60ca7040385e1c124e280912138b09e1cc60ce31c014909e14da0e6304f187e24601237c71de3827b26f8f0e831e108244a778f214315e3c308c5a7a328891e3c398c6a76083510dd89b1c19c62b3b0be1890cc12622ec786048a14c2f3526c7943d89dec15620eb7166348b1e13061f8319034b31e10ce0b8f1da38ec0416e20aeb04c38ddea7e8f0a9704078343c1c1e2ae89da3ce01c640e0de304c782a5c6a8d2d4786968e24a6a8f0e0f14a34951e11b239bb061c4a51e100235870b9287c94194a33870611835c415020b6b141e8ad742ed6099f0fcf8366c184e0d1506048861c3e160bd107018234c18961fb499c3ca3ec18120bd106988e7ea6b0f3907048a89e4c7d0e22cb16fd4861e55420a6c9f43c20041c120e630bbe8308c1ae21fa305408260c14260b6b067585dac15d60d9b04bd82fec3ff609fb060485d942f2a0d8904ea82e4419692d0785408d41e3f5a312105b54e41e4f26170f1883c5f7410c60b4317394b81e10020a8116fd8308c507a170e9903c398c7cb609e306988349c613a0c089c03c398c12620c0906cd82e6c2ed608eb0b9d8349c19760b5904f18360c1bb12dfb840082a046ba217709cfdc5c943e4a0ca50fcf8217c6296099f0bee89e4c10c60c6305a18380c19ea1fb5072585d4c109528fb86cd85e6c2ed60aeb05438ddee2f0e298893bdc20041cc6080906cd85e6c10b6176b057582fac16d60a070f8382a1c1a4e1787049382a0413c61fad06d68308c48f61fa304c1826d248f70c23060a8243250f70a6d04f68311c148e0e4704a385dac11d60aeb05f58366c1b0e0e87072d837ac632539bb9fb083bca5377096d141c85f7a43770a6d0fb68acec68b60e83195d89e4c3f4532bb906d8f0841226318904538329c154e176b047582bac18b617c705cd8b38c51b60c08959dc398c19c6385305498324c62a5353b8400829b41cc630a515308bba41a4a0a8114048302410120931069885f0412e20d711b80831b415d60d8705c38276c1c8e0bc7041385dac11d61fdb049d87eec1c7629db0fb68d67415261f2294edc29b41cc609ed1750821a442320a13070c8338c15d221b304ae89aca59b73d430fc24d36e14120a3305598f34a51b708091ade87c8a41b7080106138249c2ed60beb05b585f1c10b60a810404835c412e21f2292adc5f7410c61f5d061385dac1a8d3e5b85368398c13c6345b069385c9c3eda176b05758271c4231345b84008398c13c60d27059385c9c2ed608eb05758366c3f8e0ceb1d808d67410122d9d0f914d66e3f021f6492cdc3a0c3fba0c6294cdc2d741d29319b8ba982b4c1b560d2b15604da6e3ffe3f8b06048366c1736179b0fcd85dac11d60aeb04f582dac3fd6173b055d87eec140e1f0705438311c1a8e0d270bad832ec1af60b0706e38329c14f608070bc385d1c1a4a356b0fa28231468360e8f1404820d44835341b85fb88f2a483709b9070782e3c1d6e098f13f54ffae2f7a1efd187882fa24fd70d0f073187e243f5a380305b08264c1bc6) (ReplayFast.packedGroup 6 0xdaf05ef821641a6a0a6d0fff92684191a170d0b7f826fc12ea0b8304f685f0c10c60ead1cb0526863ffe4ca10b7f829b42f2a0ead2350825d4170609ed1cb085f0c10c546a1853687ffcff8209bf0be18ac9413da0b3f1e1082754193a6ca1858e8318a99430bb9148e839b46e3a0bbd14d95e2861cc62c330fd6820d419260e932fe09ff04e6824f21042c87fda9e430a092590974841c02090105848245c6a3a0ae6a590c5c9419de095f0faf8217c7a4a099eae90d2084e2421f97053b8247c3e3e0a9f0ff787cbc1bde0bb918ac5c486c4421f353d1097884668a0d76af10c2a5c7c3a29430bef832bccc432f792310c2ee450957a2185ff82efc107e08cf0bd782ee46d89622184008a6546822742105b68375c55317421875b8a6ec152e3e1d076f832bc177237d8a410c7ddc13be081f053f87d5c42057fc19ad2829b2bf830a6d0bbe82ed41cea097510cf82694193a08a304318a5f41cba0e993160832d418b21f9506879070410ce61c1040f987043eee09df053f87d5c10fe39e10417587066ab2170ea0e0d330410ce4ec105c791b029d83091f04e7837bc3e223608a360c3adc14c63f47071e83b5c2fbe3d49051758b0610021f3505a882d9411020d90a660c7ffc103e0a7f05a787e3410b2337eac60cc29c506e3dff1bfe9d504e6820d3106048e0241b360b9b0bb5823ac140e175b06bd82c1c1b8e0db5140a5cd06fa82097f04ef83a34157d7d41a6a0828fc2e1a17bea6a0c323477d17541bec091004e8025e8138a099404103e0a7f30a05c506153e0bff30a0c38d418b20e0905368398c2efa6b81059a9de04db020d25043d831ec14f60e7b0bb5823ac15d60beb054d8316c3fb6093b0543838ec118e179b04238b38c181208090fd685dc41b120dad07498338c56724a00bbc0c398c1a4e2f930bb5821ec1b0e34bcb5c0ca98418da0d2506c385dac1a4e6d80bec0c34c4a4020c08b6c0c20041c1252010604820241c6209310698836248802740122808b7ec144276812f40c5c5c1bce1f0d05f35da063f1e0e633e4082e1413c60de3328082afc1ade09af0441826e46c9d7c81b28082afc1ade09af0441826e4b102610106f18d93ab1030a6d073185df4166a3701063682bac1b0e0b8704ed82bec2ed608eb04ca82a543fb61fbb0f7d838ec2ff608c7058e83ba43f0a1795067183b5410d20819053e594063e1a088ea280c398c7602098505758278c130e178710a15840614da0e630bbe8278c13261fad06c382e1c2ed608eb0fed838ec118e4a0187748dba4d001520186cd85e6c2ed60aeb054385e1c42863802ba00c27fc10fe1f0d06df510062fae17570f8687d5ad00327ff1fff87c34127e082f19ff82d3a7fff0cbf05978cffc199d27ff86a7838fc3f9e33ff8f888988452fd3dff8bba88b5c5d3e2f3f06b882dc462fe3d7f06928dff476fe0e31060482e6c2f3608eb057585d6c160e17871f9f820043f121fad0fc0820341bea0e751e3f4edfe67ee249f14f74cdfe1a96319b05a54f5fe14f639f70575838c42f360c0894bfc87c464fd317f8ffd8201c2ed60aeb05b58316c2f3635bd06044c9fe2f7a08e1185f4f1fe55720b35165f8398c2efa09e314f7838c418120d9b05cd85e6c3f36176b047582bac13d6173b0bad8231c1b8e0ca70bc385bec16b21f890fd685f8477e21ff51d07839f412860912965fc398c19c633f707188bb1a517f227106e74c2fe64920c50905fc2c0c18253f3f93c48a0225e7f177d04048366c1736179b0fcd85dac11d60aeb04f58246c1bb61fdb049d85cec15761fbb050387c1c198e175b065d835ec160e0dc70653829ec100e17870b7d834941c0a37fd1404820d46cbe2c2714f7838c43f121fe10770832d410020a6d07318278c53de08810718826443f121f810bf085e0415d22b5f04868e83c1d2a09b504f682dd41cba085d0521826641ab22cda95afc29b42efa17e504f6835f47cbe1f8505b487ce41ab20c4305ec4f97e150a176904cc4d97e10020a6d073185df416860a9304f18378c3f5a092d04fa85fd4473e0e310fc487f841dc21f81065a83a54741e3a7891cfcb67c122a329e96cfc867c601e37f7120783164633f247305314867e1a6228149f4fc87c418a12e9f8693897742ed60d7106cd82022653f2e1f124f8202417362285184f4927e10020d7104068b41a613f080105368366c17361f9b140485dac11d609eb059a82dac1af616fb054087f94741e09ed0fb2831741d292e1f8fff82ed41a62178d06048e0241696174b05cd85e6c106a0ad305e9823ac15d609ab0bad82c1c2f0e1f890fd682d8413ea2baf04ba8380c1486241907514a7be10020e630fff8cb3c10120d9b05cd85e6c3f36176b047582bac13d60b6b0ff587f6c1276173b055d87eec3df61f0705438351c198e0d270bad832ec1af617fb05838371c194e171b040385e1c2e8e0a8104f18febc555e09150ff28e75c176a0d310bc687e2416960b6105698deba7f5f1fff16d785bfa6f5f2809041a8b6bc575f17d7054f85c5c18b234da96d7c29b43ffe33cf155782f7c1d1a09bf06988bf3c13da0c1504d683432555f0801053685df450121fad1d9787e241a6239d7060a8208413da0b5119088afdc19693b2f84008382414da177d06c489f3c15d22c2f1ceb8305410420e2104f6835f413321f851ea18356418860913044e82f62585f2815077a8bf3c7c2a0a4305ba8244c11aa0b6497e7cc84410860b7493e7c5df410220de1065a4cf3e3ffe09150ff28e75c1a1a0bb5069885e343f120b4b0569834ac18b209ad1852820d42df932cf8400838241cc61fff06b882dc4150225dd05b5833ac56ba09e30bb582bac1bc60d9b056d828ec19f60d870fa38271c114e0c0905e8824c41b12324f07474d93e749e264f97bc83a8a749f0a63046189892649f0a6d0fff85df43f5a3701049687fd4106a2c0f048a82cd448323a0f04f68250c10d20e9d124283164197a0e7d0f7e820641c56092b069587da42ea608d305698362c1d960dab04f982d2c1556)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f2eb964c337c10a628beb164c36147e6942c9ad44823e41b8a5a493c649d3263f5a2db3179a820147ffd78c984299fd243f5a2db3179a8378c100a17f925445fd26ae924f4916d95bd261c2a0e94a7a4c398c1c260974aba4c29b41cc61f3106ac9e924140a0ce306f18384c48b21fad053a824b45e6a0a6504f683a74b29276492f24824fab2930a6320a48dfd411c60b050f8283b3a82930e6f048285f3abc937649073783b0c633d764985318dfd411c62c851c495e926100a2db2ad24c200414120a6305bc87de4153e081f0bf78214c5ef25e890ff79be24149e2ef927c482ab42e620a81063882b2414220e9104e78c1442df96f8984708ffaa9f13080106fc820145df20aad29c48399493120a811cac83ba2a71308010536835d41c060e43075187db41a3a0b43076183a5410de0e1505108fb8a9313177d07328299418220c7d043483062bd131f0d05d185e8c1986088314e287cbc1bf20a4ead44c382464720d24a544da0044ffe528994d98d91444623ff304de88bc2d9130e090f848322498a217930fc98214c1c8a1745066282b141d8a0e351bfe87e3ceca26bd131188263ccc12490935848245c8fe2083eb584c5c3c14120a630fff91fc418c20e6105848242411c60bab046982e2c159617d505ea823943e594909858085c041bae2b8105cb836ac2f561753056983bcc1b966208b304c24c418120d9b0bcd920242ed60aeb0693903c2c4130e0905368b0146a0a0e03060e85db41d3a09ed2404830241c620b8910dd520261b360b9b0bcd8216c2ed608eb057582fac1a4e0ca70bc38249cdee147f1acd892dc418120d9b05cd85e6c10b6176b047582bac17d6093b06938329c2f0e092737b88380c81e20b8f05368398ce5e2098305c187eb4700609e304f68371460e674d107498218c1cba0e992c788fd1ae5e358f121788383c461142f186d585d4c2e1664f10b9287c94794e0d14b278c323c111e170d1dac563c614c60b290454829dc3f6e60310fac503c61cc60bf906c1944c2dee30a6d07318861c3f4609ed3a688f0846eae248504f152dc614120e0905368298c17a20e310498834c4171221bb04f683a748f624e710bbc829dc19de1f2f0ff78207c48ce6e71054189962dce34031046c539c614c60e6323d88238c1b5617ab0ba982b4c1de60cd306e5991c4a0e20e0317508861c15d63803067189e4ac8e31fb70457826bc1d5e21670bb682e947a495071856c82ca4d062176d050e87c04191e088f0b8682794629547b1853187ffc13fa0bfd0bfe85ebc177e2c67046c837cc2fe60ad305e98232c149617b50fda836941c5959b18704829b414c60e63174f8f5fce6620bd10718824c41a620b8906c4886ec57ae09ed06118861c10c6243307018284c14ba0ce31ceb8fd9c2ed60ab105b88b99c16360d8705a887eb41422092d070793cc41bfa17fd0bd78951c2edd4f3185048298c11c60bab04358234c17a617b304d989d32e6630c0906cd82e6c2f36085b0bb5823ac15d60beb05b585d6c194e08070bc38249c637261310692544c6584e09e2b098c20041cc61fad1c018264c6f8e3f3f16ce8fd9acc630c0905cd85e6c11d60aeb0bad85e1c63721f88b118c38241cc60c47052388b5c2ed608eb06cd821ec1b0e0e87195e83022d06317250f92833bc794e314ab018ca9e411c540318779827cc2ea608d305a9836ac3e1623090ff78207c48ce3458b5e8c2cd4e3a20c4705238391c128e176b047582bac17d60d9b043d8361c1d0e0e5b06f583024537a0808b8e8d83441b360b9b0bcd87e6c10b62d3d0bb5823ac15d609eb05f582a1c1a4e175b06bd829ec2f0e16fb04939d3441a4a5651071891342e9a30e6306028a8243f5944d187048398c17121fad1c018324c4dae2142b068c382414da0c090404838c41a620b8910dd827b42fba43510bb5825ec19f60c270fb28a66c10c5435184008398c16d60c5b05438d6f415020c210510945443f5a0dad07498324c4ab5515185c385e1c11d60aeb06bd82bec3eca0e94bb28cb0cc5e4d56518400829b41cc60dc505498278c4b3609ed10c382d742fba0983074a8d66c3f114c5187048398cb18208f906e282e2417f21ff9060285e2460e60c0906cd82e6c2f361f9b042d85dac11d60aeb04f582fac16d6091b049d87bec140e1f0705438311c1a4e0ea70bf585d6c1af617fb05838371c2e3608070bc385bec124e09e3068993984122a0c59071a8398c3ffe589129888287ce5221fad06498b4f2e5231fff050f82a7c3e5e31b905dc836d4103e74e117bc87fbc11061f0d0bd1562461cc61fff057f8233c2f5e2c3318dc87eb4166a0db5053f8324c3e7e2d3d0bde9d38417fe0bbf05dc87c346189531185318398cb0222c3318dc87eb4166a08b506da824b419260e9328308b4f4517e66113a7083adc9c227e11871e824f47d020a2ea708d584488026800ab08dc8449821661185048398414ce0e6704f385ef47d0172118beb87d5c132e0b9717bc890a417723584a608cfffccc420acf05578cffc109d781197bc8a12ab0231fff047f87f9c15ae0ef7072f85d3c1b5e080105368398c3ffe179517bc975842dfe0bb9142591384185e42e10bba98b842f1a0bb50441826d41d460b433b7082cfc9dc2506104be83a4c13da0c0d043287f9413aa0a81044e829029dc317350fa85db8614c617bd0f7e838ac125617530469836ac14d63693047158b8648620b4aa170c7ffc1b6a1fbf0f86826fce9c30e7504ba829941c8544e185048298c678226210b8485bf42e0a0c91071582cac2ea609d30fb98362c1b560e0b044c8238c138a0b03062483a8c3faa1f9d0fba82b0417c95d618400829b42efa2d3d0be1827b478421fdd063183274153a09d5052083a541b2a0a81055a8208416a14e618fff98184637208ff057f87f9c15ae0ef7050f8397c2e9e0bdf042c834d4141216fd17a0838ac2e5636c10ba982f4c116609330b84887c44091506194ca82002c0c31fff06da9e28411fe0aff0ff382b5c1dee0a1f072f87efc2e9e) (ReplayFast.packedGroup 6 0xe7106568202472260d9b0bb585dec140e1f070be3826d4141a0b5d34828208414296905856488704e79171058400833ac2f360c09040491814e6820d7105b882a041662172ea302cd47457657a05850482454fd720b010b8082b441da20d09076b8375c2fae08533bdc838d4b5f21757062c8bde4a00a6ff93ffc85e5aa00b1f5722008ce7417457ff9870482dc4cff16ff9870491be45d3e63f933fcc20248ff30d9b0bcd85dac15d60c5b0bc38e9f4111163f984008382414c60e7106b88222418b60e5b0bb582bac1b360d87067583024c3b20a8106f182cc4172e16fd0441838ac1d46175304618f9e28df31f57220089c62b5f3080107048298c1cc60bb5275c97ae4166a0c5917bc98b84d2f20aeb067585e6c79ca0c090404822243e621731062d8296c1ab60b971d8082a042ed608eb05f585e5c1ae2087b06c383a1c3e4e7a790fab8365c1d866b29268c83a8c1a4a080505818278c2dfa0d1314395a5e61c120e5b041d82cec2f76178707638222449a60dc5323c85e5cf4f23f3506cb5e9e63ffe1f11048285bf41c5617530fb987fcc6bba0c390fce83b0c1186178d148e591e614e2080906cd82e6c2ed608eb0b9d82aec140e0c470be382c1c74fa0db53fa45dee61c120e630fa2823146f3a0bb904dc82bac172e1797072d8336c14f617271b8082224106a0b35053883a141aae0d2506fc85fe4132e09e3193f82ab453857eb985c79dae2bd73370105758b7929d7308b516925dae610020e093f9c8dc0415d60ceb04cd85e6c11f60afb060482024c9720a8106388a1129973096f06b787c347bb164b984008220418822fe9054a838541ce20b711ade8a01465d17f39840083824106a0b35045a978a41812080905e882ac483b2177507388ba7c1ae20b7104448316c1cb6176b0575828ec1b0e0ceb054085cc41702084105988906418b261d906f187e3c14c608532fec96f642e4a0ca50fb38257c173e1f9f0457831bc11066c3904718230c4c9d6c398504836ac10d6175305e9820cc10960e2b04d9821d43dfa21f10fe68255469a61708afecc7fbc9652270f0402827cc1c3208d3065e8e7c2b7b30eb704c79d764709a6dd9050782b0c4c9e088306075b7663ffe62e10bc65d766141e55d985318223c3e1e0c0f1bfa8bde4110671d984718230c1d4561d99f5c8398a83b30e0925f49346413d24e99226c9d36499b26cd90bb5821ec1b0e0d250ba48222414b608eb2d945f36613720a0eae6cc214c3f1d6cd995898382299b324d32cac5d3661c120a7105428eb4289b308f906e2837e4100a0c590704890641d6e619932ac829c411120c5b052d85dac11d631b30743836b41a261f8f0429935641b7e2af105d79d00411062cd0a6acc223c558a1f0d064759566b2b21f8f04299d962b2b3080107048222418b60a5b0bb5823ac11360e9b0658822042ee176598704829b41cc608490fa4831c4169231b30bb58376c12760c47069383a9c13c60d132b4c825f413da0ded342c87e7c81316859b82c8344cef3170598f928329410be0c6f0f8683b0c4e3224f1067a5de669732081705f38259cbd022f791da18841297330a09053185bf41c56092b0ba98234c11660dab05358263c484a1709047187c34105a0d03049f946661b7a0c12b0ccc2a7c103e1fef042987c3466e54e998b9891ba4b5315699853682e641b26175d0bb456a6610020e0907318222418b60a5b072d8356c2ed608eb057582fac10f60d87069d83a1c19d61f2705409aca41a4a2e75159c5026610a616fd0715834ac2ea60ad30765836ac16960aab04c785db414c61fff12128238c2f1a0cc3075182c0c181d4d198704829b41cc6177d320c87d242e920b49290c87eb41b0e0b870bb5823ac16d61fdb049d8331c17763639057482a64140a0d9906ae8338c1af9521985368398c2efa0d2511a9821ec19c6176b0fed8b112c8330e0904448316c14b6095b0bb5823ac13d6087b06c38346c1a760e87061d82ba48fd26b29069251fa61cc60dc528308a4243f594be9853183164e5920eb73454823e41b8a5ae92594947a4ea5271e9042994ea41a7a173f37c487d3ae3d309ff1fff547a68dd20e0904448316c14b6176b0475836ec1b0e0e872b5451ba61c121f49255456ba61c120df9040292da42e625ce904449b2a479c95ce98400829b418b60e5b04ad85dac15d609eb050d82b6c14760cfb068387d1c138e0ceb0703830ec15020db507748288493120e95053a834741c854b6984008382414da177d3d3487d2418e22db30fd682bac1b0e0b870675823ec15f6176b047582a043fb60e3b046382e0410820c4107748306418fa1f6d048e9bd22f4d308010704829b41cc6177d04448814c18b60a5b072d8256c2ed608eb0575827ac11360a3b06c387d1c1d360bdb075d87cec18760cb10fd6835641dd2088105c08210419261771060c82ce418fa1f6d05b454ea61c120e633d548222418b60a5b072d85dac11d60aeb06dd8361c1d0e56a913ff9a0043f5a0dad06898338c140a3101156282314db9156a9873187cc47c860a04bd54c38243e9272a92554c90e479c972a993ff9a004995236390bfc833acd9530aeb16d9532a63f5a0b87047582eec140a0de3120c94a22d1530e092f948349410f6176b062d8934c11115f29870485d2411120c5b052d85dac11d60d872d94c3a1cd6534d290fd652ca614120a6306bc87de4153e17ef05278214cdf114d29965e8398aea530a0904308318414c20b09040b85c5c1bce0e6705f397a0410a627d91bec578a61c120d9b05cd85e6c3f36176b047582bac13d60b6b062d8236c3fb6093b0b9d82aec2ef60a0706238331c2f8e0e1b076d838ec17760b0704638371c14f617870b7d8222474fa0c591269837143f5a2db304968bcd4100a6611075b94f22e7930e850b9154f261b6a0c5931649cb24f39224d2b6e4cfffc13720c4f0767839bc3e22327ebce4c298c11f20dc50fd68b6cc125a0aad0bfc8356448b27ac93f0890b24e9920bb904dc85cbaf593091f054f969241772)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbad06c39a3542f0d7dd5b6ea9775612520836b6eadc75410020e0904e88374416ae0897059a839e446d21ff0b8eac319c161e66d5045f832dc166a0e791cf28389c15d62d00b36ac363c85a946d58bd5821ac15a60bd30669826cc89a952d587289135414a142d584db99354146e0d37059a92f14ab8a7f54b26ac39e4b1a944d5850485d844ad158d5848798352d1ab176b057582daccf8a5554b06ad705481ab0b350f875fd56146e08b70feb9f5541a6d775587658372c2f961753056982f4c16660ab306e993d92a6ab0e51052885d847ad17d55b2aa9bc54106d6d55932485c3a9aab27b904d15d556d32a1f00aaaac2becb7896555859a92f146e023561057582becf129715587318318c10c6098315045f9561c120e630456832b413c6088904c1892128cab0a6d07319115418c6086305c18260c13da2b8906238291c2ed608eb06c387f1c45ca1faca22ac29b4184e0a270bb5823ac140e0c470583836d413da0b8337cac259414e94f958400829b46e02356125e282bac15020afb07038321c17820c950fd282194111e09b504f68223448f60c8eb2cac7e9414e9459587318394c18a609e2b4cac37c413e257650fa08a1e4116541959078823c2fd2b0a630715834ac2ea60ad306d582aace3b146958fd28a0646d395a958fdc8b38ad52b0c792e9252a561c56092b069582cac2ea608d305698274c116609f305558382c49ba0ea2bc4ac200414da0d9504ca8219418ca682504f65025610021fa1044085e82de2b67c5059a8d582ee2b0e09072d99e92ce2b0a6304e289dc445c15b15849690a92d62b1753061552c5614120dab043585d4c17a6083304d9829441ca217111d905545617260853072285d14158a0ec51184836ac175617ab0fd5821ac2ea608d305698274c17a617d3041982dcc2f6608f30669835cc1366170f068793052f82b09292e0acd58480496c158f8882f52982b090f0bc78363c161e1f8f054b83a5c18ce0a8f04db82b3493ca77e51608820dc12520e793df25df9614120a51072887d844ad17be586908b044106e6c892cf2828241c1217910fb087c042e120d410424835241112092d3cf2d149418b559e5862882504194149e5a77290494fdca2c1105a083282fdcb0a091e208ec841ca14ee586748203c14b229690ffb51b9616d60ceb06f585dac15d60beb061385c9c128e55c5141e8318c9b4a7b64ba72c396c10760b3b0bc383b1cc5920888b472cf5441c5548e586cd8356cdec950e5854b90392c1cb0e0f1ed4503961c1e5964bfb2c316411427e24b7b2c3334b7494f6584f8837c4aecb0a090be88de428ecb098305ba5ed961c120e5b041d82cec14f6098707638e0e49aca088906c28bcd29acb0e090f8487fe4e48965658403832d46e0179658fe88de42b2cb0c5917a08db04bcca246d223290596162a7e65866087c02bccb0ec51184836ac10d6175305e9820cc2e1609b3072882c543ec23ca0a932c298c1cc60cbd06de8238c1a262ef904f18371413060912a232dbe94f0cb24f910f8561961d8a230906d585eac2ea60ad304198334c6d820a50b7d2c9d2414a14fa597a08cc44603957a5b64492d12cf4b2db3044451e96137a1efcbdd2d2e94174d5ba5ba9283022d74b0e793fe252e96d9127a04b9d2c2004154209a1054050e9610c64da506315769610c645a506315369614da0e630fe18308cd38945a585368398c1706098324d2c27b42f8609e2a8d2c29b41c8e0e2704318318c18463440a752c5ec43e0176a59c8e82bf2ad4b0d2b06b582bf460a60ebd04ce85db2954b0a09045982ecc2e1242a584d883522f94b0e6306368361c170e176b04758349c194e09e306028260c6f8e2ea0b852c2becb78a170eb052c38241cc6088906588356c17d61f2704f18260c14e9472586138249c2ed60beb05b58316c10b633fcb192c354c1d1d4325974f8b002fa4b0b353fe2574969a4a0c08b692c21c43e014d25955183822ea4b0e091e72834c4111145258bb58c6caf24b1fc904785649611060ea2b492c5e6c90494925870385c1c1b6a0d74b092c3b04159141258f8882262fc4b1f173b1299894198a6fc4bb12c33c4118a0ef0b312c90c42e654625853699f141bd6283d05f58288c5d5152258400838245a7a23dd141e82bac10120c09072d834c42e620889063882a02d04b0815054052096cf8a70258604834c45bc96025aae28318a804b67c53fe2c85a44ac25bc4b7e2c3b1446120dab1f688ba12cf8b080107508368415015bc587238389ca7894bc592b08391ae78b35091b1454f1614da55c511ee8318c132a0d9505ae8327413d955c59094829b2cb8b0a6d07318288c104669c584f683a0c13c571c5841b83ae4141d61c58fe48c012838b0e0918f28dc0415d60ceb064d85e6c104e0c0904048b794a68a080107048398c626640c507388d8e414e21f490658821b417020b87047582eecc18a0ce307098861c3e4560c596b282812818b0e0907318222418b60a5b0bb5823ac1b0e0e8704368203419260daca5a2de8141c6a4344a9a2c34947c3234f8a1a2c7e3c10a642452aa283adcbc8a7a44aaa2c382456ba47f923225e51614c60e2b049585d4c11a60dab05358238c1b7a20beaf22c323c191a170ea722c20fc191a0a7eab22c5f7c191a087ea322ce60410017a4585c785c3c1a1e0e0f29225c9169a520d24a922c3164152e2102a122c298c152e704506b682db413fa0dfd0bb18245c107e240f05518316473b17045b44283adc18b25f84a022c350416820e38afc2c298c1c1e498539a09e6142e4a1f2504af8267c3f3e085f068a8f7642e160c8b0f7e85d4c13a60dab075585e8c17460be313dc5e616904229bb19ce8fde2930b08010704992142ed60d9b06048202417a20e7106b8822241cb60aeb067582a0416626c850b9283294133e1f9f045783a3443156c859a078840c195e17df3c08592161c120c5b046d96c14111168858fa282ee413720eb707078343c1c12710505758396c19b608892d829cd046a3a170ead82c200414da) (ReplayFast.packedGroup 6 0x1fc907158f544fd5978ed870782a5ce1d968edb2aa82cd481d970ed841b87f24fed960edb2aa903b6978a55c4bfb6dd9b4cd595f6db256820d4acda0a9735b68383cb6d9476d84e787c443e315b6d85c790db2d6db0a63071e87cdc18b2660d160850db618b2766d041b575b61412262110f087c4464fe0c510fb085c24f86a170505a08cc92e2db0a090531827141a0a0b050b848238c185a5198bb36cbd045821566d862c82824a4da0cd10568834241dae0dd73f12549b684da0b8f3036509b614c60e3d0fb187cdc19fa1fc9071585cac2ea60bd305a9822cc126677e51b6c9eeb2c0db43ad046283314af5a0c3717a0891b4ab5957ad87079b834b75a7bada06a85c3ab75b2f4131d685d4c106624f93bf258eb6116644cca1d6dc6b4186e2f411236956b41d8a7864aad6cc074126e0b35069b92c54c35a230913a45c6b63f920e0f3356586b614a241ad868887c02fd5b0d2b0b9582b4c17a6173304999b2b2cd5b0a093c6685d4c11660dab118485bf42e56297105e985c2412662048b656da2b413e14cad85048298c16f23768b256c26dc1c1e4f2cbc56c391c1c4e6024b456c83c414a148ad8400829b414460e2304f683274192a0bc1070a53cb6152e572cbb96c34d4fec9572db49687d14106e17b9075c836e4171e0b0f0fc78263cdc1a0c0f0b878283c4ac25834ba96c2bac1c4e0c63043185e0c1b062b88b496c2e3c131e7e2d041b544b61a6a41652c32504b643e277e4bf16d88b41a420c5904508b04419a60ad30bd588c2467d2722d16449f232e45b4b0d0fc7548b610a64d74b116c3164f99a1fc93a1697364e51a5fccba16c3b2c1b9617cb3c0685d4c15a60bd3041982ccc15660dd304f895f343e015fcdaf6687c04f79a3b910fc755f3614120eb12e6685c22f79b0df104f883ac417621f8f377a9bb34eb9a17530419834ccb99a0a30bae6c282414c608b3060585c241d125ccd0519838cc15a609d305558382c40f15ecd99f487e3add9b66cd0f998ae4417a66a0cb366c28241be209f10fe883ac42e1208b30ba9894c46d22176cbe66c7f24e9995ccd850482a2441e21f90ba66d6e34161e728d37a6513364e9277e4bc66c282410660b330728829441be209f1054487d0414922ec0b7a6c203c1c6a7d4d1184836acee1a17530607820ccb09a0e510528837e48daa1ff6bea6dc9348e1a170f10b4985343e1e2f413aaa9e536166617330ba982b4c11660a333bf25853614da4bc51b809571415d623dd35268223ca34a1fa5232a82d7419296a4d8418998941be1724d8607961341bf21ff71b8082bac1c8e0e273226891342e1d644d91ee95714b31a0c62ac26d2f146e023d790575832241c4e3ac90b87957146b520c63069285e0c170a3888a3c6c5e0c1b0649a4adc6d0a34e51a4bc51b8082bac18360e2705878203c812a0a592ae288f743fee0c63071a9663614da468d33468303cb06a17830fc1827b4111e0e9d0611977d48f4a38a8b346ddc345b51468d871585cac2ea60bd3049994d52e51b0e350f888878414a1428dab8695232f91b0801053682a941d4a0a9506cf552366e020aeb057d82c3cb78a080f0b87829641a6a3ac90ffb85d841ca274350bc989d22ee1b6af506d555c365bc20b0f258651c361a6a244cbd86c36f42df23692b586c30d4aa294b0dbfe285c3ae61b37010575833acd249430d8f9a8dc02fa1b0c4504dc82c6475e20a68ba86d16541a49550d8bdc820daca1b31013e6c514361cf21ff0bc86c97941501590d8536822b43f860c0d0431829746b39410d869887e22fc1b3c211bb08ba82dc1b0a35123693e92ec1b17d704e687c5acc1b68e5067e51836180a1f88bd06c361c73a20b86b506c26ac4fc14a0d85048350412821741057887f442e120b2d0fea53036146a2f40ba06c30d42df9540d9e4285fec881b3ac106365e0361d960dcb0ba982b4c16660ab3191858036f94a0888a006c382418da283106c387e1c2ed609eb062d87c6c2ea21f5105488914297eb0b53066985d4c15a60b3305599add2bbeb0a09076288c241b5617ab043585d4c15a60bd305998334c13660df13cb2827c283eb0d4d06365fbd615023501040d5bbd614c66cf53baa85e8c57f20b03047188c14d5eb17ab043585d4c15a60bd305998334c13664f64b67ac22ac13563c790ba982f4c13920b530f998aa12d1eb0a09058185be41b7a0c1306168cd0afeeb09350f8757dd618f24ba516008349c3e4e176b05f58366c1ab66a94b5bac8644e7894b7587048398c1cb617871d208373417595d75864787c349aeb2f7926da5d5d6dcea0d71073882a0455720889062d8296c2ed608eb06cd83a6c3ef664b906045b9d650120808a73ac38241cc60bcd075f831b43f4a0d8705c385dac11d60c470bfd909d650323c84be3ac7f14a8e95c7586368361c2ed60c47234a551d61a1e0d8f05c78219c152e098f243ac2a3c6e02655525e282bacab8a0afb234a95ed29f6b24190bdc9aed2af6b1f8f042994ed4e76a241935dadf36462020836b9dac93e4ed6953b58bdc893e44322088f04c6996d49b6b17a3068185c0c536565b5845582aacfd6a1753056987f4416a60a331eb48b04414a17eb584558f8c42ea60b5316085dad6106e178f235a59ad611067334a35ac87c41b1e1f0f05478dc046ac22f7905758266c2f3608fb057d8391cc16a0c250fdc831e48d2a0a0f06078223c110673350b7e582d610020809060488a74111e53351600992e415023b0106b88283c191e1f0d138c5ccd6952a7e94a99acba7c191e1f0d1bec5f4d614a2091116408861464e175358419887842ea60ecb10c25e4d615662621150888612926b0d533fea9f752a26b262110f8584d610660a330499887842ea60ad305e982a2c1b160dab051585cac172a6c15118482bf41b3a09bd05ee5f0d63e0236a906505b0d62e220d1117605d0d614c60833192485d4c177a3e78ac1ac29b41c8e0e2711ee9571414462e2906315ff561c120e6306e685f9c19ae0af7052f82dfc3efe0d3f0b9b82cd41cf2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b43b1a1826dc151e69830b8758d0e1a1e0867075b8383c131e0b8f054b9550e4c92654387658372c2f961753056982f4c10660ab306e9887c46d825e4385288344459014e4387048398c10ce604306e685f9c11ae0cf7057b8307c18be0a5f06bf82dfc2efe1f7f0fd68361c2f0e176b057582dac15f6704321818377ae0870b3533e2939d2c0870801070494e0c12c20d6106d387e9c2ece0ce7050b8345c86060ee70fd282cd44f415383bb41825e410ae0e7704bb83bbc13de0b1f0b8f8227c193e6983218182fbad3070b3506368361c2f0e176b057582dac188e0afb33e291a52ed0767033f819ea0c161e4282bd41c29b41cc61ffd0601830fccb2a0b35377e50a0ed9060d292a41835dad90709b722418267ca9070b35378a9040a89076ddd3041832e41cf2170f378a973648df960838b8782cd4e6197f0385368398c167a1f3d0fef82cd4a8196703875b8343cba057b038f9a90c34a2060aeb200685e6c3f8a7024a181cbd046d825b5cae81c2e3c131e4d03854b9ed74fd3a36c0b281c7d5c191a17d6bc81d391417fd5903ab22827fad2070a9f06468207ae2076f9517505440e3e6a2ee939d25040e59125c74bf01c20041c124203230187eb4195a57fd04445180e1c120b870bc3823ac15d6175b0bcd9f7f4d3f9420384008382413020bf1069882224195a1fad06c382e1c2ed608eb05b587c1c194e0a8105e083b04141a5dfd1590831d476c157fdbefe82d6c2eb61f5b0bb5823ac15d60b6b05cd85c1cdbfa1ff0befec34c4fdd95dfd8ffc9d7f2dbfb0d7106fa9e432ebfb08051590557f61c123839065682224180a410cb4fec85743fe149fd853182914160a68f50471507f62f0e41f4bf7ecad748c895efd84c6948b2ddfb440d058353bf653e23f84bb7ec9d24e6b956fda26e9d572cdfb74e5070451bf6122a6a7d05c79f3f2d5fb0e2b0b9585d4c17a608b304998fa7af9fb098f070787ffc18b23c610fc79a3b4152e7f750f878bd0449f2615d10f88b0444e4a0837365e9d034c5c25d6d071583134109a080f0ba982ed42eea0a7336be833a415d6659d3db287fdadafb08010536833ac2f360b7b047d82bec1c8e78ad11ee83024101255c53b3e82a0414420e95064e87d92ecfb080105368220418820e9505ae83852d4fb08a3062c9eaf41c6a51bd0fca8383c171e0a9704c78bde449f2587d21de9a1f4106d587da43e9a1f6432256bca43ec20dce77a4ba50fdc831e4141e0c0f3bde82ed4f07977bd84479649411860ac32aec85f342df279453a065cef68fba7bdd2eba8223a877b0e09071287f145dd2730d0447975d4afba6e75067d835c41ce2176b155c88902a37b0e0f05c782a5c131e76bd041b893e48d6976bd8fe495af64e922f4116089cd72f57b0835059a9a4f4c17a0e0f0f878263c171e0a972e5ec9334d97b755d16089d034beba0e2b049585d4c11a608b3053985dcc43e2799cb05ec298c171e1f0f3b9e87d8c1dae673cbb9ec2a5c1c1e473cb39ec263c8e7b24cd17bc92cf45822755ca59edd0341c5617530459887c4ea7a08370fdc831e48a79753dadae8b044974a0836a29ec303c141e66b53c1e5a4f6184a0e2516008349c2e4e1f270bb582bac17d60d9b06758356c131e0e0f05c787c3c499a2f79054b9d034b6ba2c11041b97dd4b52a6f65174f975d499720eaf3c1ec298c3ffe62e13a0685e341c560ec30ba983a8c1b560b03047182c145a8d57dd84009d5d41c1147dd861290c92f7bb0c2516008349c2e4e1f270bb582bac17d648e4beeec5e543f4a4274b6eede37417260c2516008354c1a4e17270f9385dac15d60beb06cd8356c1c6a6edcbf6ec7c04e85a6eccb76ec2e3c152e66dcbb6ec7f248dba16fcb36ec263cb5b946dd8bdc8b044fd595add862c8383cb6ba0d2105879d9b4136e0837174f8b38cdeca1f8f04479f364bae944dd97a08db02f1bb0b912d7687dc4171e0e350587826dcdeb940dd859a8c422febb084538b657d76a26a5d6cb7aed7274131e0c5928ce82a5c82ba7b5d870796d76c6ba27493c329cd7614a20d111a6658d761d8a230917a0836ac2ea6083330d65d5765e82615d076288c241b56086b0ba982f4c106609b33bf258576f0ca5baca0aec34841c1e565d2f4e89c9410a62f78ab2ede974f759665d85a09f0d28cbb7dd50fc75e976d61a0a0907049d0341c56092b0b9585d4c11a60bd30459829cc2ee6093310f8975b4f33a57a5364485c3c9b3a170904248222418b60a5b072d8356c2ed608eb057582facf86a0d9b074d8391cf15a23dd0f938390410124da532e285dc29b3b1f6106289567612827c34b2cec2824933a6f88bccec28249dda4ee524cecc9fc3df23488a8ced1a742e420a9730725fa761c1e2f40af4ec7f1418f2272507078303c10a64620a34ec2a5c1c1e7f1d076288c241b5617ab0ba982b4c19a6549cae4ec3164dc3a0d21368e91272a93b08330b859ec72893b0a97070796c74e13a0e79284e5c276c13a509db8f697472c13b5c150b879fc764e9224cd3b8e887c48e39771d845985d4c2e16301ca38ec91b4f63b7aed058a56c7646120dab0bd585d4c15a6170b0669944b4ba3b35612f765b47614c60e3d0fb183b5cabda0cfd0bef838ac2e566f150ba982f4c2e7e0b530459824cc82596e1db10e832e43f8a0e79063c8263cd43a085313925a876152e1f8f06078383cf021621d97748383c98397c1d87058274c165616fca60edd7b4131e0a972bf697fb4aa2a2f792df685c3ce61a1f8f26da8223a803b41c506e28f5e2bfdb1f0f0b879f1d4d74a4ba4abf6c2314198a094535f696fb6804a170eb5f6d5e942e1e4ded0f8796eb4bada4eed37c48c114e8194ded8fca921d2ebdb59ed2af6c298c1c7a0ed71b6c833f2b3db0a97188e930346d8171ed8fc78214c489961ed853883a141a717eed84089bbb2bddb67c50b875bbb63ff21f88a776c7fdc14b2080eab76c7e3cca1a2418a376c5c143e317aedbf3282942b5db5f6d065c82e3c18b20e3505319e3b41c7a0ed70f9b833f4d6da) (ReplayFast.packedGroup 6 0x8dd04318309c1c4e176b05758316c14f66cf2ab79deeb4114246f3a85995af2f5e7090f06c782a3c74823700b979c289418d952f3b0798b04416a6175307159a0cad9e76e7330799fdcc9dda41730419824cc2ea60bd3053985cac11d27432b079c5ef48d1a0afcbfb9c243c1b1e0a8f0ffb8e90482e60833049985d4c17a608b3053985cac11d27433040799bf4191236410b88838246c820849044487fe41a4a0e0505428e0e4141e092d2552505ce1ca20a510fb09b0d2dce72c1105a987d4c19a61753046982b4c10660e2b0bd9823cc156609733419823a49766090f06c782a3c3fee3a4135d98203ca0e634db064499bf2e0e75265057e541ce14120e090bc887d842e120849044487fe41a4a0e0505428e0e4b62a0a0eb5d9d8ecc14114bb38474828249dda63b38f8891bb47642329caed9d7acc430a41b2a6d9c39142e8a0cc511848a1a42f56086b056982f4c19a609b3160894b5283672f41160896eb2bd670ecb06e585f2c2ea60ad305e9820cc15660dd32a595aace1c8a1745066288c2450d217ab043582b4c17a60cd304d9952ce582277e4b259c7dcc11e617530469820cc3ea62c1130d6542ceb7a62648b059c5ef411c27f33bc9985d4c1d9621851924994caae670801053682a941d4a0a5f0baf85e7c81ba0d9ea999c7c34906563338b848230cda4a5d33a0228e1a41c714d338bde82384886665338628956741ca17933871582bf2b2671f110628829443ec27c3505a085d04a46617530505838ac15fa0c5506de89d74ce2a178b042282f4c19e64124a919c282411660a730fb985c2411d246eca619d9974540174338f888dc141b7a0afca219c24cc17a6172b057e5a0ce2f7a0afca419c298c11067fd2a819c382410520a2904445ff4e4f0a4d54afe9c20041b2a0995062089272afa726d1047459f4ef83a09c4a3e9c2e3cf7a75543218156f4e1d960dcb0ba982b4c10660ab310f89790afba70a63049e82e52dba72e9f116b91c94874955d385da8219c121e0d8f2d699ef741d6e098f070782e3c152e67c3246187c3adda70d9b042d85dac17d60c4706938249cbb495ad386909044cb9a623e1075b8263c171e0a973dae5734e1cc60d53073c9214cf60655530656822b49ea60aeb072d87d6c2e4e0aa720fe9f95413c61f552afe53d4e10020e09073185e6c2e0e0e2728d292a4c13c61f2705f58356c11120d310ff8837d4138225e532915554e1cc61fad06c382e1c2f0e176b047582bac18b608db069382c1c118e0ca7071394694fc067e0d35298278c3f867712b529c20041c120a6d04c18244c5d421fa33881892141b8a0b1d05fa8222415924765076085cc4ca45485384008382414da0e6328499724ce3460aeb067585c1c1c4e51a530c99464c13c609830fd68ba841b0e0b87058e85dac11d64765062d8236c194e0d310b988d6f46f8e0889329183714c24951938bbe9538ac3270e09073185df4195a4a9304f18349c3e4e176b05f587fec1ab60cb5300652a4e14da0983175087e8c163a09f5053a5724e1cc673a505b5833ac6ac2176b05758254416b60e5b0b93957f413c5509387318338c3f8608ad27898d41ce7494f13bdb19dc4e10020e0905368321c1c4e51a52c868d6743f46085d052e831d41a1a1fad0738827041b0e0b87329185dac11d60e81062d8bfe42eb6088906e287e2282270eb72d09830941cf248c336f19b04c47c26ddd34819d88ab42752133e0982a7cd2064622a909c263cebc66c133e09c354c91867412b609c2ffcf2064622ba09d678ce74a09a105b587dac19d60eeb0bb5823ac15d609eb06cd825ec1a0e0d8705a38309c17b60d3b075d82b1c3f8e0e5b041d85c9c6e0208bb0483835441b6a5222b6f1c27fcb2064622baf1d978c1aa65ac2b2f1d230c172276232cf1d998cadc608013e918e0e417e209c105759948c1c0e170706c08cac2adc7080107048398c2efa576305f8827042e92652306c09938c70720aeb0b8391d9413c654e3bab18349ac9c7177d3ab1829b4140e0c47069383a9c1b6a71a3057585c1c1c4e49252e11916947f115763adb1914342f367b6385759c68ab6c708010bbe85cc43e62652306e083b04f2c6178505648236ceac7176b0ffd8361c196a086cbcb1c398c70720aeb0f9d826ec104e0e2706ac987b4acc6098304f18a4843f59566390c38a292ccc7080107048398c2efa7fa30556833243e9271a3057585e6c3e7609bb04138389c3fe217310f989948c1ab20dc1069c8bb94130609e322d18349aff470e0905368398c2efa51a304c98324ce3460aeb04cd85e6c1c4e359d043187e8c1cba1f83157c9a68c3fe20d3104448316c8b47176b0ffd8361c454169a38400827042ee171a38bbe99592a347080107319a28c8546450d04e09948c1b02792304c18278c1a4e17270bb582bac1a0e0e0706da91b0a85470e6306cd82e6c2ed608eb05038349c160e0db504f18260c12e968a38704829b41a6217310f988222418b60e5b06ad85dac15d60beb044d825ec1a0e0c27070387c9ce2aa0db5305282c7416c97d2387049348cf3ca0888a691c34c43f5a37250ff85948e10027ef505d05e48e10020e09073183a041b02492505758396c3eb6172704449183413c57623bd11824fcb1860cbea311c3774dbb97a23b91183774a1ca650333e15c88e2fae67c2a911dd08c17e25c2305b2839d2b8470a6d05c19b2841ae974238704829b42efa450d0698822243f5a771538aa833245e6a0aad04c183ba416fa2187053a82c74bb8567c3ab7e899241d960dcb0be585d4c15a60bd3041982acc1ba67ac2aee1c38242efa09a10550820f416ca0863063187c8c3f060d592361914341a6208890fd6831b41d0a61ed0464835441b320b68a361c2fc41ce97ac39b60904b2b5875cc33dee825e410ae0b1f044f83a7c1bba4302ae61c3484121e3c1136ee9a40cca0679032c8196d72b1870ddd06469b77291874e430bc78319c8e860a3d060b8275c1bee0d1f06af87bfcaa867f02a3a1c2c3cd6857b43859a8b2241929))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x218519708282aedb70a97366d82c9411ce0b5f046f95ccc15be08532e6d98b6e18b209350fe4976cab9b7435b071b5b36e131e535b05c78219cf1b60836a26ddbb2c3e1d78db862c87f241c6a0d0f33ad5c36e11660ab30ba982b4c10660cd31608905ca9eb70a0904598d2249549675ba5ad97accd5661f8f10c29272a96b71f0f059a9bb2aa6b71f7105c79756a86b7098f2ead5f56e9d7269eaaeadd9dac2f1e09b7058796facaf4a08dd075b838d41a1e556b048a995541c120a97062c8219c9d361f090644828243f1e1f0f0429886141d9609cb06e582f2c2f961753046982b4c13a60bd3041987ecc1de608ab06398202c156617ab05798374c43e217093bf2982cc3fee1ff930cd8223c87360c8f3db282bac2f3656ed060494ccc12620c0ea1cdc298c1cc62e9f1ebf834941c0a0a8505c28283cf9b209e336928378c11c608c32e995866e1a627d81174f998c416c234daa74dc7e3c152e1f0f042983b74430a0ecb04e58372c179617cb0ba98234c15a609d305e985f4c10661fb307798282c11560c6b0bd9831cc1016094b055985eac15e61f8b06e9887c4efca60b3310d82004cdfa088f0575833ac2f3656ed06048202417a20ab1288d8323ca6660c0f072c82cc462020a810507839041d86696aa88dc282414c60d7107388860cb1160c0f05d483284f61a481b24fe82d04128208e30b84891a41c71621b850483824176a0eb506508250480360c51064787d84fdfa1709105c8366a90370af904e285d6493fa3e04a00dc28242e82094106a0831443ec21709059682bd4194608f4adf5da7ac1d6e4deb068790fac106a401ca1f5c5c3c18b20867054b91f4a9bd70e090f849b224eca20835043382a5cae1569eb87049f054fa4a68eb3f7587c24d7a17eeb87049c3aca44a7ceb060482024d9d60c7104448396c1ab60aeb05f58391cf15a1f2722d25f3ae1b3669cb37695b3ae10021731054082dac8dca176b06cd93464101168eb916b95714dba570ebb37e82bac19d6179b07239b5f4181208092ae29502c6b79676b875b85e3cdad608351b808d58415d6179b057d975ac136e2124aeb5c28d4f9196d6b84db82c3c9d72508aaab5cf044af49656b848a969aa8ad70e0906c4822c2b2d70c593de95a5ae70d2389ca4b5c7dc4413a21c93cd5585ae14c60e6304f18e0e41bc6092d10685d9ae141209c50bac839246eb97a6b86dc93d92b4d7085306ee83adc171e098f363587ffc1d1e0a8f24355b1ae3ee217b906c6831641a6a1fc90433998945d0a43f2a435c5c3c9f56092905d387c5c186e0c5937d5c34d486054fab8487831648f5557ab8761901143e0147ab841b8319c1d2e178f04338383c152e0b0f051a936ac161a09b73b05536ae1b1e6ddd0666883b489ba32ecbcd5c282419a20ad13b96526ae11c217bd2a45546ae3ffe63250fff83a3c181e0a0f0b8782b34136e583505758396c1d2e7af3059a87c3c3e2241733259983cc3e3257d30419532ae3ffe0e8f0b87974ac16a61f53066985d4c11a60ad30419838ac11e60ab304b983a5c1b1e0b0f0fc78354c159a09b72a158243c151e742b347687c3cd06608e935d9574ae5822582b074b8363c161e09b73e158f1841cc61f8f05668243c181e0a0f054787fdc1bf25835347682bac3e1e0a7b04c385e1c2e4e71f306928208c1c460e8510a18278af85709250fc782b34a856742b8487920aaa8570e5b0575910ae181e58350507560ae44d260f3309a520ae151e3a40b815cc80415fa0b9d2015c2fb42ed97fcb850487ffc106217d12bb282e342e121f010596822441a916bcb853182d4c1b562c1104719372c15fa630b05d88cf829b970bed06de9642aab97766d2dae5972e1cb60a7b0b93940ccea1969cb974e95712939709350fe4906caa3970a8d160898714f01a5ccd1d145bb2e121e56caa765c7df49b6576cb84299ad2aad9752cb05c9824941aa63c6135a582a3c11ba6554a965d0b2c104a54caa165d032c151e655504518214c11ba6b4aaa65d2dd4be960aeb04518214cd6960ceb057d8391c11ba7894a065c2a3cc1da1f8eafa5d2dd415d655550fc75dd2e131a21850be582f4c1ba62c113a165ad2e151e0d0f075b8383c161e434bbaa5832e42f7209b704879982aea970b8f04879652aca970a8d1dc88cfa49815594b862c826dcec960e9704339702c1d92098f054b9462cf3166b8abb25c348410ce098f05049712c11a20cd10568838d4cc4a79250f8b9f12e12526c0aae25c38d4b6b96c4b84008382414da0e6306368da741b0e7a0d0bb583a0418b60d2705408270417820c95048e892c4195a08ad04448278c1b120a1305ba5ae2eb81609251d2092dd418b6095b057585dac13d60afb072382fec1bf67ddd04475e62e131a498b19f48b0429317098d19f49fb72a3170c6720c55862e3f4a0ad4a0c5c38d4161e5b5d0690820dc12525a8aab45c20dc1252356104db9aa2ab51709b72e055aa2ecf8a5c0aa545c38d4ad79728b8766820daa5170b4510f8822cc1d66175304e982dcc1ae63a84aa45c7c44d5fa0afca245c3004194228a0ac45c20041c120b31049889342a1170a9737859cc2a8117176d05ee9ac541d956f0b843382e3c1c1e570b862c99c2e2e1e09dd056e8263c1a1e65430bb65cc2e10ce0c593f0558c2e14120e2b069585d4c15a608b30b999142c2e11650b84d88d9028a1717d104785e42e18b238e0ac85c2a2c1b160ecb3ee985db41b3a275d0f805f82e1a1e098f05c79340c2e1d760b869a9574c5fed660b841b820041252620b07508368418ce0e971eb05882e18ce0e973e05c95849f695c0bb53e9b772d817356133e25302e9d4a61c4ba05ce904a8170c5b072d8356c2ed60aeb05f58309c1c8e1f2721d25802e1a960b4b0ba997fce15a60b530519986b2efe7080107148e90418b63bb11f5885dac3f060981044d822c2c7e746fd36ee50fce10a60ddd12669db72dbe70b8f3af9537ceea5a69f2baf9d1bcc461217ab05698372c4c925b5cb4f9d2dd46e0149f3ab799c7ce8366) (ReplayFast.packedGroup 6 0x4117875b8343c121e5dd53ab39c79c106a08952dae9f754e42e0ec5258a88c22e42f53e7041b99f1483ce0b6b0675837ac507a0a0f258a905cc2ed60aeb05f5820cc18660e33061385c9c128e175304698274c18c671fb0459829ac1c160e0306079c5b419f24f27277654f9e1d920a4505a2887c4eace08b3075985d4c13a60b7306b99c79c106a7dd539b393b92e3cf74e7041b5479e1c6a7ce6b0f3c391cc1cd41e7b3e29fd9c19d60bc50be28389415d665cab373c2094748278ad11ee8356c71e245a4b973c29e4f15a71fb11ee50b9ed9ce0b32be73de3341be26ce78ba99d7ea99cf08253a055d39e1cf27c14aa73c20043f4a0c6d36259e8349df63f70a473d93ec11460b8f31b35839ef15a65c511ee5fd9e1cc667c5231282dac19d6283d0bb582bac10460c270b938966c13c573678f88926acd2756367875b8343cfacf0c592eb3c383c161e09b73ab3d87ec1c6a4566b2b3c3484e14945678b878219c152e4da7046283314188a47a704c79919cbb4e49ab0f889699c3e3208e92d9d97d74edf95a678fb9833cc2ea60bd30be9820cc1c56178b30038314415fa0c553d9d83282c8cf79c7075c836e41cc6080f05078303cb06a0a850575829ec2e4e3701069285fe413c6082324f951e9e926a0eb906dc8263c951608dd0f878283c181e0b3526f95769e1d720db924035369eaf8e432704c798a9c3f9255cb37fd8b04416a61f5306698374c2ea608d3056982f4c3e220e2b05c583a2c2f5617cb05ca88c2417aa0afd06ce900aac54f0a630fe49aacc939652f327939801c58220b530fa98334c2ea608d30569838ac11e609730bd58d1a411d25007204553c9e106609330ba982f4c14e6172b04748d1a481160afd05ce836f452f14327beea8263cd24e0ec50522887c41166175307159a0cc3e22693ab493dc89ceaba60070419824cc2ea60bd3053983b2c1b56172b11848d1a42eda0afd05ce85ef41b7a3f04b913c7c44beba78272d9d926acb26608e90419824cc2ea60bd30b959d0caf04f0e450ba288c2450d20bab0fd58314411a609d30470823cc1ae608e9261955f1e131e4bc6b3e3c29b417061fa504f682d74f6854bc7b2e387f24fbaa75c70407820dc86b667c5237287fdaeb8f17bd047094a2acb8f4ec73eea9e71ebd8e0d210407820dccf8a46e50ffb92c5446124d32af63c203cfab60836a763d7e1c1a422c1105909a3b416a61f53066983b4c1ba62a690ba98234c15a609d305e987ecc1de60a0b0715831ac1016096b055985eac15e617cb118498fcca28e7fc524f982d0c3f860c23071187c3c141e68330ffb9f51c15d61727177c83814c2d57d4785368298c1c8e78ad04f68380c2f06716d060782be42df236412b528238aa28f0a6d040787c3c191e68330ffb9911cf6ca088f05758391cf15a23dd070182d0cff0e0a0f1f02960d414460c0f04f6820c41bda0ba9066c5911ed60e0aeb3c5688f741c06098305c182d0c57120a0f3fc3dfd746f095f87aae582374e60e5eb33559983ccf70d47878446957eaf70f0a6d20b99c36c962a600b0419830cc14660e33049985d4c11a60ad304e982f4c16a60bb30ff9829ac2e660e0b0b958203c3fee48873b7d8283ca90e0aeb07239e2b447ba0e0305a18308ce2da09ed0422837b42f06176d060782e7415f2650b071c5521e707266fd0496822b4191245fb177c5221e191e7e0704479ac1c15d678ad11ee8380c3f06098305c18303c57127a6b3cfd8283ad60f172705539c1cae60f5e070419828cc2ea60ad305a985ccc3e1e4607059a92f1413e2370110b493a9415d60c8f07139e2b4e5f623dcbf03c223498155e0785288344467c2175305999e3348c0f1f0f347682cd4978a370110b482bac11f60e273c5688f74e5f648ad06478283c111a1fb104479e49417a23f70a403d32ac1a4251aaa803c2e74ddf5600787288294478821f6118a45bfeee51a1f110528820cc126661350ba982f4c14e61f7306d585cac11d21719118482e7415fa0bed20455d7eebfe61732aafdd2fd4f29a4c0aa2fdc38149eb579fb8fd89c5b4f24a08453fe55c7ee14da478d0731587ee146a098f043382a5cb2d56efb92109da929df7098122b55dbee1c460a8511ee82bac14f617870b938f674cdf972fb853690e9418460d2704f685dac193a0d87064a85fd410d964fbba3d83484136e0e0f0fc78214c1d6e0b8f04c79bdecbef57f7b862c959eabef70d0f2c3d5bdee122a0c5905878219c152e567b373d8343c9cf61fc90f8782cd4869635611b8088614ee96088f057583b2c2f961fa5057d85c1c2ea60bd3041982ccc1ba66c4b28e58323abcf708332f215b9ee2f724e7b841b9bc543e1d567b849a8343ceaba218507658372c2f961753056982f4c10660ab306e9904b2d8f7755d2de988612e8f709b7075b9a1ec1a1e1f8f2c3dd95ac2e1d687b848a9c76cfc7653bb05928239c14ae0aef05af8237c179e5733056f87e64126a08533a9a9e4d443e268baa9ddc282414c60c590fc78214cc3760b790fbc833bc123e1f1f061b95e94430a09cb0469823cc8ed961bb84c79caec1a0209173dd28861411ba0ecb32aa85d4c13ce17d30419824d4891572bb868782e3c152e080f041b95e9411ba65550f879fdd4ea6a793510f8982cca17568bbb0599f4d4bada50bb866e8861413960dcb046982b4c18e608f304b9823a4fa1a5932bd9dc5d0417a95b3b8531829cc1ce6097306b985d4c11a60ad304e9838ac11e60dcb0fd582bf4e056391cbc9dc291443e2693b865983acc11a609d30479835cc5f417e3b8fb887e3c10a617b90433831643f92623b05928295c15de0b5f046f98b6cae65623baced8343c14c663f3046e83374caaa5fdb069e83b5c145e173f049a8ef242e560bd332599c36c12666bb2afedc2e3c430a0ecb04e585d4c11a608330599838ac16160b8b3ced828041b2e0d571742824d4151a0be50f889b05418a20c55057e5e76ec5b61f0eacedc33bc123e1f1f30ed5c76e12320e0f3b6d5876e2f721fc931f9932b4ddb7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7eaeb8d7c282419a20ad124b59d832fd5f1f8f04e6820dc3f927756bb57d4cbc5ef20e9736578363c18ce62af0fbf8377ca55f0acd32e758abeb95e582f0bc79e73ab95f0b0d3d175b2bed15e0ee70fef830fc1bbe0a3f32e79ccbc90d568af8fc79ecbcee5e6f2f05bf87dfc2e6e0ecd32e75bcbec85e0b0d35175dcbe1c2e0b170bd383b34bf9d7b2fb9978319c2f1e0d8f32e75ccbe161a5a2ea997c214c198a0ec51184836ac17561753046982ccc17161f8f074b9d8bc1dce662f058683534561208cd04ef83b7cd6ea4a0d0f805d8be159a0c673317d60bc885e5676bd17d272cd45d5a2f8bdc9b0bad45f722f291787e3ae45f50e51584548becad6486b277e83b34aa1a4db4b617d7bf41746200519ce8c612c85f0d8f2817510be16fe1f7f32e7560be3ffe0e1f0b8f8327cc05d502f8bc797f3ac05f0857073b83bbccb9d5fcf874b831641c1e0a630fff9cf3c1ada0b6d05b18345c9b9e0afeb9e7c3adc18ce086706878263c152e65cf1bfe5373e152e0b8f04339973e151e45cf84879e73eacee6a8f041a85c3c166a474f065c82314188a68cf0fc785ee4177209b92d6787c3cb19e600ead67d5434125264fb16008349c2e4e1f270bb582bac17d60d9b06758356ccf8a6a95167185cbab19f7535345d5a33e1aa6674f0fb8824a491ce7dd52e5e9be5c93561f112d9d9699c5f41674fa947820da8e9f454f04518354ca69e1f7137fb953daa69f08370494839e491ce7d970f879be5c93561f1131cb9fe5a8a9f1f8f30a783b24125208370f879e7dca9ed614fbfc79e76c106e0a630f879b1ec1a4263f310c283b2c13960dcb0ba98234c15a60a0b06358202c156617ab10f89c89cc01e080f38ed87ee418f20a0f06079a3d493fa08e33e1a8230c80897f8f86128b0041a4e17270f9385dac15d60beb06cd833ac1ab679db31c79aa2c106d638f90c283b2c13960dcb0be587c3c106e1753046982b4c17a66c7b2f769aa541812080923ee8282c18d6080b055985eac1ba630a306078323c141e49fd2bd55aa3ec51e1f710b8794a3edfee41f6b147d7754991e170f226d9f12c106d4c8fa8078228c2e1e08372487832e43f720c7905078303c14120a63049a9103cc81e63f310c283b2c13960dcb0be585d4c11a60ad305e9820cc14160c6b06398202c156617ab06e9887c493fa77e51c808271411c60af931995243e126a610f06909fdeac21f35612a0782374430a0ecb06e585d4c15a608330559887c4c16650bb04079803cedb62c01069385dac1b360cfb060497f4c1011540fbe059aa2ac81f0d21363d5103ef26a75350482887c4e3ee50bb2b455403e4e4a69f6b007d3bb42f7a08e13ae39fccadfef090f04c782e3c151e56770fe49f7dcf3ee1f0f059a9bb2cd3ee0d210bdc92cdafbef0cb93cfb87c3c166a6ecb069092cdc1c6a6ffabcfbc24d4bb6662a6b4fbc7e3c1aa653d6b8fbc33e4138a6edb33e9507dea9ee0cb90fa282314198a0db9075c85ee4161e0b8f05478243c3f1e0d5329eb820d4166a74f72eb393bb4a5e61f0eba7bd50ac748154f7858782e3c121e667704c782a3c18b256773abb83b24124a08251d208396c1ab60aeb05f58391c3e4e43770fc790b5ce5ce78ad11ee99714f36d4377845198b6cceb61f0f041a9532aeaef1fc924bb8228cc5b6675b0f87820d4dd9549778fc78354cd1da0e350f8794bcc9dda4ec7043c829e4cead567784299d4daccef0d21213b85e641c4a1fc50fe482a3c131e4b3729db509de131e0c59054787f24c76e092504128e90418b6095b0bb5827ac17f60dfb29db8228c10a662db0f8782cd4ed96774b10c28223c2f2a0ecb071a9862c2ea60b611bc454edeb32e1f8eb1dbd2cdc3f1e753706a99f59c10f20a7905078303c936e79b7841a82cd4ceae1f0ea4dbd46dc126a6756a8dbc7c3c6e024bc51ab082bacab8a0c9b057d85c1ca9ce088f0418838d410020a6d21739479cf24a088d055882ec413620c8f27ca836043e02366917608325416a60cd3057c85f942ea60ad304f6820cc3f660ef3050582acc1bda0a5104e282ea42fb2766aa59bc214cc5b61f0f059a9652c430a0ecb0ba9838d4bcf5753785c9839142e8a0cc5076288c2450d20dab0bd587eac2ea60ad304e987f4c16660b7306698372c1ae61f8f06c785e3cb06e5237391bc38d4ab955237b0fd89c94106e0b0f0b8794f5c125208352dae91974eace5f5d2772560de3efa264905879b554afae2725041b824a48cba756737cb9c89cc00d57d7850493b2cd5662c1107288294415c20a8920ca54f5e18ce42d731b38219c1c1e0eb734eb82a5c8bae71e70b875175e1a6a098f0687965aad3af1f710fe49fb5c152e098f06879dd5afdaf170f10b482a5c131e5ad7069096f1415d61787397956b5e95ae0aeb34f952b5eaaaa599706dc83ae4885542d78764824a474824b7506ad82bac17d61f27070783adc10ce0d0f054b8263c106e77570b879959ce14a61e738e29665aeeaf0d3504509b7caceaf0a090607820dc141e098f054b87f24ab966ab32f599c36cecae175305a982ecc58224173300590b9cf4d60e3304e98382cdcae09c53fe582be469a27924b72bc3414160a6bcabb2bc282414c6083306d98282c18d6417316088334c15a617ab2c2b821141a0a0b0538b685c2411c617e30fb085f441311585785048298c720209c5047182be4ad4a1708bfcbd8fcc9e4e5932b7cbd3bb4eb8e08e12699839142e8a0cc511848a1a4962a0c5106889f0d2c72f0ec524d59e4eafb2f0d21063387ffcc64a37fd208b87dc41d6e090f2ccbc7f24c62e0d0f071a9725c74824b7506ad82bac17d60e47071388f74f15a1f272ae299b9c874a71fb04478323c181e088d04189479ab92f48e710b49945c3e1e69f325e282bacab8a08fb071388f74f15a67c7397d922b4111e0c8f0507822343f6232a930e29e3342e6617530569828cca6aa6ffb277658c5e106a0b350f8a82254b22e48e7068787c3cca2f6ab33153983cc9dd95917a6739dfcc1a1e1f0f064791e1c111d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x98f330f82454152e0d0f290f828d4ce15661f854b82c3c2e1e0d0f2957963bc83de1f8ea90fc319cc83e08d104d38325ce83e73ef04ab5d07e122a72372c775907e1d6e0a6d073187ffc97de0ced07718305c13ae0cff37f79cfbc3fbd6fef848a97dbccfde0acd23f759fbef7de47efacf7837faf7df0d53071a9572cfba94befa9f78dff2e7df0d352cb554fbe152e65ef04339b7bc1a6a7bd2b6f7dd9bcacde4f6f2cf785ffacbdf0b0d043395dbcb3df0d0f32b58363c2e1e0e972c77907be2f720a8f04c783adc6ffa08670bc79d9bca9de0dcb056982acc43226f6f2a779dd2c1d9617cb100285d4c17a664ef18c2553be430a6f6eb277c20cc16660dd328e5563be18ce0e970bc78363c1a1e37fd05879ca2ccb9d5f6f849a911badedf17b9393753dbe2f1e0b0f295755dbeb2de09153cb79adbc11a26faab5b7c28243ffe546f066882b4410ae08d7056b8275c17ae71af24b59b77412521f16bcb7c3804b0dd596f843382a5c136e566f0bc783a5c161e0d8f0fff87e3ca55e0e8ebb37c2c3ccb9d566f8fff82f7c1b3e1fdf06ef8255c187e646eb937c214ccad637fd2a3785e3c161e45cf04a69952c191d546fac3785c3ac8df486f22e7511be7a822f413b57561be1a6a08672cb5521be161a75af05b387e5c123e0def32b582a7c1a6a0d4d046682734103e1fef061b8e964114221490b858222c2ea60ad305a9828cc835a790abad7c31642e1e656b34d78205c1a6a55ecb4d7dc6bc10ce) (ReplayFast.packedGroup 0 0x70783164136e0d8f0bc783a5c6ffa0c67075b82e3c10ce))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 2 ||| neg 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| neg 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| neg 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110)) (b1 : f 1 = true) (b2 : f 2 = false) (b8 : f 8 = true) (b20 : f 20 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b55 : f 55 = false) (b56 : f 56 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b110 : f 110 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 17, 40, 65, 79, 90, 99, 110, 113, 168, 193, 206, 220] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| neg 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 4 ||| 2 ^ 17 ||| 2 ^ 40 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 220).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h220 : (2 ^ 220 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h4, h17, h40, h65, h79, h90, h99, h110, h113, h168, h193, h206, h220]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek

end Packed33Bank.L0Data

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
theorem Packed33Bank.L0Proof : Packed33Bank.R0.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L0Data.link m sz extraU0 extraU1)
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b2 : CertH5.Sinz.extAssign p w 2 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b1 b2 b8 b20 b32 b39 b45 b49 b55 b56 b84 b96 b103 b110


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3b181b1a058d0cc604c687a360e8c1a8d0ffe82a3072370246004683c340e181ffa1b0d82c301ff4061a1d0c0d0de050c190d0086878303834341b05060106870341818081b8203000343fea0ff407f586ff06fd417ea0bfc1df5f04fa00fa87bd41de80dea03fd86bd02bd405ea1cf40cf5c09e831ea08f5007a07ba81dd60b7403750eba877f015d7865d037f412ea01741e75073ac0ce814ea0275063a023ae08741fb507da81ed02ed603b41db506da816d066d7e09b401b50f5a83ad01ad4356b055a065a812d41168016b87cd017f41e6a07341d350cfec1a68326a09350f1a04fef071a031a807f40468386a0c35810d020d4006a1fd40fd5c0fa837aa0bd501ea0eeac1ba80baa19d504ea00eaf87b503b540daa0ad402d50e6ac19a831aa1efd046a077ee00d406fd0faa86bf03d5607541b5505aa87550355782bf0655412aa01541e55072ac0ca814aa02fd012a0e2ae0c540455002a873f033f61f940f9503ca813f06e57f05ca0c7e80e543b281b2a19958265023f4032a0e940695c352801fa0a950fbe07be87256077c04950dbe82250025787c503c540e2a0b7c0b15018ac06f83afa0d7d02be0cbee097c017d0f3e839f019f61a7c0a7d013e871f031f7c08f810fa007d0fde07de81ef61bbc0bbd0e8a834506457048a0f0a838540c28342b01de050a808543828182bc0828102a00150ede06de86f960be403e50ef28379017970cf202de866f413c803cb077204de806f43d781d7bf0372035e86af435c815ca02e5873902af419ca04e418e5c11c801ca1f6507b203b286d960b6403650eb283590159786590259402ca1e640e65015ec0cc834ca0a650e5e0132e1c640c6502328219001961fa40fa503d286e902e97c07483b4a0da502d20cd28269601a41ea5075281a906a970552065e80a943948194b02520452802943e481e4bc0e48364a0b2501920e9283496052404bd0c928249004970f120312868941448044b0e120c5e830941178084bfc1048004a00bd0fe207e281f161f3c0f3d0de282f100f170ee206e2817143388138a01c587b103b140d8a073c1ac5e1b3c0b3d056280b107314198b02620c628231401883e8b83d101d14368a0b440345875101514328a09440145f019e0f22839140c88348a0a458711074f4188a0d3c0445c1088008a1f8507c203c286e160b8403850ec28361014f7816106614130a01841e850742c0d08350a0a8501420e42e0c8404850442802107c16193c093d009e81c106c17e0b0403050f1e838f034140c7b0d1e051e808f40a08320b8241004143c0a0e0406050d02c1408040a1c050e1e0602f02020402830f400083ff20ff981fe06fe417f2043c083dc00783bf20df902fc0feec1fb833f209f900fc0f7cf83be01be435f20af802f903eec39f037ba0bdd067c01eee04f81ddd06ee81770677618f808f9007c87de03de781de06de416f209dc01dd0ebcc1af00af2197904bc00bce0e7806790f6e869e029e60edc06dd0d6e809e071e7f056e063c811e410f000f21fb983ee01ee405ba1bb80bb9c39b819ba03b9026e0c6e8237601b800dd0fae87ae03d7781d703ae40d721ab802b90e5cc1970097208b9005c0f9ce0f3807390d9c82ce00ce61d380d39029c864e024e7c02703c720e39031c0d1c86d760a3802390e1c830e02d77021c041c800e43fb006bb07ec03ec86f6417b007b3c3ab83bb20d5d02ae02ec8676609d8195d076c81b606b67056c016c8736419b012bb00ae0f2e8397409b031b3f046c006c87d641eb00cba075986970297404ba1b580b59c06b01ab205590cac04ac805661e580e59032c86960717783170296408ba0258085d0e2cc18b008b20859002c0fcce0f9807990dcc82e600e661d980d9902cc866602667c03303d320e99002e0fce83e761a98079d054c80a607267064c024c8226401301e33038c0d8c82c6406303a33c1a300a321919048c008c878661b9c0b9d01ce8767018670d0c050c8086438301833020c040c836740b380033fe199c1fe907f481fa06fa417d301f40ef4817a413d003d387ba03ba435d20ae8099d0174c39d019d204e90c740474f00740fb483da40ed036d20b6980da075a41ad205681969c12d0033a1e9d00b40f34c1cd034d20a6901340e34f831a011a410d20e9c00690fd4c1f500f521ba905d401d4e069c1da906d486a702a74335304d40f5483aa40538393bc1938093a089d0d54055480aa61ca80ca9004e87c703c77038e0d8e82c7406383a3b02540454802a43e501a3bf0794039486ca40a3816520329874a034a40a5219280929c0250323a1e2907140314868a60a28091d008e808a070a7830a010a410521e1c00290fe4c1f900f921bc905e401e4e1dc80dc902e486720272601c806c90d6480b207327c1c38199204c9030e0c648232600c81f4907a481d206d2705a401a4875241a900a930ca400a4879241c900c93c349014921a1d0124050e871260c4804490424801207e27010e0e0e8307437101713020e040e80e243b101b13f8007016243fda1988098907f6c03103d120e89034403f6e1c880c89024486fb0222401130f84078482fb40e103613c07d8161203090e840684814261dec19090484837b017b70cf604f68782403d81c130f760d0483bb414100413e1c080c0902048202000243fe30df805f881bb435d815db80fc00bb439da0cec04ed863b023b401da1f6c0f6de1df00df102f8867c027c403e30f78077881db40de035e382bc00bc439e20cf004f1863c023c436da0b6c00f1f87dc00db41ee207701b7105b8c06e03ae21d6d06b606b8e056c05710cb8865b025b412e300b80f38839c40ce034e3c14e004e21c7106380438801c61fb00fb100b6879b01ec70736033686ec4176007630ed80d36836c40b603363e09b001b10f5883ac01ac435630536055880ac439601963812c022c401621f300f3181cc06cc4166203301d31e0d3005310c98824c004c43c6307180318868c4146004db871b008c438620c300431820c000c43fa20fd007d1fe1bd003d10ee883740174433a3063604e8807443da01da381b406b4415a202d01cd10668c09a031a2046d04680068f0fa807a881d4410d800da1fad83eb01eb416a21bac0351c3aa0175a0d5102a80ca8c12a002a21e51072801d6f876b036b40b5a19ac09ad00d6c0ca034a20a5101280f56e0eac04510428801407e460f9007910dc882e400e4781ab06ab4155a1d900d9102c8c3320132201910f480748e06901a91054880ab072b602901c910648832b012b7e08ac00ad0448802407c441e230d88058880c443a203e5b8144064441e5a072c1b2d0596c06583a5a0d2d04880088f02960f088384432580c221a118284008443822092c0c11c0820102200110ff00096c1fc00fc21be105f001f0f878b0178413c21ee00ee10370c1c5835c20ae101700e70e0ce0062d0270868b0638608e00a2d007087d803d8781d806d8416c2022c1c2d0616c085806c21d6104160016e0d6005610fe683f306586096001610f3081f303987f0de605e680f340cc034c20a618098071843b9a0c600461c10c000c21fa107d003d086e860dcc05cd05d080e8067378273076841b4205a019a104d0c0340039a1ea107500350e1aa00aa1015087280328604a008a10f6683b300287c3e401e4207210d90059080c8606cc0d2102908648024870d660090878841c400c430d100110870841598059bc184008421ccd041006668133618cc08cd0066877007d3706e007a681d343380369b04e005a68070406983983f0ea602608630411801a9a00c187d003d040a9a0740194dc1298168205410ca000a68250601401e4107208190079378090039343882064c0c410220c349810820a4d012607c0e0b8003810ec08360016061980098100c087a003a07c0d0035021c4d05400626811361c800c8102408220002070f80078081c041098360305800180874041a000a03c00983202090100800fc683e361e00078d0dc68380018070d000500808043800180305c601c68100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc131f64ccd442f052ec984e58346c2dca1e0d06094ab26105632c98ad98206c17053cc9840985cf41a360ab305754e3263c5a28c9840089a042ab6095b0ec085b842ca217db061d8296c16b608e706938b1826a93165b0f2d878ea72930a5b0f2d8591c168e2d509f24c9a043d1a155b0ee34992612b61d809d24c7cc464912a4986318204a649308b1063148926192a15c10ace85dc42ad638498559823ca50931ec10f4c4c126148a09830bf58306c15661db30f7987b2c6e620d2491c4c7c4c3ca617051ac4c304c13d20d1b055987c2a631317090bd28b58419752e898fa18264a6d13083505da49a2616621e089d44c556c12b52a898af8827cc1a161e09066885ea2691315f1062282b143c121e8905a9482263e2608130609834f4114609990f458262c15661eb3157882a6c5c6125098f89832cc13660ab30ad98346c55e2169b18984982645620b709d04cacc4796232099b9885dc24413099304518574a5813240904c14d02615660c9a9204c7c4c2fd6081b0559856cc1936171b04c98228c10253bf184a48566257e30b5d046e8c7c45fa23ef104408570415aa29d104154c7c6196621f185598abc27de32af1055987bcc6e6239d10bb84abc62fd609829978c7acc153522f18af8856742ad60b6b0fb582acc2b6617b304798272c2f9615f305d98dcc45fa217710fb889ac47d612d7185228e5c26ae31d99055187da272e315990f458262c15661eb30bf58346c3ad62dd09d38c304c16ba159c9938c7c4c16ba0b4310388264a68e315e10bed8594270e309e10b844a1c657620c129838c328c2ba5207185228260c2b3217eb055987a2a776317eb1ed84aec62e3615b3040d8f6c63eea0b8296d8c7bcc2be60ab30ad985fac1a360b6b16e84fac63c122eb18698822026d631fe904f449ac615a208810b728570415a922b19b188f2c63e2608f3067985bcc156615b30bd98326c1036089b14984dcc62be217c905e48782256631f130f7982fcc156617b30bf58346c1336293184c18c4c610260c1304518b8c614a609929b18c23cc4ea216f31ce885ecc16ba089b06094b0c62be21f130b4487a241a4a0a4504c982d0c65c12fd18450822026fa30cb305d982acc2f6617eb068d87dac5ba30c130ace8974616ba09829ce8c33cc53a315b3040d8260a43a30b4304c94fb462b660b6a9768c349419e615b30b654eb46156615b3064d8206c47813cd18b0e85f7451a134d1906882cba49a30af30ed9830aa51a3083d06694c346196608809068c29f43b5d3f518522834925ea3156b0ace4dd46181a088c93a8c56741566156a95a8c260c66a321e10b8d48d462d46159c9ea8c5d0c18252d51841a85ed26aa30ac30b6882c3272a32151058d4a5461a36315185598592a42a31eb30f554f946112608831a904d94618760b5b06938287254a308011ec889a04143a155b0f138349c12b6173b0f2d82d6c3b760c3b0624857443b0216a1042888e4614421ef09ec8c200446c21f5910c885a842b42319197088760243231df11c4889504183a1ef10b138349c14b60b5b065d830ec2e120cc904284e24610021df11a8885c2419760abb052d8796c2fb60d3b05ed821443de20a2106484d4463be209c90b64821443de2083b1f08c556c2e752e1184ad8d8462ab626809308c5874117a1f3d06194c84610020c1d0b138349c14b60b5b043d830ec3b9220118fe0829427fc30cbb17f0c296c6fc31627050e49f863be215c90bd28cf863d0e0a1d0fad82c9a5bc308b30ed74d7862daa25e1840d856cc105529e18ace8c78613fa178290f0c56cc10353ee1841a87ed25dc32b810b844db862f7e15e10ab74eb862ab62ae1854385e9265c31efd05a948b863be208930bed830ec14b60b5b065d8239c1a4e1709042985bb41839276184f48566276c31f4504294ad86143a24a10bda48d866ac20a1c9eb0c20cc10a52d61852d8221a6ac329610ef8495862ab609269cb0c5bb410a529618b138349c164e0a5b05ad87d6c19760c3b0f4385c2418a21ec90bd24b18644020a1c9a30c5874114e17670f2e8c1861a2608bd0b894fe86116608010b0e828742c4e1e2704938296c3cb6155b0b938571c2ece17130689822f43cba1e650eb2822324d4315f5050e4ea862be209890ac482d4a45431f65055a4f2863e263c411b6085e0a494339c105a34e2863d66098b0f4c4c28616d615b30b4d4fc863d0a0bd1062487fb473821dba9590c2e94440217ed1e90c239c5a430a5b0b134d4862ea609029290c7c4c19662e2113604c4863e261ef31a608b8861566177d1440498862c3a1edd05ee85c4a64430a450f4c4888678820b8318e08571415361e9b0f59876cc13160c8b13c04bf063b960bcb055987acc2fd60a9b11e0cf10463813dc18ad88b706118a1dc89ae0cd0042be125c18b1a87f5273831e5b0f134a7063cb60a0698e0c7c4c2b060b830bbe8db063c6609929360c7c4c196609b30559856cc2fd6169b17a04d3063e261ef305f982acc2f6617eb04cd8bd06788209930f1982e0a76830be9044c4ad062be2162f0f0448d063be20c290b1485c226a830cbb0b84495061a76173b052d8556c11ce09271100830726c8308230f2e499062be21f1305048264a64831e330f7e85e0a7883163305c14b1063de209f105d88e1063fa21d809420c5fac156615aa9020c22542f1a08c10b6a4de063d661fea93c0c27a43d313b818b088220257030a5b065d4ce062b3a238184408f6063ed617b305d94d60615660d1b04094e60614b6155b062d85cec7d031d8105d887bc26d0309fd0ace49a0615ce22011a404aa061002095b0b9d876043b621ef09a40c249c143924818559824aa71030a5b062d4a2062fd615829840c34142ef20d249f80c200412b6173b0f78827c43b6233018be88760246030a450ecc4f40617fa17050f0c4d4062e120d110ec04e4063be216bb05dd82a1c15ce22010bd285d142e121ee10ee8831224403300104494f0063f220b990b8c4d00611021e0904d9856cc2be53001859987ccc10a5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25158659826cc156615b30479857cc64112e158ac58592c19b21db89d0acbd943bad2a15845b87d642ddd22158eb585dac3ed61eb30ed985ecc3c960b8b05d98220419b21f310edc49f9645ca17c915f2c55ac45ca23e5855982b4456092de58ee687f343f7d25e58b568287273cb1e7d04be8797263cb0c230f2e48796135a17d104f84bb9614b615ba9b72c32cc450a08809d72c7dd4165d2ae58bb885cc4738922e58af8855ac16d60ab30ad9823cc2be63a649872c7dac2b3920e58ace8f6045fa12f658fac820ba6ecb1f130ab582dac156615b30bf585a6c78823cb91e50495963e26177d0ec14a5962f4a08870b438296c16b62f85061d8594274cb1e091b9885cc42ee122658ba485e3278cb16d5123282254470124658f6a85b5411ca1f150ace4819618fa1fbd0ace4be96101608c89bd2c20d418e927a594128d0242f952ba58f2e8ce964c220b1291d2cd0a43de53da5862483384494935a58b0e8224c3cc6156318d2c214c3cba0ae70aad8229a6d4b15ed0ff649a9611260c5b04ad8296c2ab609e705738bc62694b080d05a64929611060c4905f0857d2614b2ac513404829614220bc09f92c34c42ee12f258bba824da6e4b155b057349c9611262681050e8556c2c4e3461052d87f0c11ce08529c92c583c3ba209f11e128a70416752e2584d685ab43e1d26258f458326c460209929912c556c15ce08529e12c20042c3a0ca90f5482ce2704b15dd05a04a0963e2616331b604809615660b9a9fe2c23d42ffa17651f1449f1671f208529de2c77c42e120abb0f2d82f6c19212dc5856887dc26b8b1ed5126887dc2738b08b11ae04a7162e2a088098e2c5c0c14b121c58b8485c4414a12ec58af6820726d8b09e10bda49b164d0215d51562c556c188d32c58b4385e92458b0893065d826ec14b61f5b04438589c3dce17a5060e85a146e8b0ced042949d163be209ad1ff08fe1413e21ef10ee88c6126a8b1f75068a8f114170529459b2285e9475f20a790fe18344a6c8b08930b42834e410a632458f318344a448b0bd304294f1162fd60ab3051582cac708b1fd50f3a4a1162b6630458b8d8204a408b09f11fc2cf8444d012f858400877c418b60cbb15c2c760419c2170891c2c20042cb60a070ec08290418820b3894c2c230c2b39318584d885c22430b15b3041587d525d0b34290bc14da162f420b2e9342c7ab4155a093e9542c34ec14b61e069142c7c4c3d16156b0ace823f4710b28490acc4a2163e26177d04c1482162ee23a4904404bc16113617b30b7949c16156617ca9d82cd7842f052b05847987dc2660b0801047382b9c14b6155b0bed8256c2ca231058b7087602420b15f11bbc8271451f228050580829842cc20b571e02cb0a415660d1b111449016143a3d2104294a0166e621ef30af982fcc156615b30bd985fac1a360b6b04cd8204c182625d10f898260c2efa0a5304c98228c5df3092f0ace4dbe6183a0aed0b844ebe63be2089306a282d142e12085304dd87d6c3dcd38f9852d8239a51f317290f9482c5c6e6238a104f94dde666f216010b8e832747e313379913c8e9e472f23479048e87c7466b139798af8829842cc20b570600883a47e322b5110444e9e63e26177d044b8d1e244f31e01058e82274423134798af888ac42ee21f711b9c833441512168910748cd644a12088104e0857042d823cc904518b2e47d720ab30f458eae413313eb98f898346c18260a5319744eae63e261f0b064d827a479730bfd04c94b2e655e20983055987fac3d161eb304cc8342c2f5235389b9cc7c4c65b23239109c8dc64609209931a8c8a5626a731f0b04f48e4e63c320983189ccde042d15213991c48b02463e237a90440498e62b3a09831a14855aa64731f131c948df641aa61fe91b5887c2c15660b4b068d822143fb20c129becc57c43e263719116c82acc3de61f0b0f45855ac17361e0904f485674188a094906a482ff43b320993069e8574a65b328d911ac48b663e260ccb068d8349418260a4517184a3667ab20ab3068d8304c16ba33591284882242d82088099accf16447d1235990f88f5662be21ef30f4587824188a3bf094acc304c1a360b1b0b8d82acc3d6615b30f798766c2d96348906924f1663e2616010f008f6642efa169304c185fac10360ab30ad98786c19e6171b0bb88e92410253d998ace88ac42ad61d6b0bb882acc3d6609c1045887cc42d820d1b04c58246c46022a48914cc7c4c18260d1b058d82acc3d660c9b0ecd8826616a609929f8cc763c42312f1986698214a6e3315f1064d8266c156617b3066582fcc75d12d198622878226a331f130ba18794c3e8629e904e8484662be21f1319f482c0414c2166105ab85fc42b3a22b116b8855ac16d61f710559856cc16e60d1b0b4d8304c132617430fa18274267d3092f11f4c7c4c11020cb31be882acc2efa2af094f4c57c416e61773055987acc3de60acb1d74c7824188a0d249974c23cc14361f710568833443b8524e98f728a6a271d3252104404a3a611be1ef5051b483a63c3a091d068e82c742e3a2fc91b188df442ee21f711fd4857c4180208b10f988dea42d12246906098346c1636171b055987acc2b660c9b0ecd85b2c5861246985a182d745d52304915d48204a7f53089704404bea62db209789bd4c30041a6231289dd4cd02413252ba98f898264c18c60a9b0f598246a6b5316c70ee38dd4273530c0d06464a6a63d1a3e4904e38ae0446812ea98b8d856cc103625d09d54c304c2dba0b1b0f59823aa7953161d0f728ac8417da162704938296c2ab60bc70b938311c199a1e5d045e82752665315f10f8983024188a1e111ab88264a72530b5d0afe8d622625315f116d8878227c531ed51714c97842f0536298f59834aa4c531fff04e8859b41a0a0b529114c822472e13c2998508264a58531e8b0acc4d0a6156617ea9214c346c11360ab30bd987bcc2de639c897e4c57c42e021e5104a8828243bee1ff713044f72615661ef31b984d72656623cb11ce4cdcc43ee129c9846e85d744393) (ReplayFast.packedGroup 6 0x1f70937ec350c49fa0813068d82acc1966164b1a7ecf2f43f7124fd8f898268c3d460aa31e368dcc460fa0993052985d0c1686159d0ab587dac156617b3047985fac17660881110a85d043e621ec50bb885e0c3e4208af069782e3c3e5e0b750eeb85dd47192172e983ec57c419360a9b0b4d87a6c15661eb30ad9876cc11e60ccb0bf58262c3c9609b305b58322c7caa159d0f0482d741186333d165e87b143b723cbd8f9882202597b17830692822bc3e5e0b7504dc878b457e21d71059785dd411a224e90b974ccf62be20bc5056285a24160a17830fb8827a4115e1fcf069782e3c16ea1f2117e88cbb46ca21e990eeb885b4105d343d85298260a487b1f13066c8562c3b160b8b0559856cc3b660d1b0b4d85dac1826081312ee8264c154629dc92eec2d0c43ba29dd851787be4185d21dd8f518bbe27dbb15f117b68dcc45eba15d904ec8241418261e09068d8226c156617b30ac585bcc15b20b310eb84bd762be22c9d174e82a8c49da0845040982acc1636171b0f8d832cc2c961eb30ad9876cc10f21f8b0b65859cc18560b310f98832c41a4a1e091a2682d642eb20cd10f90824e4158608810fd28219418ca0d4f0f6f8577c146e1d6f0fd782a843c5a1f5505ba8b9b27d3b36511ec64ba761a3e0ad90ac582e2c15661db3068d85dac4a592c9d8f8989c7415b2158b0ec582acc2b660d1b0b4d8ba241825271d8af887c4c49da0ab30b25855ac193609930fa18304c1636171b0f8d8226c3d6615b30ed985ecc2ee61f8b05358766c2d96081b0b39830ac2de60939066885b443c121f8505988c20410f217710f518fbb410ca0c650f0082a843eaa08f50b41898a27ddb159d0f7e8eaa445322629049a87a0a65db1e2d0696824fa79db0893047387f9c691924ed84798346c1826081305ec87ae43ae12f6d8f8987bcc2be60bf30559856cc2f660d1b0ec58266c18260813056c87d0c5c19216d9a408ea247b192e6d9a40828742ab60d2704ad82d6c18763d8c9e36c7c4c2be60bf30ad985ecc16d6099b1036c87442b393fad868d82c6c15661eb30ab587e2c2b3a0cc3051c4f6b62be20813068d82c6c11360ab30f5985ecc19661ef30ab582bac3f1616f3051c830e419860cd10ace8782411020d310b9e82b042ee13f2d8af887c4c3da616d30692824143c120881069885dc43e8208c89296c304c10260cc3045185672425b084505518d6045219362d8af882d0c3dfa0c131d5488a64163629c9049a821b43d121eb312148572c5fa20ce497e6c330c3d46159c93e6c31243f220c3112c64cf362fd60d1b06098350c19a616fd04c14e7362be21ef30b258f9543c113ecd844982a1c15ce230d0bd24eb363ff60d070b6c879e2459b0853046285e92599b2ee104434d336549a1ef29266c5fac170538cd9e8687c4a519b1f1306a98794c43913f4d8f8987b4c6e9b081313a6ccd4417053b4d8f2c831643d7a170291a6c23cc5d921f7096a6c2fcc3c11354d8ef88ff842e12174513f08b4d2429b2e4d04004f9362ffa3c4c9726c29442ca20b1118824e93619362a4d9a1482e0a649b08bd0f2e489367aea0c9a9e26c5e0c62720a189a26c57c41a3624290559833445e29204d8f898264c19360a9b055987acc199608cb0f22834927b1b080105288d7544b1b0b110ec04e6362e8a17110bd28a4d414a13e8d8f8987bcc17e60ab30bd98346c13360c13040985d0c4919348d86198214a491b0ca304c94e23611260d3b0b9d8296c2ab6087b047382a1c3b9217a50b7688c36130a08529e86c5fac1a36178305298304a721b1dbb06244a4363e26164b064d82ee45c1b0aa304c94d836112615851d06cdd143fd92a0d8f898268c696a0d1b05598592c1936395505dc4a03611a21dd1062782be455e92ff58fa285e926feb08010b968b8443b0233f58ae88811247eb081d050e85cb42bd935f58ef8820ec2d7621c494fac200412b6173b0ec085f4419e136f58fa18b5d479ea0c12957ac2b0c18261e391e7ac2c6c3d661f8a9a7ac200412420a2104ac4a3d610021df10528859441622171115c249dd610020a510b288288418821d809ebac2acc2f152d75857c87d0c1a0a0a389cbac57842ca12975840087bc413e21eb119804b9d62b921df1056487bc454eb173b193ac556c44eb09270ff64f1d660ea0b82963ac2b0c3c7216390fae8781417513075840d8ded42b660ca318224ded63e2617eb040d82acc2b660c9b0b8d8f544132535b585ad82fea4b6b0ba9049c4e6d619660bb3055985ecc2f9617eb0fb587d542f06175d0ace4cad61a2a38b51ed84f2d61a363ad10b8d4d2d611f209a304094e2d6430a081a945ac20d410e930b59310882d62e4634609f9ac78dc2b9a0b369b9ac77c44d02155b0b9d87bc42d920ac9169ac30742f4a0b270fad87a1a526b168705ad830ea426b1daf057c830ba5c6b161d0bea8c8d43dba1e5c951ac5b24183932358b0e85754197a17d4961ac9b5410013435849f87b341a7d383592848df42506b1df1047387b9c14b61f5b0add826ec2e121de10ae88312247ab2fe1062d4f75611260833040e4d75615c2165092eac20043d5a09f10f788307412820c7104a6857524dab0c410f2085c6255ab08d90fe74cb563be20c5b04ad8296c2ab617db0b5d859443dc21708906ac336417713f55846c8775a5eab15f10f8987fe42ebe093306924cd56196209a30bb88bc14102535558bd98226a4aab16cd04574e556108a099294aac311c2ab6092712f24f95616621f850edc4d95611021f3104b84e9562d362824952ac78f42ed132558f5985c2a44ab26c104404f156156615b30bf585a6c70ab282505c14a1564d120970982ac20043be2161d0449832a43d52160f04d68e4942e120cbb055d826ec14b61e5b0fad834ec180e16270f1d87b9c3de21739060e831c43f8637449e4ac32cc5c2a3495846082202492b088105508a25619660ab30639482561a4a0b050f044bc563de61e089b8ac26b43c1d27158fac82364175d2b158f9882cc4110235c1065985f2447c9))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f75048285dbc3c121f6d050e8574c1a5a0ca306774dc6e2be20ac50422859146e55331b8ac28334a4637170f0b078343c52d61f0f17f582acc749626eb0b8d856cc103609830b7e857f413fa090f044785784683716510bed87f6c14b61e5b0b2382d1c51692feb8bf58346c17060c1306a182b0c191e08ad0bba89a04111e155b0f728a3242d8e1dc704468b1ac4d8926eb8b0e855ac2b3a0a3d12048b024170616fd0bba8223c6ad6155b04ad8229c429a1e5d0bed87f6c13ca336b852d8796c2c8e0b471b444d5ae107635f51cb5c27842ca1296b93358c5ae77620ab30ab58567448123db09335c330c50e13a6b91588e0d44756246b1a358783a58d7099506064d1ae176e2b2a9235c57c43e260a610b308f2ac15660d1b06098330c4112159d16b88f0a247570d050fa18304c1a360b1b0b8d82acc3d6615b30f798562c3f1616cb11258225c51561e0e9155c5eb416a53cab8f8987a2c19360993052285662515715f11b98834942f0a0c451b95c2b643c120cd10b1c4acae3e2621051c158787419862db106098dcc41a36171b0559856cc193616cb040d8264c13060a451c948349472e209050f088c4a270573f4b04098e92c15660c730665877ac2fd60b8304c187c4c2eea1ffd0f028e32c13260a9b0b4d8266c3d6615b30bd985cac16d60bf30ace8dcc4127a37191e898334411821d709c65c291411460d2516d88dcc27e971f13068d82c6c2e360ab30f59856cc3de60c9b05f585b2c1036373104c982e0c13060a450bba834943c0a1ffc9d25c7c4c2ad60c9b10114892e2be21e5106a8858e268970c131e7a858e270970c3b05284a12e6ca216509825c5c6c2b661e0b0b658962a6f1715fd04fe8db8277170a5b0b138207267171727052d87a9a7b1726250f894b62e110209e91c424962e2be21f130fff820143fe20c090fe48bd526d1715f10f898301415b12a8b8fa1824e2651717f50fc648a2e3ffe0d3504b64b22e64c6092f1c454922e6ca2214c9c45cfbcc18260d1b058d85c6c11360ab30f59856cc2f660cb30f798562c3f16081b0b798982c16ae1df70f8e8a2146e620b591f294982e47e6200b1c058f02c112e2c0a9e05c2d6473c52c0b9cf18d1e4198208809c05c57c43ca209510eb84802e2f8a3bf31ee9859dc3df20c769df9c2b646e620a391b7948fce176e35f30ab48fea26be729f305ac858947ca529f3844b8dcc46ae63e529f79c350c6aa63cf29b79c265c3df21e969d79cc88c3e252af38f89855ac1936206c9e79ceecc112e29dd05db85abc56e637310f7982acc1a360813069e82a8c78d92b739539834f42b720aa312b98d5ce2cd223e892b9c7c4c77260b4305ae8264c7de20a9b066087acc2e1617689539c7c4c10260d1b0b8d82acc2b660cb30ac58592c1936081b066c88c4c108a343d04c94eece3e261f43066185abc62c62dd310998f4cc1a7a240916048f2c417060813068d82c6c2e361f1b1cf182acc3d6615b30ed9825a419360beb0b65859cc13260a450692878143fb21ffd0fb8823d415413d338ace875ac3d66170b05b487da419823c589099c27142f8a3dd31fe982acc1a360813069e856743ad60b6b0f59856cc2e1615f30fb4830046e613fd38af887bcc1616373105308598418022c290eb44f74e6ea615f096e9c57c43e263c6304c98211415460813068d82c6c2e360ab30f59856cc3de6156b0b4582fac2d96081b0ace8b02417062d5306928ed4c6ea71e5106a8830e276a715f11b98831842cc20c191ac14b54e3c0a35829aa9c2d642c4a1ec505e282edc2d5e22529f29c346c11360ab30bd982c2c2de626e30bb44894e53261f4305a18225c53ba3b9304098346c15660cb30ab5856744f27156904404ee4e1a7a15b90ace855ac3ad60ab30f59823cc2e16289294c9cc44c112e29dd0f898824c13260c9b054d82acc3d6608f3068d85c2c10260d3d0adc8a24e2ed20cc10bb84824e15460813068d82acc1966158b0b258336446273cbd0bdc4f44e2be208810550829843cc21f750f3a4c44e3e260ac318b18c04c132633e305518204c113617b30b798e04c2d720bd90eb84e04e187208d115f14c04e15363c630f598e78c2e160813069e82da257c72ae319f1ce78c1026252d069e875ac64aa0b689cf1c346c11360ab30bd982c2c2de61d691371c3304138217709571c57c415460813068d8feb415661569059e832cc2c960b2b044085ee414c21e61052b832c43cea16570fba85dd416ea1e2d0fcb893a418ad31638f8985e2c3f160ab30f59855ac19360b1b10114c98e176e08971fd14f18e1936169b0559856cc1a360b6b06098bf3410253fa38b578d80c4106092f0f898da8c6e621ef30af982fcc5eda0ab30ad985ecc6dea0d1b05b58266c404536a38af887c4c42460c13068d82c6c11360ab30f5985ecc19661ef304058562c19361f8b0b7982b646dea0a3904c982b14120a1e090440834c42ee21f410fb68232242471f1306a182b0c3e860cc31fe182b646447158b0ec582e2c156615b30ed98346c2d36176b1011c94b413253fc38af887c4c75860813068d8226c156617b30f798326c173616f304c98f6b4158a09050fec8574c3c120d490eb84eb0e62860ca30451856742ad60b6b0fb582acc2b6617b3047985e2c3bd617eb0af982ecc1a5e0b8f0f97822bc3c5a2583061c82f143c0a2d8304c14c50e3e260993064d85a6c13360ab30ad985ecc11e6178b0ef585fac13660b6b05f9856741a5e0b8f0f9785a8c115e1e2d12c1830e4178a2af10f028b60e170635838bba87ff24b0708010af88234419a208810f0485d041a62177117e88775c165e1ef517088d2043b02155b05f28771c3d1930839690832ea41071f13065c824bc7dba36f510968a83413260c9b04cd82acc2f660d1b05f98304c1026373106a187a8c60f93603921e8a774125e26fd06098346c11360ab30bd9832cc3de6164b0ab58326c739a16f31b988cff4158a1f0514864cff62be21f131a7e87a8c1546159d04c987bf46c5a22990f6287a24792a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f7f0fba8b13c429e0a511aea89d3c10a628cf0bd289ddc110d28cf8ef88224c3d9208330b848ee2c1975274f8ef88239c3dce0a5b0fad8221c137617a50f6485c22729f089311cb8ed84446d214f8ef88224c2fb60c3b052d82d6c197608e70b4388b342e112c4f84498564c771e17bf0bb2834547fae09ef05ac8d3444f1f3777195a4ee3e2bc216030b2885f6c3fb63fd7052d8796c2ef60afb1da04c63e3be2268110228dcd42ab61709196a85cec19761ef11e47c296c2fb627749a47c5a943b5e35f7059689a0446ae2e110aad858ec2e7616c70fe38d83c6a1e170f04068b03a6a1f08010ef88811447ee1f890b40821bc190a1e309b07c200415021f8f0b0787a14190a1e3110224b03e1002089311fb8243c130a1e85042988b842cc60ced05288d7543e9a0a210ec048fde408a3df78f788d9444ee935f78400877c43c1e09ad13408cf8446ae20450aad87e242c76093b0b9d85d9c3de2365105288594419920a210620831c4528a1e3097bbcee046a89377793d287d524eef0a5b1dbbc316c1976350099bbcbf446e6208d50bb285fd4110208b10fc685dc43ef21fa29f3bc5ff42eca3fc50bc18206c2b660a73041587d5415820ca09a3bce934132524778f8985fac10360ab30ad98326c2e36099306098204c3e8635b7064287ebc736e0a6e9adbc2fbc183e39b78b518abca536f2eb705df876fc6f6a0b82975bc5d942ffa37371e9b85e0c16fe081b068a88612596f175f042f82e7c12661f75068a85d942ffa2e290faa4dcde3e261f83042182ffc3fc609331f644f4de126637b50bc14d4de16521f2905e787d3c2f1e1f750499829f47c9936378af88786414320c610af44c8de4e9a0c12911bce6342f4a29650b4382c4416b6384a941bc589c71022afa901bc796c2cb53fd784c28e63465aa2afb1ec685f6c14b6082717624f75e4d02155b04ad8e75a4baf3fe10b844e75e171e245694ebc77c4143a162706938296c16b60cbb061d829442ca217111c384f35e1002161d04418229416662201067388e5c3cb60aa90b54831742bf61fa718e24cd5e738215e691abcbf8411cd3d578f87822b4191d355785b6823224aaf0cb1043c4e55e3e860c130bf1821f413460ad905d48b5d24caf2f9706098204c19862350912bcae5c1a7d3c5793408556c12b62457957d8287270af0aa3059885f8c3ae20bd90bdc4be5e10fa17bd0ace49e5e44022e6c9dcbce02c136d2b979976822b43f7d2397847382b9c3dce0a5b0aad87d6c2fb6095b04dd8a3d27d2f1f131d358bf1c19260c53068287d0c18260d1b058d85c6c11360ab30f59856cc2f660cb30f7987c2c3e96156b04b985a2c3f1615cb0f558766c2d96081b0b798892c6c2e1dfd0bba85e0a6c2f15f10ef88b39c1a1e16970fb7857a46e6236fb06928bf44170a176f197382ebc2bc216510bed830ec14b60b5b065d8239c2d0e22010bd287a142e1222e10524834b43c121e4506778334455cf0cb10eb84cb9e17fa16191d508238259cf161d0f8982e0c13061f750b7e82ff412a61efd0ace828f4624e25670b878583c3e1e090f1d138223a4acf3731069282e14594e206719d38880411ce0ae70f738296c2ab61f5b0bed8256c1376165118bd8a3d42bc21f8e9033c20042c3a1e6504b28337c13be08ad13624ce9e2c3a08831d538d5ac494e155b0bce85d3c159e0c4704d3855f43dca08ad0bea4ea9e119e1e3f063787afc115a2e6c9653c5b4415ca0b0c9253cd5ac2ab6095b10a685f6c3fb60c3b052d8796c16b616470b8382d1c2d0e08350bd2821d42bc209e10ec24c49e2c3a171705cb87e5c18ae0a971d13cd5ac2bc2155b0b288229c2fb61fdb0f2e8296c3cb609e50b2382d1c7dc12fc79d798c58c7cf624fb1100857c43e26397b0bba87dd4510e0ab3065987bcc10160c9b05cd8e92c13260b1b0b8d87c6c11361eb30ad9876cc2f661ff30f55829ac17d616cb040d859cc2de609830b7e8e21c6f0e171705cb85fc4122e1f97062b88a2c6ad6155b04ad885342fb61fdb061d8296c3cb60b5b0b2382d1c1a4e0835050e82ed4115a0b651aa88295a6f0f15f1118d8dcc4630e1ffd06618dc6c1a4a09050f0487db47e5a15d298c3c57c43ffe1e050692821146e361645056c82b0c3c120a6d066882e2410320c389c43ce41c2be128878af8831cc11e60ccb0ef585fac1a36098306098204c19861ffd0f028225c5c0e39078f2882544140209b7055082dc25c0f15f10f8988c6c4bf60993054d85a6c3d36099b1e3187acc2b661db30bd985cac16d61e2b05f9856743faa3731049e83494409a1f4905a4875d24bf71f13129687b4c16d60d250ad9857cc6e6136fb8bb88bac468993afb8f2d8579a55f7162706938296c16b60cbb061d8a3d249f71df1047382b9c3dce0a5b0aad87d6c2fb6095b04dd829442ca217110b848278462f617751cbdca9344e9a3a4a98bdc233c2dbe28f49f3dc343c2d2e087705b78213c57761f3311008b4ec11ce16e705618330c14b60b5b04778351c128e083519cd8f16c13052bbb97ed8b4ec1a860ac30661823bc69760ab30bf582e0c3eea17750bb787dbc115a1ee513408a3244d8a155b04ca8d6a269771f130449855ac1936159d04c98902415a60b83042987dd411ce176f052d822b46fc12d3b8f898224c18260d1b0b8d82acc2b661ef3064d85b2c1036373104c982b4c6e36085305c18349411ce17750f028296c3ede3fdb9a3882eba5fb71f13102d8589c3c4e0d27052d8796c16b6164705a38579c187608350b288dd6c18260d1b0b8d82acc2b661ef3064d85b2c1036373104c98dc6c17060d250bba878143ede15e105d74dd6e3e260ac30661823bc64b6159d0ab582dac156615b306658346c2be6169b04098dcc413261ed319e6858141a49325b92048b02478b70b830b7e87dd42eea176f0fb78c16e3dca0bb4902dcf66c15860cc3047782874115a316b0bb74ce6e2fd6240913a84f66e2be21f1306098346c2e360ab30ad987bcc19360b9b0b658206c6e6209931b8d82e0c1a4a) (ReplayFast.packedGroup 6 0x67a10be7877fc2ffe1eb7293095984504a17831d8285fac162a2750ab30c326c2d360ab30ad985f2c16d616d53930c2c542b395261ac308a0941936169b0559856cc2f9609b30f6a85b543eca5fa10bdf561862f063b051f1485fac3eca0ab30bdf832ccbf4316f5044085d04112a38c90fbf59e86126617831d8285fac15660cb314e25ce862dfa51a126d0824cc84025da18bae906843da94da18eff87adcb342159d0ab58f15416d559a184fe8de2c2f7e16f51a0d5468683420b150b6a506862f96082b0559856cc1936081b1c2a55a86b40243810be7877fc2ffe1eb72b908a09419360a9b0b4d82acc3d6615b30be585fac2e5609b305b58bf442b1e0aad1f9785bd42f7e77210ace82c542b061f550b1a8bbfaee4309fd0ac155c863e265021271085e0c2fd6081b0559856cc19660b2b0ab582bac1936082b17e88264c2b1e0aad1f9785bd42f7e712136e085672e2431f13058a822043e820cc10aba9b8862da6173ca710d3084170617eb040d82acc2b660cb304158bf442b1e0aad1f9785bd42f7e0b1512ff87d52984364210bdf827f4840164218b7a8a9341966156b17e8856742bfa349ea810c7c4c19264dc127e087bf441ca7380a7e0c5e0c2fd6081b0559856cc1966156b04158bf442b3a158f05568fcbc2dea17bf36e0c7d949a014dc18af887874170617eb0ff58206c18360ab30f59856cc3b660cb30f7987c2c3d16158b0b2587d2c165608ab0ad5879ac15d61e1b0bb987fcc1a16168b0fc58586c3b36082b0f658bf442fea158f05569ce047e5e16f50bdf82c54110208c10fa0833042aea173d35a082b143e0a0d050f048b85416da0862b5a0db104162a15f10faa8220411821f41066085cf49c8208630bc68e7fc16da1e35051a878247a02161905a985ea42bd208390ecc8271417114e41b92087664792a1db90af48d8dc2c321dd90b9a82d4ae48315f10fc285e143c1215e90bb085862d8831fff1a4f85bd42f7e0b150faa82204175239ff0fa083304146a15750b9e82d4c2b8667810bd195c043f0a08ecb3c0c57c415b27f01061c8349411121ed0b9c0c2ff43bfa5c011a4f50e063e2609333580878744a123f3f06498a334719a0ab30f7987c2c3d161f4b0595879ac2be21f1305c187fac10360c1b0f59856cc3b660d0b0b458572c1056171b0f658204c1826093d0b51834f43d460a530fa187d542dca08810bd487d04ae027f011e808d8dc2ec22d18bf80c57c413d209990f2287d242ae957018af887ffc1a4a15750f24823b2d603420114e498c0416ba3236b180c5e0c63e2081b0ad9820ac9a031f553a80c2b04110155018af887ffc3b121e6cbc80c7c4c132638cd0559855ac55e6159d06098cd4464815e01864d85a6c156615b30bf58346c16d63a710bc156806184a0a250ee293004d80152019a408f8443de142018ace8a9342ad55c018b7a85efad8032ac93a005300680022fd0ba00c81fc2f9e1dff0bff87adc2b1e0aad1fff87d54158208812000ca93419653fff862a8f1fc4dfe25ff0b7285efc139616f5146482acc2e8230d092ffc58d473ff0b830bf582acc19660b2b177fc22043e821e74937fc5e0c2fd61feb055987acc19661ef30595855ac15d61e1b064d87fcc2b96161b0ecd822042b3a16e50fa0833042e7a15f10f89879d42aea1e35051a85b4c13260b530ae185de42fb2086305c482db43c113c7f8f0e87d94736a17bf044085bd42e8228c8903fc933415660cb3051582cac2ad60aeb064d8220415821f41066087d5417061feb0f598572c3b363abf0fb28e1124d7f08c90f044eafe3e26159d0b7285cf43dc608a304c9877f416a60a350f3a4c2fe3c1e16f90ed74fcfe48120b82979fc7604176236a4939fc326c2d360ab30ad985fac16d629e0969fc7fb46a7f1df10b0e8220c2dda09c91f66877a476992e3f973a877c26c7f08f90409498fe3cb20a590b1087c42647f08010b0e8220c3b021e5d0b6c82df47fbe0cc50574855e27fbf0ce90b90821643b7927df840085874151a0c8d041e8e77c1892164104da8585273bf08930fa982a141a4521df8ef88a37c4bad2edf8455856ac651526df8ef88759c4ebe2ee0996fc5874112617130689822f43c860bd304714a37e1002095b0b9d87bc413e21eb11c2049d7e3be217670fb38556c3eb60927045d830742d921ef09cafc20043be2161d044989a042ab6163b0b9d82dec2cce1767185a87bc413e21eb10b64826c419921e31060e879042c4e1e27052d8796c2ef609fb047382bec10a61f1905f48fa7c533f0d130589827742e453e9f84498298c3ba61ee904ac4ea7e11c60d12954fc77c42f1209f1050e8b27e4ac2173a9a4fcc27c493f1daf0bfc8783a513f176512d74c27e2c3a0893128f8dfbc2c861e4304c785ffc116609ad1a408344c6a3f155b0bb34947e3be2161d052e859743bfe1e8f0459826b46902155b04ad85cec3de209f113ba8d2bc2fb60c3b052d82d6c19760d27151a85c226fdf1df11e378f5bc4bde170f0b1f8277c1166336f18b7497be69de08b311008563c12fe08e7057382ab414b6155b102285f6c1a76095b13ba87bc269df20ef0ac7825fc155a3f2e9877c5cec47ed20ef99b789a042ab6095b0b9d88fdc3c1d2b6f8f2d8e43266df0cad04d68323a7adf1df10be782b3c2c1e08b305568c5be4d0220450aad82f442e7636511ff087bc414a2226f866485c2278df080105068d23c6b5e0a810f4085f3c2c1e08b304d689a04408a155b1a57858ec3c62373513a28c1526b5f39af0f07496be1a2a278e9cd7c77c4715e163f0459826b44d0233e110228556c2f4a173b0f7882b244bae34af8ef885e24509538af9597855bc116609ad1f97c9a04408a155b04ad85cec7bed2b2f8400877c4645e2201047382b9c3dce0a5b0aad87d6c2fb6095b04dd829442ca235d50f708d402645f1df104498b73c12121ee10b2885f6c18760a5b05ad8209c11ce1687069385e94479e159311fa48f3e11263dd504294b73e10021df104498c63c135a172d0baf82ffc2bfe)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1305c185fac15661ef3064d82e6c3c12590904c95492617064c091dd485faaf8931df10fc487a1413e21de9069d8296c2ef54449847c82be4e2623f010bf7521261126092705738e5843fd940499f9f90802ff1316270ff657e2610021db104908596419895789840085874112609f10f78857443ba20bd10ec0828744d021db10b138556c14b6093b0b3385d9c8c220cbb04fd87c1c16266d090f9e9a8242b260cc4bf44c2004951226810aad858ec2e764c8904f891024190221df0f1852a263be21f89102254a26f212173b0b3385d9c13e246f10689532261002161d04498256c2e7616670bb3918443b0209f10689876743ea678d0bf84d24c43dea1eb6b784c77c4b612155b0b9d87bc4159216c9318456c263be20a87049385e942b921fecb184c5e943d0e1f5b059387fb2da13161d22848344c3b3a1722b284ca9d413e14509a3089e4262ab65ad0ac84c5914f41169098eb385d9c3ece0a5b0aad87d6c18b60cbb04138249c1176560984f887bc4c8a236a4bd04c7db42ba55a098f6188aaad413080104f887bc4c8a268d12e04828842cb15c0984008248418e14c0985c18574c404a17eab204c21b416a544098ef8827c41a720d130eb38296ca0130c5b065d8a5d42e117ff18f9195c44749a1eaf36785dfc63be21ef1069d8296c19760ac705e385c24101a0aed0fa658fc614b61e5b3ef8c589c184e36a4b6f8c20043be20887064382a1c14b61e5b0aad8316c19760a670b9d85d9c13e21ef106899e3443b021eb10b84877448de30bd10b915ebc62e7616670bb38aa0489a209f0a978c7bc41a760a5b0bfd8781c5f516cf1ad98822942d4a15af3c78593c613e250710f785e3c64d820caf0400858743ffe5b71055487aa43b9e08b3110085f3c19ce58910f2d8293c120e1e78adb8c77c43e2640712168822cc440208e7057387b9c14b6155b0fad834ec19f6095b04dd827c43de208d13228941c4d0e21f7f054f97a4484a217a304c985efc2b3a156b055985e2c2fd617830b7e8294c1aa60bfd0ab7951c4123e4c7194ba877442e1154718bbc824e413520c990af087adad0e35891210085a8c3e3d50718ef898944550140718fff936c4155e08b3110087ab4155a1ded056b85afc12fe4201049e906843eaa08810bb285d043d6e33050bdf536c63e260ce32c4890804127a16a3045182e0c834209930bf582acc145664b1110087ab42e5a0aad0ef68239c19ce0ae7069f8595c3e3e1fbf052d8796c2ab66f611bda85f6c120e095b05fe942c2c9631fff06ab875fc3e5a092d0b9f98cc418fd50b1909a9dcc410021db104d887604506a1fcebb98c20043af229f50b10829443bad5b318ad79b4c4195e1fff219882abac66373610b6a50cc63d5a09ad30e882cbada630caf05c79e4c2ea631e090fc28c202ca631ef11542855e2f26341d121689f8c484014931b0e885afae2636fe1058f544c6112661318ac98da9282632d21060e5f8c6147a4e310f51876ba9c6361d10ed7820043e2608930b518228c13260c5339e8900c4a0621ef1069d8296c18b60ac705e38239c10a608af35e8833b43b021f4d0fe882032a06308af0bd8828ba8063089304f8834ec2e760a5b0aad8239c124e08530457833b43fd96bd1867682654199973d184008224c163e0d3f0bd887bc41a760a5b0f0382e1c178e08e70429833b4168a0ccd0ebc82c84172961d18fca9bf8283a34f513e689934484020a3d0bd19194482a21ef13228822bab5a3089305438249c15ce17a51eb087fb285a31fff05575f3462d76155b37a89184299a317d106175d34613e264510f7859346bea209f0a268c344cf1a31fd10be885c8ad1a308010ef885c2418e215d10f1d880dc3b015f51a0a89bd46147a4200a7a8d0804147a46110aad820ec2d76092723289054413e21ef10400877c43ffe45510ec085744d722170904d88227a8aa308010ef8828843d621db10b8487f5c2f121f90a0a8c58741a7608bb052d87d6c2e4e1f6735085994615da1feca328c587418b6175b052d87d6c3ace0aa735085894613626490a128c7c4cbd2217a304c9856743bfa2e850ab55914610021df105d89d242b0a308010ef88224cd7221d810f5882ec42e125f918fc487fb42f4a77918419857b2af2308bb3ec887d6c3cfa1f6705895ae463be209f10f78857442e1216c90ff65f6462c3a0d3b045d8296c3eb617270fb38797412fa0b12acc8c587418b6175b052d87d6c3ace0aa71cf282c4abd231da321005ba463dea2680a748c2bd472e976918bb3918443cfa0b12a348c20043be208e7057387b9c14b6155b0fad834ec12b609bb04f887bc4e9231d810ad8992462ba21708a248c2ac43f0a2e14ac48c7a8c840168918ef88316c12b60a5b0aad834ec2d765f1184f887bc417a215b10b8455c4616f217f904fc877e484020b830bf58206c156615b3064d85c6c3b5e1f130f518228c18262e890af7514462d460ca33ef05644617621d80b488c77c4112616bb053d82a1c124e0ae7042987d1419da3dc10bd28d8342e1146118b0e8229c2ece6a118f2e82c4c13ba0d12a908c797414b61726a108c7b94143a162719b58789a98230a2304188344c13e21f670fad822eab0230c790b6287ee290230a5b069d5c04615a60992a808c5e0c7c52081b0650856cc14e56fe18f1792f829fc317831e9b8206c2b66171b0409824f487023b04a5f0c225c1a5e4de0a9f0c77f4132563e18559828ac3fa97de1af009e402bbc341a1136097b829bc31f13277085df43efa15ff0ac1824cc2fd6081b0559856cc1966082b377097b86538a16d4b770dd40473fd4ee1b2b0876bc12666f612c7097384162a41a105c187d542fd60ab31cff828ac4b815ce1a0d089b04170617eb0559855ac2b3a175d268056386bb4268e1b87092386834216d4b870d8384192a2254b070c56743ed617b305d98a712dec37d610bc185fac10360ab30ad9828ac105667a10f979cd86ea021f550bb287f5473fd7d618659826cc156615b30bf58e9542f056561850695a84e742) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb590bac983e6a2f25959044991de42b26425905319b7c45fea082ea3bcd6de4f6b17b7999fa9d162b6f35179316c8775c100271790fe7820bcb2f21d81062d8256c14b6155b0b3d8e40418d25948acbcc200417620a2129ec5c5e63dc21fcea8bcc574413e20b3b0f2d876ec3bae0ce106245d9e6100253b906408574413e20d3b059d85cec11760a5b0f2d8556c3eb608270b938239c3b7615e704638249c3ece3f85283c921e6112615932d68541e62c3a08930429831245f0a77b933dc87972ef730bc313108334acf73513123dcc258caf2224a4addcc58742ac60b13055e855e2a77308933a2c82dd4b2b259b90ac99096414c652890ee8916e613e279090b9d566e6f6b262d904988763c112e09af3b5c8aa042f62155b051394b62ed737fd9341c8314c2d5e0bb7355c56ae63ada4c08b55cc58bca5714ab98b1c915642f7152b984009ace410ca0c650b3299ce412c60bb10ec08316cb3226891052d8237c3dbe0d3b0eb387d5413e243390fe5823441a861eb30f5583432ce737ad904f88234417a245d8b59cdf0e43f2a69093e9c935a4ebb14339983085872fa7308010ef88224c12c60bb10689876042f861753062d8256c3e5e0a5b0aad834ec2cf60cfb04c38351c3c8e09f1063487854106a1789064c831d43f9e3e770b97548e63b021fed16908316af87369090597879f416261f232724550e610021d813aec8258cb3220b2eb41cc224c9e32085305e88239c902209f0bfecc224c3ba209f1069d82cec14b61e5b0bfd8239c140e1ed9042987f0c3e7153d98fc885f6c18760a5b05ad8209c1a4e36a4baecc20043b02354906385176610ca0c650b3287b7c2bbe7669046f879f4d2120b130b8987c8c1a861f8d0686856ac156616aabd6cc34ec2e760a5b0aad8209ca5b309271b5258b66100208930f78834ec2e7608bb052d8556c3eb60c5b056382f1c104e08e7049387d9c3b0208530ff6857b412c66759068985f0c1019675984b18765411997b598b0e879742e4e1f27045382a9c14b61e5b0aad87d6c1a761627061385aec2eb65608a2accc5442f157959938287d52b2b3161d0ece90964a6320bc33f2c9a4241a257e59b64c8988419a626a504f38579c3bce0a5b0f2d8556c19761e67059d993c4f93209f0a12cc224c2b2645090be982f4cc611745984008587411262a9f19f088f542f4a1d811fc2827c43de21dd105e8828843b620bb11340828742ab616270f13825ec114e16670ab38296c3cb6177b04fd87c1c15f645990ece918442fa608e2a2ccc587411261e5d1a30831a4416a1753064c8564c3bd25f890b5e95e229d3308010eb385d9c3ece0a5b0aad87d6c18b6083b045d8760447221f90a14cd94c419897c998f789914411c56c9984008759c3ece0a5b0fad8316c3cce08bb0ec087bc417621db10471582663cfa0b130ede8759c14b616a6a78cc587411260853298c8239c15ce1d9d052d8556c18ce20b4a98cc20041126085304738339c15ce0a5b0f2d8556c1a76096704ad8aa048c221ef12c888238aa23316510f9b584662c820914a08cc2f0c12fa1712af0cc26f43ba96e198559856cc1936081b18e0598663ffe6fa904f8834ec1676173b052d8796c2ab617270edd8281c2b8e15e737f482094155e3f8505ba858bc135e1d8f280c5c0663b2a1720a80cc24bc176e61d13ff4c775c3dea0b2eb7f4c763cd6d267e9216855fa62f320be8b3f4cfe1416ea53e90bac831243f9e1ee10eeb54fa6ebd208650632829942d3e1fdf041f915a2ebd31f1322f487e0c646d45e9a574857c43e261ff905028797c18925ad12f749e3a4173d5ee993a68304c1a8656690669877bc117209a9058c8f9342f5d4ae9be74877dcc3a21f3f3748822daf9d30c492d6882d8418a6404914e4903a491d278e98ada8334c1a863236a474c33dcc3a21e3f3748824da81d31fff04fe85e0c3fd61eb313a6834ac14d60c130b5a8230c3cd96b698fff8283c2ebe0bff04ff828fc7f0a0b753ab49fc229ad31741112a5d5a62eb2156f263487ada8ad36e69056f8312416c241690bfe87ebc3dc20a36a0b4c5e0c156a36290ff55b9a619ea4e69846f9d9a683421f54ab34c58741a860ac306618334c3f3e16fd0f4685e0c79a217eb0f2e82acc147a2f50a634c7b84189174698f89855ac19360b9b110485672b0d31f4306619012290d30c1304098330cffe160698fff823d42b7e396b0f9b5bea63be208d10ae88774417a217892168876bc915278a9057c94aa4cb5260a90432859943dbe4da985618304c72a20d0cb2d4c7c4c3ffe1f8306218290c15261e7f060982c6c2e361eb30ad987e2c3d560a6b040d858e41a1a090d05e2825b4126a0b350bc154aa63e26177d053f82b0c1826171b0ad98206c3d060b751a57822daf1531e1f0b0f82fbcc15148a98594822a4501a0cceb054d8b243bae34af0b7a87bd4b6520825057c877bc18ee6fe10bf756ca6dd924fc938e485d643d8a0bc50617934a418260ac30f97534a62be20d1b058d85c6c3e360ab30f59856cc3b660cb30f798562c1656156b05758326c17360d0b0fc58206c2ce60c2b0ace87a0cc4520d51163a82bdac45315f10f89920a43f2e093f0f1f8782415861dfd0b1c8264c15b21da33d04520a63e260b150b6a8f44c17520c0115459c48413254fc9b0e485d64178a6dc9040f85fbc3fde08c30472827f418263aa9058d876a43d660d0ab6e4c330c18260b1b0b8d87acc2b661f8b040d824e43eba1e82b8e4c2edcffe2374cb0e4dfb2419863236bf64c207c11863236b764c57c43e261ff9060287e7c3bde0ac31a2556b26dfc2093f069f878fc60ea31e0b164c200416ea23d5050e89a04695e1d810b138789c2ab61741052d8796c114e164705a390d242c3a2f25041a915242fae0875057c85f743cba0a3d0ace855ac15660d1b060982b0c1a6d4349909a85f5c19860c13068d82acc176e0cb31fd4515265aa22f24bca4cd2bc3d6d5949841d85bec150e1f910b8c85e642f4941498b6e824e419d61db30625539262be2) (ReplayFast.packedGroup 6 0x76d538ea82f4413e22045069d82cec14b61e5b0563876ec2b0e15c70533830344fbd71d5bf6a87dfc1a7e17cd0fdf5fb569daa16bf0b66825fa9dab15cd1a1a5db56feaa7cd53f2a8217c2efe42d52a6a82dd47f0a09f11a5782cda85ab0b5937aa5f3562ebe0bff286a9535416b27754aa6ad13543dea6854a26accf84143a17a50b138296c11ce4754a86ac2dd47f0a794904f85fd5617a27c5504f85bd5619de6755059b5dd5613de1eb733aac7bd478ad47558400877c4f8aa09f10f78857443ba20bd10bc491154bcaa75d905109e5543b5d555585ea857542bba0914bcaadf9543f7e1f1f060f82b0c11f27a5506299ef12fcab1ecd0f975795611262a8105a28556c10a60a270493944c2f4ab08930429820cc3fda0d2705ad830ec3f226854be2ac34ec2e760a5b0aad8209c124e51312d68511562bfe0b7f0f66829fad0ab0d370f5b87b34166d505584c698114caca6d1505d885ec4dd2a51950bd290b44b32a15d104f882cec2e761e5b0aad876ec2b8e09272e8a8200418921fed0b20835342c9a0c8d354a56656bd8a7e6529d2526562f566e190fd554656150e4ec50aad9fa562ba2173b04f85ba563e8e08c7052d8556c18b60cbb0b9d9914413e16a959bfa833d4962a089304418214ca74a15d104f8834ec1676173b0f9d8296c3cb6155b05ad85fec3b760ba705338579c124e0a470f6c831243fda1de111c282534878a0d0305918334a962b08930ac997b142ba245b8a18acd1dc3e257d158fa182d4aba2b3da51fc25b45611061ef1069d82cec2e761f3b052d8796c2ab60b5b062d82b6c3bb6157b0bbd827ec2ff61e070f8382b1c178e17a70f33876ec140e15870ae38299c2bce0a8704638249c148e17a505c290b447f0a0b753372921e4a74a15d1062482f8419c215f50400858741126085329d2832042ba21f110624859043bc20a410ef496794119a43c50eea820343cba1e8d055e87cf4124616590b6c90a62b3cb161d044187a543cba17033b72833142dd215790b6c8788c117176e584a287ba42cb166e5840085874112608830f9185f4c10a60c530ff6855b4149a1e4d24728574418920be10670859042bea1dd521e28c93291cb08010ec0903943f2a4964a072c5874aaca59c528e29971496ca1e5d0bb1856f4198a172105888775a96cb161d0ece87d8c128a6d6505ac949243e256d65847785dbc2f9a09eeaab2c2f444fbd6565847391a4414b60bb1069d87bc292cb64653f3287bc416763afb27325f99610020bb106a6948e29ccb08010b0e834ec16761f3b1fc28296c3cb60b5b067a8316c2b0e0a470ec082654878a1e5d048a822f43ba964658fff8283417a20a2d04f88811410d60b3b0b9d87bd42f661e5b0aad8226c2b8e09270ff6829343d6e0a8d06a18248c426a0be2a9d2c200411267fc50f78834ec1676173b0f9d8296c3cb6155b05ad8316c15b6177b04fd85fec3c0e1f070b2382f1c104e16a70bd38239c3b760a070ac382d1c2b8e0a670af3820ec118e09270ad38760410a654a5225299c92a94b1fff3452827fa894b3f850f7a87adcd14b161d0fff9e094ce4a173f0be6831fc17a26c250f2e8765413da0cccb392c20042c3a08831fc287fb4aa4a0c4905e8931143b2a1e210f2e87e4479a27ec50afa5549610021df10b0e8220c2f1274250ef49a894988a1d950f1082c843cba17030b2c83314ca6216d90f118334c3fba08b8b512c9f7c189a6c25191f8248c3d1a0cd30eda85852d84b3cd10b1187a32e84b08830bf087b842be94425858a859d2f04b099526228333417a260250624540963bca1e5cb012c27b4c78a2a9ebfe2c20043ffe0bb10ec08256cd122155b39e282abaf78b6bc513a682f8ad78b1f1305518d1dae78b26813ae298f163dea1dd6a1e2c587479a21dd504ee87b74663575c58ed795716e38a0b2eb2e2c2ffc3cfe17cd065f567162ebe1f9f0be68567ae38b17cd0f97547162bfe1f3f0be6829fafd8b08031bd257b16112617d3336253b16100208871cc082a1acd8b0801044997d143de20d3b0b9d8296c2ab60c5b05e3820ec150e08c70493876042f4a0833066687884132a1fed2462c7ffc11061f370fc88294413c209f4afa2c20043be21fff05d88760418b6165b34488296c3cb659450bed834ec110e162705ed8253413e217a50bc487d143fda0c910fc887cdab28b080104499311414b60d3b044387bc42f4a0bb10419959143b017645a6c290b42ac8b165b0ead9a2443cb60b5b0be387b1c6949724584008759c3ece0a5b0fad8316c11763e80a622c200418b60ac705e387604101a0bb104665a1162c3a0963364c91e143cb960458b938229c154e0a5b0aad87d6c1a7616bb0bad9d3428f0b0bc33f2c8344ab70b08930b9d905442ab617d3157058e162c3a1713219c879743bba3824a6c2c587411267b7905ba9b2142ba209f1069d82cec2e7608bb052d8796c2ab61f5b041385c9c11ce1dbb0af38231c124e1f67243c8214cef720c490ff68797419c247b90af65b2161126595928428564c84b20a6336f894a242f4a1dd1041999422a10b08010ef88587411267cf93402960142f620bb13fec8760418b6095b0bad9a24414b6155b0fad834ec2cf60cfb04c38351c2c4e1d670f2382a9c13e20c690ff68797411a2178906a6828f486725991041a8350c2ea61e15063a83264145e54390ec785abc125e09af0f9785cbc185e1fcf0bbc85d942eb217fd0f0290804f00b15a920a456016e3f21dd6b402c58743de262d92908834eac00b17b304fe8c392fff30c1f0b668207adff315f10f79856ac3c120b6d042651fe61002096305d882c4c3b021e7d21fc9b7e2c7f31f850bdc50fe6adf21df0befcc79fc2d9a177eb6fcc2004110615f50fa38331c14b60b5b062d8209c1a4e2f3eb8fcc20043be24ef90ec0965e42f127ad904f853be618b663f10b2d55be618b6095b052d8556c1a76098706a38791c13e21e150bc48de92f9f3089304299a0e415ce7fd90aad8aa02c9f308df0f6f85b342bbd58f9b30c90b44ecf2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3b0b9d822ec14b61e5b0aad87d6c11ce15e7049387d9c8039549dbf369efb413e20d3b059d85cec11760a5b0f2d8556c3eb61ddb04fd82b1c11ce15870ae38579c107609270fb383034803a0d43380e826bc3be2161d04499f874191a17c3041187fb4b5a208530f2e82c9410927c49321687f4cbfaa0b12bf0ed90749c3a162f1412538761936169b0559856cc2f9609b3290e8219418ca64f90faa54876115e1f2f0b66822043bae08950b7a9d0763eaa17650b97590763e260b2904548593c189e472d051c5c07611260a850fe19dab2803b161d044990ce41a261e5d321689884b70a331b04295efb62be21df10b0e87c4c11a215d10ee882f443f1217892cac87974147a636d3576830142c9e169f0ef7907b41a864339274c820da83db16390bc587e2cf65a0ab30f5985bd42ad61feb05cf9dc842b396aed8f898224cc6da0993064d85a6c156615b30bc5826cc16d650ed3bb68350c68c243390aad96b442b266908a876c313c17de0c1f040f9ffe42b3a08e512d75ddb612720b2927968567415ba0881045787cbc2d9a08953b3458db63e261fff0fc18310c14861e1f0f3f9f7e42c72084b0525856cc2f66166b04d5824341a1a176504b65f9b63be2161d0f898224ccaca519526d6823442ba21dd105e887e242f12595939228797412c64339058994a241a861753065e8564c988a6805052d824c42f6247f90bed8589c3f221fed0408855b42c5e6bad04218290c3c3e4ab9064f5aeb62be21f1304c982a6c13361eb30bd98302c17e626bea6d6c27c41a760b3b0b9d822ec14b61e5b0aad87d6c18b61dbb0af38231c124e1f671b0695ab42f4976ada43c8214aad5b0801044987fb4b5a208333bdc97454b2226804a956c27c41676173b0f2d8556c3b7609271b0683122a95b0b6d068a859d2895b1df1044985c9c3e4e6045052d8796c1a7608870b138309cbf2209f0a796c219418ca169f327c9d9a28e5b224d04c95ecb62f160ab3064d820dc5049732d867a984b42e4e1f27045382a9c14b61e5b0aad87d6c1a7608870b138309c2d76175b04f8961443de1612dbfe6834ec1676173b0f9d822ecaf220a5b0f2d8556c16b61f5b04138239c3b76158705438249c148e1f67321685e948d9a15d12c16590b611261585112287fb2b05b1df1044987e243fda5ad105e99a114a2617fcd8ef88587413e21ef10ae882f443f1259590f2e879f4bb9a0a5b04c38211c3ace09152f0c82c4abb9b080104498316c1976082732288760412420d2120e687fb42bda1fd305e998262839b1e2704938796c2ab615870623824543ba966cda5449ede28d9b08010b0e8224c164a17d30429904643cba433904de879f42f861dd5308c83122a99b0b753c6690b42899b1fc304295e33695127b79286a5a3363be208930fff96f542c0a0b250fc482a143d0a158504249f12413e20d3b059d85cec3e7608bb052d8796c2ab60b5b0fad8316c3bb60cbb04fd8591c158e0bc7041385c9c11ce1fe7046d876ec2b0e0b470ae38299c107608c704938291c3ece085305699fbd43f2a7c4d0bac859bc17ae1ef525445f1363ffe744d05ba92a24a231744d844987ffcb71a518d052f9c1343fda0bd32bc85c1363ffe0a5f0baf877bc6c1a0af906068217cb81a274d0fcf82b0c3d9a0c12adc6c224c3ffe1eff0f378787c9512360d0ff6833d4181a177f05e982efcaf2217fd2e0682ffc3cfe0af90f668dcdaa31b0893324692a246c1a1fed0f7a8303417a657911474970343b1e08b7342a93234141e1ef70fdb831dc4e9a3765057c8995a991b1eb7271a85f5aa91b274d2434592363ffe16ff06ab857dc2b9e17df0b378287c1002161d044987ffc106a274d31fa827fc15f248693a0682bbce41a098d2506828b4141a0ac3040682f8c3e465e0d0adf9f834caea0b030fe987974169a09e504ca831d43b021fdd05a05f83615ea1650af06c7c4c2ffa17830bf587fac15661eb3064d8766cb4120992a506ccb243f55720d8fff830343afe1ecd063f97036191a0a8d0ef28348ae81b15f10f898bf0462421e0905c1831143c2217eb060d82acc3b661e8b05958326c3d961d9904c9834943e861e4905f1855d41a7a1d8d0ee085a52c7eb08010b0e8220caf220a630f2e8988412fa1713041e830f418ea0b410eea85f543b021df50f1087e42fdeb161d0fff981d4131a360d0b7f87bfc1aae15f70ae78297c2fbe166f050f85cfc2eb263b5247a9d2d413fe16630589905443e7a0abd052c9d9d415dd48f58fff9e1d413fe17cd057c831fc2c3a1fff0441820d44e9a4d75057792314112276750b2887c8c16c609f505f1879743fca0d430f46535d63ffe4575147a87cdacaeb263f0400515d61002161d044182fd413ea1f91058887604102a1e8d063a82d043fba0d22bb3ac200411060a991ed89231411220c910bf5820442ca21e21051082acc13ea0ccd051582cac186a156d0fea825d2f0eb1fff06718598cb06a0a0d24ca858b2c0eb1fff0606962d42dfe1eff06ab857dc2b9e0a5f0bef875fc2cde0a1f0b9f85d64876a63b585ba981a2876b161d0fff9c6d42b9a16cd04ff831fc151a08230f2e8298c16261eed13085c6d63ffe74b504ff85874106a1eed3d5a82a3410461e5d13088298c16257ab58b0e87ffcb06a0c7f05318a27c3cba15bf1310831d4107a4cb58aee85c4ae96b0af93ef0878749fc20bfd2024562d611264a890ff682dd417a61fd3341a960d4e3aa7735279ac5d643f9d77358af89ccd4da6a090106808582411ae4be10fcb5ccd610ca169f0fef820fc2bbe25af046f5b4d6e86a59350fcf85ebc2b3e2cb70b7a820dab26b4a350b7a958d4c26a353705a7584d6176e4de1249887cfc2fde4e3593a682be490d1563585ff879fc197e1e6f0f0f82be4536d4a358f5b82adc3b1e08b705db93784127e17ef057c8f1d2e86b16cf069f8217c2efe1ef730e8560d6533e161cb41ac5874191a0a8d2ab2820f4162641512feac2af414b21dd7040085bd43f221615064083242b7ab58f93b229415485a2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d63230855c8ed6467122b391c78142c714723b4488a9d4cd055b23856182f8ad6471df10ff682bb42e120bd1252e9b092fa47173b3de15748e3ada0a9504265348e2d8e1dc724915548e1a760b3b052d8796c158e15c72491c30342d197123840087ffc141a083113408248c145a1e8d0669822e43f2a0d410f5a85852b4470c1305ae87a0a94470a2522e15c88e2ae20c2505b85888e2df267c2a111d194410021df12308905442ab61ef104f885aec17a21fd13411c5c243d621d80b811c587491867fc3281285f52ff870801191a9230c17ca0bd52be1c56543b0167c394e4976847c517bc3a4e196f0e13e20bd110ef52f0e91861712b9e1d270c52aa361120e150f0e3e260c9305fe8ded413054dc38f4a826543cba17e50ec05170e124a2825064d8e124772d49c384008268417421d80b0e1c556c838708a70bb39330abd87361104535bb0e114e17672b615db0e791e0cbaab61c57e4998566c38f8987a4c16ae1df7144288e946e6172c384008b844c5871ea10ed087602f9870ab304799b30e5b8a2ae4a661c5874918676910b8982f542faa09bd041e87972918739e50b0e5c30e10260c130b518a61281871e5d05e18214abe8716d115735bd0e3c1e1f7905175dd0e52a25810aba1ded0c191e0bcd0fdf5ed0e3d9a082d05475ad0e3dea33e0a5a1c77c44dbe26810aad8256c2c76173b0ab3827c43de221df3021820043be208933f449290c2b62297504d885b243c620c1d06208789c3cb6170735218564c3ea6433904715a90e72be1d84a521c77c411261709065d82aec14b61e5b0b138309c183a0d4d05e9857b288877bdd37c182dd44d02155b04ad85cecff0560438bd28dcd459997f8391fb87dd43c6d6f83b1c1876ba9f0716330ae282494504a6bad064d87eb42ec20ab30bf982e22a707173d0ace58e0e126645fd05069d60c3b1e7e8323415d60e3be26891201e99a0a8b071f130bf587fac15661eb3064d8766c13261dfd3e8a5fa0e115e15cd05975ba0e197e15cd0bbf5da0e3e7e15cd05bf59a0e58820800a341c26bcdbfa5282ad41c219418ca169f0fef939a2a5070b2f04979f20a850716d304c95f20e2c5e6c82ae41d15742f496c838ef89420c106209f1069d8296c197617093784832149e6a65fca841d97f4fcfa16af05ac85d643bae0bb706179880c51be6f09171f8556c14f61f7b0efd8249c10ce5d03169f82ebaba0709851f6682b4c2dda082f0f8985c44d2221dc9123b824c413621e832d018264c3bfa1f430b8f826fc182609a3068a8346c15662edead01c326c78c60ab30f8f8346c9cf962038400877c42e120cbb055d85aec14b61e5b0aad8276c2fb60d3b04438589c2bf60c2704ad827c43de21fd10ec082ec4144209210fc887f84e7fa655d062c92ff6123217a4b9fec7dbc19de6e7d273e50ff613261dfd0fa188a62dbfb08250b1782cbc125e65fd85db987428bfb1f1305db90bf43d3a099d0fc18210c11ae0cbf0f3f997143bc60d1b0f8d82acc3b660cb3061582adcf57a0bbf0bb287d54ea021ed4a17edf4f43b1e73bd0bac82f14125e162f0597945f4131a1f2f0be6820043be26b7d399e8296c1a7609f10f78856c4176217090b5d8556c12b64cd10ec05adf615860c13068d82c6c15661eb304558342c3f161eab0ffa9ccf414b60d3b04f8823441a1a0939047282ea2a2fb71d50b57979f4fcfb7abd0eeb579f688fa1f2eb73ec3454b4f94e7d8f898304c102626570fa19e9f619463c28ad3ec346c3e360ab30ed9855ac2ce60c2b0faa85b543eca0ca10ace833042d463cc8a23ec22bc112e6fbd06098204c2e5e0ca30b51834542eca795915795bef63e361db30b39830ac78ca5bbd06505eef61a2a1f54addec2254e8396bbd84608330410f173bd8f89858bcb97a71d5275e8219418ca1fdf046f87b7c2bbe1f55183a85f2c185617830559876cc19361f1b06098204c14a6248ca75edd0d4b57a7abd045b91af68a22374cbd5ec5bd47e5d5abda5f0824fc3e7e1e3f183a96b242f067cbd8efe90122b97b08010ef89ccf414b60d3b04f887bc411a215b105d885c242d76155b04ad876042fa27b3d04328599411be1edf05f785f349b517b3daae2987442fde1f3f2a465ccf63be20cbb043d904f42e117d3d841282be411f21d8f0b17824bc3be26c3d0aad85aec14f61709209e9c75497c20b2ea09ec20042c3a15b1057687bc4efe20d3b052d82e1c158e0bc70f33820342e9a09bd3e1e8788417297c3d8ee48f704f2b96c3d84008256c2e7609f10f78940f4e3aa0bb10bd8876042fa215eea81ed2f848891603da2888204a807b0d3b0b9d8296c2ab60cbb049395f76cca21708b3eec2ea4147147dd8f7a8fcbaf7bb08010ef898f144d02155b04ad824ec2e761f870623827c43de261dd0ec087ac44bad45dd85c18d0a4e8d159dd8ab485cf2d3bb08010b0e876041a425554b0eec200419020941191a857542f2a15b10bd899144610625d4bd6ec7c4c3e5e172f061789cfc4e9a0ac3216ec264c15460be2ae6ece83411256cdd847c828ba99bb09330ed75d376a0121df0aa6ec77c41362094518c45e37610021df10b84832ec15760a5b0f2d828ec3c761e310640831c29ebb1dfd05a95dd76184e655d0bd259d76faba1df10b84832ec15760a5b0f2d82c1c2c4e0c2736ae5f5763be216c92aae5b57611260831309887612aabb3275146f595763fda455dbbc88224af2bb0d450fb1565762e8a2d3eb4aec224c3ea60a8cb8aec77c412121f093466858cc3c6609330ae287f14144a1e2504929533485a2625d0ed7529763be21f89042494ab2c4bb66cd3996912b42d5e759d2dce9117411ae549d065f51176165e15f10f8987ffca93a0a610f308582410120993054d87acc2e56096b04ba879d41a2a08ecbdcec8a842b395b9d8b8087c043fee2641063b8326c2d360ab30ad985e2c16d6719cbacec774413e20d3b0b9d96a7414b6155b04739c072e33b1df10b0e8f74c44960d43066e85674147a1e5d2d4e827c42ba21f892cac56a761a76) (ReplayFast.packedGroup 6 0x7a0b84fe9f2f2b4170ca1144a8220294170aad3b895c82e71f217daa905c556c2e766682a105c20042c3a2201047382b9c3dce0a5b0aad87d6c1a7609c70633826ec13e20b8f3951820c43cca1d6505ce8348c111977f38bb287b542f960c2b0559876cc19661ef305799abcaa7e717713af987dc287e708010ef887bc413e26b9121095d7ce2be20cd11f58597ce112609bb0fad87b9cf5e60852a4f9c5f0c3d1971f38ba285c4415da6f230ee45fbce11260ae70ef39ebcc10a609850be19058c19a57af38f8982b4ccda56af3b6b985dc295e71e090fc882044119162f38ef885aec3ef61dfb05438289c10ce22752c7985c242e8a353eac79c77c412121e852e415c3ce2be21df10f898224c2e9a08cd0576833b43e461709042987c2418a61e093d048264a96e71663067682d32a6e70ae70ef3955cc3d057d738463857d44d016d738af887dc4eae70ad11f58555ce3e2608930b7e877f413260ad31f668214c164a17c30669505ce2dea42730f128a09419360a9b0b4d82acc3d6615b30bf585cac16d670930ace9dc842e5d4273a6d982edce0e65293055985f2c2fd671b30b97822042e2a1f550f9a87a0ae0e7172f04fe87d94876617592bd99bece105615b3040d87a0aaf6715f10faa85c5411020cb30559879cc12561f610ac4822d2876741a13ad987d542e2a5010a6d9df2cc2e5d75b393608bf44bdc165b3a75994a4c156617cb37598bf44e36716b305d987acc2f66172b0fb590a4add67234d0f6a53ace8d660ab30bf58346cb44546b386598bf44bdc2082b0615856cc3b66081b0f8d9688af9676cb30bdb9e2cad9670b7905db9d2ced1661e0f0bfc9964c3b5d78b385db942ccd16773d30b1282094e2a550b3b5e9820943c1e60333d9985f2c15660b2b0ab59c24c6d026f92bd99d1f4c3e425d330ed795d4cab2646d3055685d943e5d5d338af8826b4e0666a330faa83454162a08af0ace855ac3ad60b6b055987acc2b66092b0b95857cc196a4cd304ba878242ada1fad239187cbad4671765062a87cbc11021e75066085cac3e561eb30ad9875ac3dd664338ace85cf4147a1f2321115a0ce156648338bf587a0ae0671f6514e287d52c0670cb30b5982ecc15661eb30bd9824ac2e561f6b37b151f4e3daa16d50fb29b34ad7a748e305c152f4ee8260b12b9e9c2e0ca2a617eb040d82acc2b660b2b0ab5820ace1261ed50fb285672f3a717cb0415830ac156615b30ed9855ac1936081b0f8d8204cb9a61f13045199b4ea7c21e82a369c7d5499a60b150495834ac15661eb30ab587fac16365cd3ad1185672d9a717152e295334e3e261f55055a82c5413fa1dfd0ace875ac16d61eb30ad985cac2d367852bfa9c200412b61dc70ec0830c43d195753b2c98563c86a66b532da9dc57488856b53855685cb412fe1f7f0bb29eef286a715f10be587f2c15661eb30f79834ac3c121f0937c182ab412fe176534295c54ecca6515397e8832cc2d660ab30f5985f2c2e566c53062a879d2cca752530be582acc19660b2b044085c543ce952538f6a85b543eca22492e29c2c5467016c538f6a9514c90a62fd0aa29c7b543eaa0b1538295e14e13261f6d04ba5a14e3f5a0cb4a429c92041965705397e88315417666005055a5fe4ed7221d80afc9d21242e116f938be587f2c15661eb30ab5834acf7397b938ef88578418a21711041a85c243d0a0c49050e821d42f6a0a030b8687852ab27715d31c15964e3e264c9304fe877f4a5260ab3068d8204c8d26159d0eb582dac3d6615b30b9585a6c85060974a349c7c4c162a08a30f3a8264c65e2172aa949c2cac2ad64293b930879d2f9270ced0fa28598c18654c93a47187a0ae9272a4d0b255524ec446420120d082e0c2daa081b049e8a112e1270b150f3a5424e3e2609931f9f821148bba08790ac69fa8aee2772a304f855c4ee2ba7bdcb389c556c12b64e12bd89dcb0c52aa61c31a4052c4e10020ae711cb8556c3b421ea113245744e143a16270f138349c164e0a5b0f2d82d6c3eb6177b057d830ec3d0e1719062895fa42f495e138ebc8556c1a0d4e13840085a848c2556139fd087f94535146138ad087602f42715f905fc857bad4270a231d665284e16267c130b895484e162674130b895084e17a26822be09c58741126166304b19030ae827161d04498208c2f8678138f2e8298c10a568138b0e8229c2ece0b130b898258c6c817fe3845882202bfc715f10ab582dac156615b30665857cc6e623ae8adf1c20043c820c48a5f1c57c4862a31212cb182e0c3c1217eb060d8784415661db30f8587a2c3d961599069285c1413d171e3a9f08760aa3c716370f7a8337a83c7081b0fcd8760cb21209fd0b1e85672adc715f10ab5875ac16d60ab30f59856cc199617eb04c5857cc11160d250ec1878246d621e110acc5938e2be21ef3040587824166208c8a471c5fac3fd60ab30f5982cac2ad60d2b37b1c79d4162a159d04fe88a82cec715f10f8982d6478823121272485fac3c1216d3055982cc43c222fa4b6b1c7f0c2f860c2f0f9785b443f9a17651ae25658e2c4a34cd1b985258e3ed622e528b1c5eccc2c70bb317e85058e2dfa1e82bf31c57c42ba6179b0fcd8216c3d6615b30bd985acc13e6094b050587824166208c9043c87b0411015c638449828742c4e1e27052d8796c11ce15e70429856142f8677b91a305418e13b20cd8b031c77c4112617090f18826ec3eb61ee72bd1c214c2f86088ca3d1c77c42d761dfb0b8485d142e221e58a9d1c759c3ece0a5b0fad8316c197608bb3a685d68e2be209050f0487db4e34579a3b2b288802b3471ffb0b0387b642e7171a39b9882cc4c34708c9050882202fd4708790b9e857042d614ea3844985aec1376155b0fad8d1843dce44ccb551c27c498e21df0b951c77c451be0bd10b8450a8e788234291e555728e3eb21dd6b651c7c4c3da609d305c18a104109944a3b8ae820bcb14709452a6e85e943de23e1105435828e4d02155b0b9d96f0abe471ec104885bc8e10f64f23852d9fe22ee47))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a3b0f779ee4c12dd5a3b970882cb4c7b6623b3e6187bcac477435b0579876cc18561f751e32530ee2be26fdb06098346c11362429055985ecc15a20cb30f7985bcc11021e091b988fc92dfb715f1046188bc44a1235c915989d5cc74115bdb8fba8aec49b354bdb8fba8345491c153dbbff185dc2c7b70cef3dc9829bafbb71f133f6d9fa6c1826252d0fa18264c7496169b04cd82acc2b6617b30479826cc17e653f2bf6dc346c1136344d055985ecc17920cb30b798dbeaf5b71f2f0597822b44d014adba10d82cbae5b71de9062c54b6e2be21f430682877f416a60c6d3a985336e6d0a1e0eba6dcdcc42da266eb1b7d5136e2eea172ebc6ddf56c8fb958db8efc827c43de217d10ee89d37414b617db051d8261c108e4b5b0aad8256c4eea69dd2dadc7694154a479aa5adc5aec15ce791b110088f5286b7373136615f56e2b4a2201102287bc4791e08e6aaadc77c4112616bb049388d042b5a0beca4adc22bc3d9a515b93a69366ac2b7725b05d8856c43b0237f50b84832ec15760a5b0f2d834ec3c76178730ee827c2e4b73f850f785496e1002161d0bea9370c17a95c5b8ef88224c175a087f050e87b942c4e1e27052d8796c2e4e0b47171a8c16ac0b70a1d0b138296c2e4e651ab7cdc578411b236513f0655e6e426a16f92ecd51e6e13e22a5104f085b843c622fe13a6e54e6e10021ef1152882ec462095d9bb66e8fc043c1d4d9b860985d0c11864048b2cdc77c415760b470b8485e2410e9499b8af98c4847da22f96b0cdc78a43c1d419b8bfc9bfaafd37156b05b587dac156615b30bd9823cc2be60bb329f956a6e40ca0b2eb54dc92342fc54a9b8b0e8224c104617c318d250a6e188e41c2be4dda04c2ab60ae70ef39026c44e9549b867a97b0c4d022e110aad8311cb235489b844985c4c162617c311225026e3be20893067682bb410a617090be18cc6ace371fe5044651c6e3dca088cbd8dc224c2e660d33042952c6e143a24a1053a54c6e6a3e0b12b18dc78141a49431b8f8985fac10360ab30ad98326c2e3642dcb28dc7b945c6a4210bc8dc77e4d545591b8400858742faa0bd504f285794af861e5cbf0dc2e8c109a15d305d5856cc3f35561ba4e1833d45c21461b8ef885aecbf255a1bbe498214ad43757132ac95286e549a0b2ab90dc55b43fd9521b8ba4879d2c4370a7d2d415086ec5860800be0dc31b416a55c1b8f4285c22d8370a33049982894124a2825064d85a6c13360ab30ad985ecc11e609b305f982cbc125e5beab7f5cb844e7854feb8b138249c14b6155b065d85cec94155beb8f17856bc3d5e0d2f0ed782edc2f6e0c97065782e3c2d5a7fe90eeb824a4f6260bf90bfc830bc3c1e53f30f908d2042ab6095b06238229ce0461f2f0b6899bae692a1d70a375d3c8c19757aeb8bfe8560ab5d71ef53d895abae2d761f7b0efd8249c10ce595d0b845f3ae3f2a5ceb84978763cc9d642d0ba75c34ec13764a0ab275d572c1ab20b590bac858943c4a1ec505e2820943bae0bb70bdb858bc192e1e2f0657856bc3d5e0b8f069787f3c105e0929225587c84dcd65d8b0f0785fe413f21df90ed7828bc185e79d31e319e92c3eaa5a0b0fa09912cdf160a350b9a9d2cadcd75d8b0f898783cd9567fab0ed79e74cdc961f2f0bb287d54162a159d0ab582dac156615b3068d85a6c182608130ba182b0c13260c2f065182a8c115e0a2f0b969452aff570ce30459826b4693e7eab0ace828f4162a4dab0faa85d943e5e5a0b211187d043e4641733665858d4d0654dab8be587f2c10560ab30f59856cc1966158b05758326c1a161f8b040d9d0aafd57156b05b582acc2b6617cb0bf585a6cf4961f550bb287cbcb4160cc10fa09722c115e7ef334489482ad95709fd0fb29682c15826fb30faa512ae915609fd0fb29becc3da948aba3e985f2c3f96082b06159782c15661eb30ad9876cc3b5e0cb30f798562c2ad60aeb064d82e6c1a161f8b040d82bcc1166159d051e958ac2ee21f713bf99ff8cebe61f2f0457830bc195a0bf90642822043e620a2f04a28eb84ee45562b8f898783c135a17f93a159384c12b646510aad87c8c3d061dfd04c98574c2ada2274ba15c7c4c162a1e830efe8264c15a6088105d490f2c6d160a2f225182514130a0c851f6694c64185e155b0570828e418720cdb045385d9c1a8608d131c250f2e3b4659dcbee5c7c4c851616350f609b8842ce955cb85db9a52c3e4261cb20e587d943eaa0ac10b1788952c397162f20d05072e2c5e26c117e88775c2f6e0c970f17832bc2b5e1eaf05c7834bc3c1e0929206596d2cf1967ff115269b32e2ad60aeb0ace82c54b4160cc10b9e5e32e742a2ad50bfe85e0c2fd60ab30f459592a81972825064d82a6c2d360ab30f59856cc2fd6172b05b59892ab69708810560833043eaa17650f9790e04155a1daf045985fe4170617eb0559855ac15d66432aca5c7c8c2e79694b8b17906848fa5714b8b1a8560aa29755931f808dc9444017e4b8b058332c4b156e4b85569564c3e66420aab25c5b14b4961f553d25c2b04b4155a4b8fb28db94b41609690fa087662c49777210ace82c543eaa15830b1a9682c3e827092b225c2a8c10260d1b0b8d82acc2b660cb30595855ac15d6081b38909982adf1743fd0f8953e2e2fb6083b052d8556c1976173b3b8956e2e138e15c7052d8796c18b60cbb059d8789c87e55d8b8f898bf4411420cb30b59826cc176626c1055987acc2b6617b305ac85f2c2fd61d730b9585a6c3ed6760b062a87a0c3bfa1f350b1a8264cc06616750fb682442c5173e1104f850a2e3d0616350f3a5722e3e2617cb0bf59ac2cfe16159d0eb585dac3d661db30ed582aac2fea20410eb699b4afe171f130f41877f42c6a099338498568c3e56173d0ad987baad6170a9b0b4d87acc2b66172b05b585674e12616350f415342e2be21e830bf582acc3de6080b135f5642e10021df10b28829441a220a210b8485e2419e15e0ba0d082094f3a54e0b8f918344aec171f552b05c2c54cc17159d2305c27f43d05) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2110085705e112e0c970bdb9505ae82f17f90b785505ed94e0d5905ac85d642c4a1e25069782e3c195e1eaf29d39ee9c3c5e080105db820bc2c5e15af0fe7857848dce48e70ed79fb9c8cce0a5b062d9384c3b021e0f05888314418760b5b0693954ec115e1f75068a85b549af61f2f065682872fdcf08010420856843c1e6dbb0f97832b4b98d46e78400877c416661f331100905ecb78e08e70b7387b9c2f8217112cbd8296c16b61f5b04208351c128e09bb3edd5239e10024e670ad087e043c1e7ddb061783214d6ce0c51040887dd49d665f3b31f0996cad6cf161d044985f6c3fb60c3b052d8796c16b61727047382bec2d0e0c9905018580c3cba0853058187d142f4a29dd19aa822bc19da0b631e765399e8cce0a5b062d87dd4b4cd46678bed8589c90cd5a678400857c49c261d810f0785d049d665f3b0559855cc14560b2b0ab587f542b3a65b3221285d24122148678400831442f821d81062d8256c14b6155b0add8261c1a8e16bb0f239ee4af74f1e2f0ad79bceca98e220131d354e9e3e4243a6b1d3d969c3f9d43a78ad79f29c105e1e2f0fe78a0dc472e65a78af085944509617db0fed8296c3cb60cbb0b23876ec168e08350400877c4112617b5040e821d42c0608530b7685c243d0a0c4904a085c34a28d7ca78417878bc79ad6ca78657858bca64d74a7840082784143a0d272e8382d6c10820c3b0ec085f0418a160a78689823a4d4257f278b0e9a04c2cc67c930f9e91842ae4f161d06768598c169a0b13065e91842964f1da5209388802a64f63c70519856943b4a08b3059987ccca44e1f212c93825dcd44e1f5eac93c2e3ce24e0d2f20935c49e944e46273513877fa824f1df1047387b9c660a0a5b0fad85f6c137653baa313d289c440217ff3513c7dd4db8d4a2785fb8203c4401522784499c51c3b6e097705bb82fdc101e0a0f04298239c15ce1ee7052d8556c3eb617db069d8256c13766fc727099df1adf8f33052c859df1e8ff609b6abe3c220c2f6a4fbb05da5ef1e17a20c48ade3c224c9c26095b0ad787abc644963c7a36387c84cd8e1e2f26e35b71ef38e4380a6e3c34bc3d5e0bb705c7856bcb38d79c7849996f6ab38f2e1104009deec154a1ea50fba89b045fa21e0f152885b843b0217411c7459b1eaf0e6a46a363c2edce28d7ac7a7099d342b58f26211f288d182958f1f130afe8786460920cdd104c5f31e3d0a1718ae63d741c14396cc78fba90684eb6574c785ee8f942a98f162706938296c16b60c3b28435a31e143a16270f138249c1a4e0a5b0f2d8556c16b60c5b065d82d1c2e760c3b270982ed410ea4a0b040a827843d4a5f0705285f51e1002161d0f32855943aca0b9d05da85ed4111a15e11f285a51e9c2615af17085c51e3eea5de0a8a3c27842ca217db0fed8296c3cb616470ac382d1c106a161d04f09a9ec6d896a47844b8dc54d08e4cdd22238283c136e0aad2c035b11e3e260c1304099c30c2e867a7ca223c76bcb7b61f7521c05a11e161e7e4b0baf82ab42e5a0ab3049987e7c10be156b18259c30aaf0f0a710b178763c3e264a87054e85a742efa0b570efb87c742d261f3f30c3857fc195a0b2d053f82dfc3eea15830bf5939ec15660cb317e85861e126666c3144285fac10360ab30ad9832cc3c360cf30b8d8bf44410a0812a543c225ca50d72878434822e2a50f09af3efd9881c165d7c878bba9456ab90f08010ef88224c18b60cbb043d8239cbe0e1d810b848214c3f622dc0a843c29442ca216e104f097c1e10023b770ef853c1e2b0a0c48bb83c5bcc6aaa70c2b383c20043be216e1042085e04f40e5d07040e82bb419da4d070b845741e2c4e39490f135341e11264107052d8591c11ce0835042985ed42b0a1747062482d6c2f7541078449856ec1a8e5dbb06248251c2b0a0b5b0b738214af40f0cbb0f5d8296c16b60d4704a38b542c40f700704509301cf7f6737b04405301e3e020a0f25119a01c3dee1e2d2c03d6f6c15ed68078fba8aec4c0797007bffd87c04141e4a2323fd5ffeef7f667fb2bfd878b497b61f7eabfddafec12fd67fb849991fee3eea5492bdfdc28fc3eea621ab5fdd1cecc7f66fbb261d85efac7f70c35261d876bafbf70cad059682edc125e6b7b34bd557ee1a4a0b0513b0517ee1a7a1f68bcfdc57c411821f410560875c415a21e0905b6855d2fdf70cb13b7d57bee124a373111d29b9eaedf715f13a7d8a094dcf617eb040d82acc2b661ef30679875c415a216d1124a8782419824490ba7dc57c419360a9b0b4d8266c15661eb30ad985ecc11e61e4b0ec582fcc3ae20ad10b68892543c120cd906608f952f6f7172f2dbdc23d4c9d56b7b85978bf44e6f71f75136054dee17f215f9061797d0c145d5d7b8bbd827ece5b54d7b8be5830ac15661db30f7982bcc86b5597bb29d82002d2f70b2f30bd822bc3eea593ab0bdd2f6c3f7d417b8ed288804e4160c50b73dc5dd417054e7b8bf58206c156615b30f79833cc86b55a7b8bba91af2d4f71e150bee821d2e4f7447b182d549ee143a162704938296c2ab60c5b0b938311c8436651ab23dc55f413a9447b85a39e1ee73820a1cac3dc55ac16d60ab30ad9823cc2be639c8a03dddeec5c224adaafddc278410a16fbb847a973aa9f7715e104815deee3be20a1d14648589c1a4e0a5b05ad832ec187653bb8528859441a223870beddc5c24bb7708351b625b6ee100272bb34dd823cc15660cb3044085d04ca7569bb840087dc42ee216d10568824c4562a2ae53d09828bc115e493b04a28758c165a1d81134082084bc2572bb840087e04d1761f710bb885b4415a22b1506178ab94f4260c85045782cb4ba2568bb847982bcc15661db30659830acae760880af9dc5f2cdd656f3b847388e5c14b63fdaab9dc7dd42e2a16d4a39dc57c4124a2825064d85a6c13360ab30ad985ecc11e609b305f987dc4eae61770aa9dc2cb41439653b8430914ee3b0238810f6d564ee83423c64b49dc5c44b835493b862d8256c14b6155b0bed856ec130e0d470b1385aec3c8e) (ReplayFast.packedGroup 6 0x782f8ad29e68ab05f15a511008239c15ce1ee7052d8556c3eb674eaafe7d293c146615a50ed288804116608e7057387b9c14b6155b0fad85f6c1a7608470f538256c137641cf05ba9e73c2c6e7ed73bc75e73e171e69ceace7c5e2444dd69cfa8e78775cfdae4adaa8e7c775cc39f4127226d5073e135e0bb70b579ab3c16b20d2f23679d33c165d46cf8fca82e3cd99e794eb567c58bc859e16373f6b9478cef1d42cf85c79933c999e6ccfa10d8775a999f54cf3a67ded5c3bad54cfa56d878dac99f4f4f053899594f2364a0b30679fb5cde9e7e4eb067c7adc2fae0d37057c9256ade9f1ef53c6d53d3e3c1e1daf0b7c8e0d4d69e2fd131119a382d69f734f059752d3e3e7a1702b9a7d253c4e9a7a0b040985e0c8a2217eb055987a2c16561e6b227b9e53effd21dd7147a820ba929f614f067a87bd4126d614f8eeb9049c2e5d7e4f8ba787c3c2d7e656532789e46c94160b1f0bf7824fc2ef2495aa527d343c3bad724f852d8276aa49f15f104e285f14110216110ecc825a43b82159d0aba879243c120c890bb085ad415ba3938a827c2accc09f090b0bc5896d2ff1f162f136057e3e3d961db3060d82e0aef1f08010b0e8220c3cca096505ce82174c8f60cdeb9c7c26c41a8a1678b1c7c5f843d0a0c48bec7c31142b315d8f8f898c204ae1e0ba304c95563ea9365ec324615163e2be21f13069287e14108a718f8f048264c18da4f5ca0c7c5d848d1e0b88af47c5e141a4a0b050b8299d8c97c5668f84e087da28d1f15f105f885a2415121e8925638aa247271628f8ee485c22851f1df1064285e942e8a09450b8487b6414621f38a247c229c2ece4bc2ac47c5be445621d70a447c556c2ece171305898308c3f8635a4af87c24cca2b56f0f9598856729e1f0c230fe19e04aae1f15f10f89834946102090504c9878242eda7e62a987c2ff4c811630f8400858743cca09650aea8337a9a1f7ed705c79543e176e650f84d7834bcb21d790f8bd089b12b21f61f705bc87a94165e1ef532fb85abc2c5e5c0f266d9ba442ab6095b203d8927c941e1e0f04fc828ba941f172f280782d642eb2082f1f4e87f3ab81f72c337488556c12b60c470453901ec9bee172f2dfb876bcefee500fb73d85dd44e9a17eb1b1f8304c15667356bbfbca77489b65869191b51fde696a09a33ba156fde2bf248c33811828bca4b61f2f04579b9ecbdf67efb273d537de16b2082f2afbca0dc143965f78b57858bcd83579f78ac1827f42ffa159d0f3488882a3ef0cb13a7d587deabae66f706ac82d64165e4ef78f7a820bce5863dd6b37bd075cc9ed46f78f7a9cb0af5ef1df1344899a0c1a760a5b065d821ec2e1217450b8882bb4aaad4cf78fa082b042ae954f785fe9c042c9ef43770597513de3ffe2105124a87d0419820ac11180876642aea0c45047657dde3e261653218a95404609157778400877c4197617090b88831442dc215e10ec082084baf543778f7a9cb0c2c5e6976b6bbc9a042ab6095b3e91555dea4f626810aad858ec2e765b5ab4bbc76bc2d5e0933243b8304c1a36171b0559856cc3de60c9b0b658206cdcf61f130b97949ec4d026f9b0f978556c3f9e163b0b9d901ec742a5b5b0f078dcc4130643c304c996adc7ea1487786a19b2dc2e5e5ec32a4d949ec4d026f9b0f978556c3f9e08c30ba182b0c2e76160706179636c3c1e407b05528e854420a22b12e5b96adcc36e2db10ace8dcc42ad60b6b0559856cc2d3622d8b0dbc5874147a2b310f2e8dcc43bba08b90468875c411822494bd5bd9c5c14395ab78af882b14160a1fe91e02878443c122b311894572de58122638b65bd8f5c3c1e1775250d89d34dcf67c872d3d97bec699a58693d058204c2fd61feb060d822bc185e0ab30f59876cc16161e8b0f358326c3fe6168b0ba5834ac14d61ecb2d1b8ab54742a2105289b8a334160a3f3f18948cca43c220cc11ec5544de2be21f1306928c124188a09930f0482d0c2ca617611e808aa2417115a378ef887ffcd6864837069282e147e9a17a511628abcc150a3651049e85c2414a20a490408823b42ae948378af885814519a17a5218a8fcfc80925501055182374145e16b504a282624105e31290442878442fd242a2b1ebc5dd4f90e58690f979eb6c185e083131455575e83ae0b2f0f7a876bc426a6cdd0b7c8783c99b636111f805075eb5d60b2ebf6bc7e54135e7b56b76bc5bd44d014ed78b0e8758cee460d130589832f4b77208cd0b6c8288c101952d78449832ec157609bb052d8796c3eb60887040b87b9c2f4a7f2711865635e2dea2e1112455235e3ac660a73b915435e16061dd321115035e3be2083b0b5d82a1c8f4617090b8885d1497fa1f90bdabc5abc96ad5b578bd482862d6af16c51b7252d5eecae42d0b9abc7a8c15462af2b1abc332c2d960ab30ad9832cc3de60cf329f95555e2b621dc8b2abc31245dca08e6bcabc5f6c18760a5b05ad8239c2d0e6157bd8d85e9282af1df104ad8cb542ab609091afa5d95e12526a5705ba85bd4112e64eb0b975a95ef0ae08973dbd5c95e3be20a7104d69c574a4022045134092d0c2ab60ac904ad9db0c2e117857861a9705c16f2082505128225c2f6e1e2f0f57856bcf32e1da5045982ccc3e660d2f0400877c411260caf042982b9c2ab6095b26cb825842ac2417aa6cbd165ccb2e30beaacbc5be43c1d659785c79384a8b2f0b8f20935e65e195e6f17064b9f25c19c60af9069799a5c171e7a9713408556c185e3f01366e59a5e171e69473d4bc5cb4e42e1f75045782edc2c5e4ee12f8b8e852f92f0b8f0ed7826b44d022e110aad85cec1a5e4e133d5e82a94742a539b045782edc2c5e1f752f8bc9b045eed6f178f0785be43ef20cf9318b59c5e3be2162706938296c16b60cbb061d97eec2e116317b70b89a042ab616c70fe385d9c1a5e1daf05c785874145e0c2f330b8758cee460d130ece8288c101a572713925b85eac2e175f05079b31aac2f0b2d330bc2edc2c5e08af0fba92f6c4d822fd0b90bc7c842c5e4bdb04575085e1002))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76bec080c34bddc020b8f06579d5fc165dee01853e8927c171e0caf255f828742c4e1e2704938296c3cb6155b056385c9c11ce15c70bb3830343c5e1daf25e997afb64031df104498225ccffe15ad0ed682eb412ae1ecf04e78777c17be08ff067f8764c2afe1fed0b138789c124e0a5b0f2d8556c18b60b470ae382e9c2e760c473bff82cfda00216f50b9b740062e6e7ed7375f8573415fe17f92f5f827c410461f0d2be35dffe19ea49c32e2d59ffe10021df1397f826042b0209610ab0875841a121f170bcb87d5c19ae1e573cff8215c3dca0cf515b05e7fe2c2e16f53f6b828744d0215cd0f138349c2ab616d70f2d82d6c2ece17f905a382e9c18760875062882364b58d72ff8449985fc3c9e094f0f4f8267c2abe0b5f05c98317ceafe1d9f347f85bd4186d68ff850e8589c3c4e0927052d8796c2ab61647056382d1c2b8e0ba70b9d83034d6fe6ebf061b5adfe186e7ed70ae687d7c2ff25ebf04f88208c3e1a08352be35d5fe19ea0a1d0b138249c14b6155b062d85c9c188e49c3328d585feff7e687f373f834bcb4fd6e7f8b0e8224c2c860943055f91c6c19ea48dead3fdc9fc1a52427f05a75c9fe171e5c7f046f909fe19ea561b295f571febf9e787f05bc85fe4165e561b266e9fa7af0ff0b2f067a9b5dad0ff161d0449833f415fa08bf067a9c9eaff7f161d0fca9defc2cba76bebbdfc763c125e15af36df858dc2dea6ed7050e8556c3c4e1dc70f2d82d1c174e7d46b6dfc2e3cbf9e59bf20df9fafc857e79bf9f9a87adab37f17f90eeb85bd4dd7e60a2a8dfc22bc2b9a1daea0dfdba0c17fd7ebfbb41857fabd7f671b1a305bafe2dea23d527095dafe2c3a0893052e833f415fa0cb70b7a9a31a957f16f50eeb5cafebe221df0a95fcc294c0b562bf8fc0831a2857f08933f6b92cfc3d5e1daf0f0782e3c2b9a17cd2709822bc3e5e0c5b04ad8b84414b6155b0ec8856ec2c4e16bb05738e834ce7f1df1113a82bb42e1215853de352cfe171e1eaf05db876bc3c1e162f0499857342f9a1f7513609d24c941a08af0f9795f7cd4366565344899a0c154a3a15156a834ec1676173b1ed88c4846eca5f8f052d8796c2ab617eb0ff5832ec140e15870ae38579c124e2681055987acc2dea1e8b0595834ac2e5e17fd29279737418a65723218a884d4185e0a45318d55f7e16f21ea50efc827e4185e0a2f31ef85cbc2dea77bab1efdb9ec943634cd0bf587fac18360ab30f59876cc3ee6156b05758326c17361d9b0f6592d7c83bf1f1304e282114a5b60992a76fc30b4f6ad76df8b0e8224c110616c70fe38269c2ece0b1304ee875f43f3a0cbd046683334101a0ced0be189012a9bf0d130bb38556cf1bf09272a9d5637ed1226682b46fc20b4be1d48dfbc3d8571ae1bf1df1062d8256c14b6155b0bed85aec14a259cf0b2855d7e10021df1062d832ecd0455b5f8ad882ec45f094b5f8af8877e413f20b2f0617828bcc2be1dfd06828c2043e860b5306369197c3c11595f84008256c2e761d810fe882bc2c2bf1f1304c990c6c15460cc32c84856744f265092b32fc9a147aad465f8af8879242c9229c50aba5297e3d221711058885c243b020c3106245717e2c3a088325a75317e1002095b0b9d9282c51be1ef104f8832ec15761fd1052d8796c3b0216270afd8309cd73d4f9f84599e0bcb05e71d4b3cfd52b41a2a5f230f3a56e7eaa4609f0b5cfd957469e94b9fb575877c2e73f095b049d85cec3de274dd14ba8879414b60c7104ed85f6c1622799f8ff087e42b33f0945246b5a67e1a863460a4cfc587414460c851a3087774b3457e9f8fca9227c5bc26a9ea74fc28ec1a76791b04f89ae443c617a9f8f7b8273415ed6a9fbff4876bc83361e0f264f8556c124e7adb2a9d9a27a993f095b06238229c91867023292d9627e3e5e689f84e6822ba913f771f06ac82d642eb263c50eeb820bc3f9e4b1313cb5dc7effd2471f0bba946ba8e3f51af061a858bc2be209af05db85abc4e9a26c11a669487c875e1e0f04168dcc4dcf61dd71d0a85fac3fd62ad5055987accbf1e17fd2f4782c2c3e161e8b064d87fcc2d160a6b0ecd9fbbcb55e1e11375788252a43f1f130fff921bc179a082d1b98822bc3e5e2e1139778880411ce1ee7052d87d6c2fb609bb373d9286cf29e1dd70bf587fac18360a51055987acc3b660811058587c2c3d161e6b0ab58326c3fe6168b05358766c3d967eaf3f77827a4995e3cab3ec78266464e20c930476906bc2b397eef8af885ff4b55e0be33757957ec3b321e0925f1834f43eda668f26855cbbe11267adb0aad825ec2c0e0c4704539496cdcf61dd70bf587fac1836235719f09d4bc15661eb30ed9820bc16161f0b0f458562c19361ff30b4587e2c14d61d9b0f659fabc145e4c6f14ee830bce2de0853056982d14862a17a50efe85814190a0d250fe796abcdd5d716f8ef88587412461685050e85e942c4e1e2706938351414b61e5b05ad832ec2bce0c3b0b848334c2ca234af067087b743dc27286a637dc2bc13d24caf0b7187d0c9c92431504828fd4290df1e0f39d795c4c13f21df90517830bcef5e0a0d33975debe3e5e5b23055187a8cf5ba17ad06829160cdcf573afbc17960bc92b61f2ea1d7c77c43b4a1ea511ea9b5dc3e5e495b2a979c96c108e0bb10ad88296c6fea3540a8d7c5cbcbe5e1dd6a0d7c2cf42ae97eaf8bc297a3c5b156eaf8af887c4c158a0c45052287824f8360992ad57c57c42dc65f773e5783494188a418f0f045f2be3e261e53058293922995f15f10f8982f8cd15e0ac5062282914e31d68af9c42917ec3d3170af8f8985ff43c0a304917448a2aabe5f26810aad8311c964e605b229759cbe3e261fff25069b9ec145a17eb04d182acc17c60c9b0fa18264c108a5ab8a697c55b499ed752f8fac957daaa5f080130ad877c28a5f08010b0e89a04a9362e112f618556c188e16c70fe39deec101a1ea52abb95d0cf85e1e5d191a822f4197a15e50466876043f620a213d5b5f0be1002161d0f6e857742baa09950ec085b849635) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcfb057d8296c3cb60c5b065d82cec3c4e7f92fc70c7b35b1c1b8e18bfe8760bb1c31f130561bc383d1c31d6d0ae96a3863be20829051485c23e1c33957354d6c3863aba155d049c643863be258a304d8876c4130a1709503085aec2ab64c88f7b0c95543e5daf618f8987df43fa98f61b2b298114a7464a12ebb0c2834112e1e2f0f57bb704b05ef72174b082ef414fa17550f2a8927d72c2f92104d78763c176e16af2c6f87bc413e25a9b0457824c417a21fd10eb585dacaebe1eb30ed98296c3b560aab0eb385fd416261f230fc66e5862bfe0bcf6ee087adbd2c389610b578763d7b818961867185fe4c1464f8b27f585abc3b1e5fcf0b2a83554135e1dd70b7a82edc2c3a1f130b1785cbd104226c10457bbe84144a16c505c19286c2fd61feb040d82acc3d6615b30ab58326c11d60a735c309088c98220a3d0ece830bc2b3a177904fe828bd68c209930eb6933dc7a25b461862985b0cf5e216dd0aad856a48c362ad538ae6e1862c3a1f13044187c8cb57209930629a8184145e17790617820c50141a0618f318558c6b4a4a9b298c87f44182a5b9ef7d0f1a843de209f1049882f443fa208312baf830bc14b6a3a10b198a09419360a9b0b4d82acc3d6615b30639876ac12360cab0bfaa94853d41a3a18f8982e0c2fd61feb040d82acc3d6615b30455856ac2ad60aeb0f0d8326c3b360a730bfaa268413260ad30eb69b28cfc360a2f04d8b4e04ff1189a18f898324c3bfa0d054f5087c8cdff20c6d05a9832842d860cc129c167a863be27f892111855b42d920a3d042687e8c19720ca10ba09d7638d430893069d82cec11760a5b0f2d87d6c11ce15c70fb3b4484742a2ad51bb28c4842ffa15830bf587fac18360ab30f59876cc3d160b2b064d82e6c1a561d9b0f658a094a49ef0a1218a8314c2e0a0853069285e14dd5e0a2f06a18c913e14308930569829143ada08530ae985f0c9c1580a18511827c4aa461f3b7c908577416b608bd0ad3875f3ee431d8f7ee08338c2ff260a327c593fac3bae16f5449082ef418fa1fbd0b57826bc176e159d0eb585dac3d661db30ed582aac2feaf9212c6f87bc413e208af049882f443fa20d152baf8296c3ace0b135290c7c8c3fda156d04267e4861a7608bb052d87d6c2e4e08e70fb39484b12435fcf6de0826bd2241d121b8aeb00832243162f441082edc3e2608af0b97834544d8241a1066a87d941102ec21141282e0c2fd60ab30455856ac2ad60aeb0bfa85674147a42230f9185cf412d209c10ab48e854ba460a2f38ae96e2c13261e6360108314c13e21fd1298c7b08619360a9b0b4d82acc3d6615b30bf5875cc2e5616eb05b585674147a42230ac187c8c2c6a173d04b499e7b10431fff04c6858b42f560ab3064d8a0949419c0218ef8834ec1676173b052d8796c2ab60cbb05638576c2e120c0d171f9bc2577821fd12baf97c1c711a799edde0da5748c35dbc18f8987ffc2efa1f7d0ac185fac10360ab30ad982cac3f56162d068a9c86c2ce9fdc18b57af7063baeddc19068826bc857dedc1ef60a570444020ae70aad8256dab834e130eeb657063baee5c1a709b270412b60ced193a7e7062c3a17c31a308344c2bba0a4d04467270611264e13062d8256c5c220a5b0aad876442b7616bb057399cfc10a5dec18ec7a5b042b4a17f95480be305f58220d1215fbba032d8316af6c60beb041166a9016d607eb0617fe41bf474076b0761824e130ad08316c2cb6095b0ead8296c3cb6155b05ad834ec130e09c70b1387a9c3ace1d7b0afd8241c3f4e09670b5d87dec15ce2681040387b1c2f220c0d6a407e3062bfe7ebf474076307918208b3059987ccd7a01c8c1d480a5a05dd02b0c1e720abd041002f981113a823c43f82155b64c085b1c3b8e08411cd46bd0610021df104498220d5a8208f10fe082b259302084165a0889d42ab61dc724f98214dd28208e6e5a0c220dd282161d056385c9c11ce1fe70606b81042ab61dc70bb39348d8902741315d26b5076a8274170b9d8556dc081b54184008220c3fa2083164c0820842f82f14104628772410f6e941852d87d1c2c4e15f5060e7c506112622750aad87fec1a0e15670bb385b64e71eae410be18214c7a421fecd720d0ce4753dce418400877c4112608837e2085bb42b9216c970208556c2e761ffb06838559c2ece16f10fe8820c5930216d90410859e465be17c30429a210411cdfc418ef885874112608835020820cc17a6e0410aad824ec2e761767230882c4c1a260abd05118eb35a08216f105e885c2419768841852d87d1c2c4e26a0e820c20043f820c70f020c220cfae5a04184008224da70287813a0b87f059302084178c085f0c10a608e705738296c2ab609c70b6383035660187818449834ec16760a5b0f2d82b1c11ce15c70606bce0610a617c3054674e063be2161d05e887f4410621709065d85aec13760a5b0aad87d6c1476098704e38759c2d8e1ee7244d83034c0c615dd0b0a7e6063be29981237585c2333030bd10ff68b27c2de1c9818400914ec3f41f1818400877c411260b8104209348c2ab616bb05dd82b9c2e124f0704297ba07ed0209bf4c8085efb1d030a7d2fe77da063d6e0a7d3cdf993ab2d034e130ad08316c2cb6095b0ead8296c3cb6155b05ad834ec130e09c70b1387a9c3ace1d7b0afd8241c3f4e09670b5d87dec15ce2681040387b1c2f220c0d6a4088344857dd481dc40823c5890216150646712062c3a0823265a85a3371031df10b0e8220ce82e0bd10b8487fb48c36489b0ae48d4fc2dda17c305f487c0c8672088d0aee877c4110615a10b50875f42c2a0b130b898238c144616d959809d05c17a217090ff6828741a8a738f04e485e443cb216e8d980c23c41919d3018ef882f443fa264510b8497c1c3b91fd01bb2b832db7a03b5012c178257c3abe0c5f0faf829f42b9ad500da80c78bd2a01d501bb2b830db2a030893042982b9c2ab6095b27098d344f37e5fcecc80c29f42b9a5fced480ec804177a15af064b85874112681010b2e85e4c3f26) (ReplayFast.packedGroup 6 0xc2f4ae88214c7d9a22750629826142e8a09450ab68264c1386170905178574ccfbaa9310f5c8234412e1b5b1851190a3bab639d3125cfaf3446c1a7425046883123f3631d830b7e9f26d3a621f2f0bb28a71411a989b1dc708ab53e36308970f17a02c576620d5905ac85d642c4a1e2504128775c2be21df1044985bd4f58e16af0597826bc2c5e172f3e75820bc3f9e1e0f4e98be2c43e4222750576833b42e1208531f6687c246c1aa93104a282344145ed13129b985fac10360ab30ad987bcc19e62854fa58c57c42fd6081b0559856cc3de60cf36f1887823f16322750ef88224c15da0ced204d85c2410a6d3311b069d09552620c032ca4830c418d180b18400877c411260b510ba887d442eee17f70607823dc2de209d70adb9d95c3f9a16f7113a833b5e701bb3184d7824bcbf9e16af0b178775c2dea7ac76e9882cbba6631df104498214c44ea1685057685c241462a930ee98eb4c53a631f2f0fe68783b5a6308010ef88224d2ba20853113a82bb4813617090b7e8234cfac2a9310618876042e820880d498c200493e60c493612859042c29d131864d8266c156617b3047982fcc12e20b3115a0778c619a20970cf18c2004111a0a8d1e68bf3431c6308970bdb858bc165e1e2f6ee8ae8c42d5e092f04d7b0743746308930b57824bc135e1f2f2fe787f343c1e843106ac82d642eb21dd7041787f3dcba23ecd25cf8214c164a715d3a128e404ef724e130ad0b274418b61753052dbc74308631df10b0e8775c2dea172f13609068533a217650f90981151ec2d3d106a182774f826d1d1051e973743f86665173e8830bc2e12177938ae828bc3e4a17b1297879f463be21fc33328830bc2e12715d156a82e442ffa1e051bb294ab42b3a08d13c0274f463be208930689b27442cc6262104298cc6cafb9ddd18b0e8224d2ba20853113a85f0c8136489b0f6eb27432ba30ced113a797462c3a16633e4982c4c1a261f3d04eeb474333a30a716bb0a28443e5dc9d18b8990ce5a3a1f1d18b3d831a5f7c1d1d18b0e8220c3cba338b0ebe707463e26089305de96a6c162617132509875ac16d609630b318758c3e4e0ca70f59856cc10a64a9b05178796c16b6179b0af985a6c18a617c70f638a09413261fed0406821143c9a0d4d38797f34612821614de68e92443ed5dcd184ad85cec12f60b7b0ffd8341c2d8e1dc70fe38229c2ecec69106ac82d642eb2162505e282094125e17b76468c2004112e1dd70597826bc2c5e1e2f0fe7bad443c1e4e1304f887bc51ec2668305d899144177a080d0ec0a33841976715d2b9382b8414b6e2e15df085f6c110ee7e0f5a8c58743bae16af0f17820bc3f9e16f50b97b45443e422fd1065982ecc156617b30bc58286c3ed620652fe787f343ce21f2f34099667c933e0c2f43c8aa5452ca209a90eee9a67c1271a951862985f0c68c2095d04e19813ba2a3de912fe787f343e5e68132ccf9267db722d0515728a1e452ca1ae51b6b182615f38234613bdc8cd5c3fd996518400877c42c3a089304298239c19ce1ee7052d8796c3eb617db067d87d1c3b4e0c7b0afd87e9c13765c5f4a28879744c4288513a1282b843d2217090ec082bb42e8a34f50ee4651463be2161d044187674157a1e0344289d0943d22170904ac82b24e3e588518ef883264d2761f90e828c77c42c3a08930eee8d18418d26d630570a1e4410a608e70f738296c3eb617db0add826ec3f2217110b8487a14b7c58791bf93833b49e461fe6edc8c20042c3a09910ec8ace443f021ddd06346ce462c3ae5910ece90ce4157a1f3d36b1ab644fe4e1f45050b8d6d412b1ad9184498220c10a608e764c88296c3b4e1e02f2c8c587411261e5d2308898842cc6fe9164c88214c130a9be0e4c8c239c19ce0a5b0f2d833ec2bf61fa7064c9717c164a0958ff48c200410421ee8ef48c5874177a2065340982c4c2e261f2f04b187f343cba7e9b0611830bb8d23161d678882ef4d0260b130b898258c3ac61e5d0611824bc135e16af0400877c509220b510ba88785c2aee08f70b7b879dc14ee7417103285de42b6e1f6b0fe685b45492317b330b1961eb09230b2f103282dac3ed615b30bd9857cc1766162f48488225c5fa2a090c848c225dfe22a0918f178783dab828f60ff88c29c46e621f2f37a1830bc3f9a7e9ae788c225dc2221f210597824bc2d5e09af0bdbbec44ff1e2fd0fd88c20041126162f0eeb878bc3c1e16f532b2b5d8413e21ef10b97820343e5e08d1049882ec4c8a226c12b9387604197608530be88790418820a5b062982204185e0cfb0fa0a44441a267f89264485d4c2adafbe10fe7878149f064a1b2697644461a9a7f88f088c5edc125e16af04d782cbc2c5e1dd70f17a18449a1e1fcd590887cbc3ef20cf90517830bc3ac60a230689618463bae1e0f0b7ab5d842e5e1f2f20d089b05142317657908ca71419a9b21184008587411261fcd0eeb85bd42e5e1f2f20d089b04bdf668134408828bc3ac67723276b8344c157a087136b18288c3b023acd059282d1475f20853061883384caad8811c0088a0941536169b0f59856cc2dd60b6b77f060046dcf617eb0559855ac15d6efe1844085c5419aa1f650ace828f42ad2594b230879f86130a2c350bd295fa43f21fbe1846c8326377c3089332b28214b37c3161d05e19dee42e260be70eee82d6c3df60c98c9f0c77c411ce1ee7052d87d6c2c4e09bb1b7c777863c1e08010f14b578413420ba1064b85edc6321d5e1864b85eddcbc336112bcd69786913e5fcee2f0cb844938585e184949cb0bf3c32341065d85aec13760a5b0aad87d6c3ace08a70f739284ba3c32e113c6f9086c2ab60c4704539230ca4b5bee193408556c12b60c4704539086ce0458ee1bf4f97f3bedc30cb305d982acc2f660d1b0fb59c30b8dc30a7d276f61b863d822a54fd70c587419da1663061982c0c6c820912e570d223d25c18ae1858985c4c9426741316f264b86aab62680f170c5dec3ef608fb052d8556c16b60d3b0b138256c3d7643f3274f633861002)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x173b04538599c13e21ef13ace857442f120c712cac965e42b2620b4f214c337ca3c6790ee214c289ddfe2455d113a6e0a61a5e0bb70fe791f74165ec8c90ed7afb243e5e176569e482c94190a1e8504c292d0c185e4b9f0aad8256c2e76097b05bd85b1c3b8e1fc704538599c2ecec8d1105a827c5dec2095d04689fb5c177a20650b89855ac1a86504ee9e4e0724b1464b9f18c7828bc2ab6095b0b9d825ec16f616c70ee387f1c114e1767646887bc4115eef61049883454fdae0bbd0fde881941626156b0eb587c8c15661eb30be585c2c3c9608d5043c9aef42ed181c98ef882424c1f1bec9fbf8ad3249fd696c90f708fc84e2ba5179274c82ef4913596c98ef89ebdcde121709065d82aec14b61e5b04439dd73d5938ac905ba824bd79918ac99340948046ca242170aad82944127617110638bc0241439bcc985c7ab325119247dd05976b3263f2ac8c95a64834bd5091b4c9844985d643f9e0d2f0ed787a14130af7f13d7b8214ca1ae40d70aad9317b91931f95602462326a3c62066f864cf2f42ee1b0c9a5b982874111a16270be189f1381931df10bc4858c3fe93156b05b582acc2b6617eb0b4d8a094dcf58f4986688d953ee9315f10f898264c1386084522c7824143c120b310fb69868bb6936e7b136085fac3fd60c1b055987acc3b66080b0f858342c2d161f8b0ecd87b2d5a920d2566a485ff4e481ad49e22487c4b9a9315f10f89834948b1e1f85042287825e9620993066882ae42d860ba9061c665262be21df14f2485c2444ea1f090f70855b43c121f91062482cc4102208d104b88e124c9c59e498576889d3dc932fd10b3885acc13661eb30ad98302c2be666510af8877c42e1222750f8487b842ada4af2f524c57c43be21d6b05b587dac3d6615b30bd98302c2be60bb3113a855b415da17090f848782416621f8530d1631261936169b0559856cc2fd60b6b103282e0b88930ac506829d68c1325b849bf6b881943ed651633f4d6a126155ad760e424c7de419f215eef824ef34415a24962e824c7de56f119049aa7b96d5bc0930acd45706812619f253f2e024c338c12660a7d0ec7826bc2d5ef7890fff82abc195ed788fbc4f1b843badb789958a85dc3af130b2f63c4b9e2612521e290aeb71e263c5ee20906ac82d642eb216250f6287abc2b5e0d2f490485edc112e0bb705c78325c10021df10b0e8224c11065fcf0be68783c2c5e51bf0f978775c105e1fcf6004b9704b1ae2e6d2da987dd42e4a0ca56704bcc251e12156d067682bb410a6fc89454487b8415c217090ec0832ec157616bb05d88296c3cb6155b04f385b6c2bf61fa70453bea242e061ebd380c7ea262c3a1e5904ac8346419d20cd30b118797315131df10fc885f6c3fb60a5b0f2d832ec3b767bc70b847f22610021df104498204416221e910ec087f4511121709065d85aec14b6155b067d8261c138e09e72caf859353c620c8d0ba9b3c23111308010f8483124177617bb0aad82d6c3b8e595f0f7d824c42c9a4d0b064685bf59e130d417df063c263be27f89052d832ec10f6d3010ff68249c1a4e155b05ad85cec18760af1488496d7c7e421708f984c316c12b60a5b0aad856ec3e8e16bb113a877c411260ced05768214c2e127425339f634263be21fed0b138789c1a4e0a5b0f2d82d6c1976087b057d830ec198e91090b849d094f98e1f911e0087e65c2119109ed0482003c21308010ef88589c3c4e0a5b0f2d832ec13f61dbb252f825639c1308e7057387b9c14b6155b0fad85f6c2b761f470b138256c1376aa08ed04c5c443b92e1710fc86a82610021df10ff682bb42e12742513e664826159af408f104c783c192e17b77e04608266ca20c50fe04c56bc112e0d2f0fbabd024159a0b8f6bb0ae023e81376570eeb6d0263e261d6b05b587acc2b66179b0b4d8c1c41325b809e40497f3d82e217cd6004834db9013167f0be6bf403e013162704938296c2ab60cbb0b9d9cafb8013220127cf99c4c15cdbff1865885e145da21d70f7f8c5aec150e0ae754709855befe308e7057387b9c14b6155b0fad834ec12b609bb27099dc4bb7e317c33bdcb2743d7e31e2f51f8828cc174a08b316f0a07c4195e0bbd2a4d68fc707e209a556f860fc70be20caf2a4d8338c12660bbd40f86b7c6aab6b9f10aad8338c126681f104ad8311c114e0bbd2c8d617c6195e558f0ed76e7c6aab6155b214d876bbd3e31df1338b85c24cb36169106246c7c618b648110f78827c447aa1da5386f607c6195e092f0ec7834bdede20b790b7c82e3c3c5edde0fb78c78bc171ecaf10bdbbabc3cde31ef30af982acc2b660d1b05b58304c11866f0ef578c225dd9e2a5e0e578c225de5e18af18f14b1783e5e3bcf10bdbbb3c4bf9e2e117eb89086c2bae082d069b6f3c63dca17b75678bb3c612521dd6d678c77c42c3a26812fe78b8442ab6fd71210d8311c3b8e15d705e682cddeee2220115908239c2dce1ee705768296c16b61f5b0add8351c3b4e094704dd820d42e12305b0bda85e243d1a638f3a637ddc610021df10b0e8224c143a42110b139741c14b60b81065d8239c3b021fc10610827543dba3ca90576833b42e1208530bc485d4c3d19fd71a4e1a97837ae31df10ff68589c14b60cbb043d98a3b1ae30b7528ad7d5c63d5a1e0edab8dfb5c3dadd571868d82c6c15661eb30f85825cc2d161d9b0af482d4c2c32086d0470725c63e2643c368b88264b62e30cc10fb4745c619460a457470785c615c21fb10ec0705c614fa5fcf061685f34857e0d36cf38c2c54884a714b066a739c619c60bb77b38f73442ab616bb05dd85bec150e08c7049382b9c3bce0c1747188759c16ce1f67052d8796c3eb60c5b0bfd879ec140e15870ae3822ede3620bbd0bdb8225c3c5e09af0b178775c2dea7ac70597877c43e260893063e85abc125e172f0f07881942ad61d6b05b587dac15661eb30ad985ecc11e6090b0bc585f2c2fd60a1b0bcd857cc2d360bb31b988a0945fa2f9b106ac82d642eb21ec505e282094105e1fcf6ad8828356b62) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xff4920d08bf4522b2163314128326c15360ab30f5985fac2e56096b5cacc57c43ffe158304fe85674162a9e71066a823b42c6a521ac8ace3125b691e1598baa8819418fa156b0eb582dac3ed60ab30f59856cc2f6608f306658286c2b360c0b0af985a6c176628257ba48c2043f0a8f4915a07a9679ce29e19156a85ff558b21e0f5234bbd84b6f620650ab582dac156615b30bf585a6c504a1d82d62cc29c568b2e6e9798c7d167e0922064da2ccdcc4bdf615f31f6896a6b48b315f10f898c2041a4a099304829078c3c11e859859898fe350b3155b05dd7216617f2448f628c9da4360b309a57cf07416720d20ce304d7a81663b1e092f5a8c82d642eb216250f6282f14104a0d2f0b17bde663be2f5990eeb82e3c105e16af044b82edc3f9ed5990b97857842dea6ed72c6b8b8442ab669473a538783c6a9a365105928321418a20c2f0b88ae1242e121dcd4e9894b5c115df599861ab9665ab331dd705c79075bcb331f95047a85abc3bae089705c7820bc176e1fcf50cc8783d70524e1304ad8b8442ab6ce7131796866614e2fa99658c858744d02155b0ee38229c2ece86994e9897f3d70920bbd061782c4c2e2609bd18f261a6745320892fd4cc775d963226810aad8761c2d8e1dc70bb38224c171e082f0fe7a926545338c992fe787734115e681343c88b9b446ae1f2157288214b19330bbd693485c4c3b9a0a235c24830bb4933161d0406a74c551325fcf050a82ef4107a1712d44cf2c644d02155b0ee387f1c2ece0b8f041787f3db6325fcf5c2482ef440ca0c2f058985c4c2ad60c2306428288c3f860ab31ad28e53c3e5e08f3051787c85a091db198449877353a62b0c9045772c67fa32f318c58cc7734a7b5f31985c7b39c4115e1dcd2fe78819545d22be50f977f4665fa20bb30bd987dac40ca5fcf0ee682e3dece208aeda8cc58bc1a5e0b8f4f0c9075c3badc5198b0e93c3c1125f9198bf58f725e961d919865885e144a2a9119055987bcc1936373131ab9763b223308f30bf585dc43b0637310bfe822042c22e3a8cf0cc7e543eeaf5e90b578225c176ec4190f90ae864bf9e1dd74e989c95d9ce2ef60dd0cc2ef43f7a20650ab5875ac16d61f6b055987acc2b6617b30bf585c2c1316179b044585a6c1766282517e88775c3c1e8f611f9785bd4115e172f6bd4a6aa4105dc419c7f48775d9032ce711708bc0649c260bbd47b072067a032ef612fe77c0664d026713392b7406640ca1f2f0457bbd842ad60ab30be5b3fa44d022e110aad9384c61ddcfe98b7abf7a31fd31dd74e9897f3c177a20650f978783c2ad60b6b0fb582acc2b6617b3047985f2c2be60bb31b98a8125a0920c2f0517bb7a4115e9de97ef4c5cbc2eca0d15046a677a62deacae0f6f4f39c43ac6531b1340637a65fc25776faf4e91a535d216af044b8783dcdd20bb758f497f3dadd21dcd673889a042ab617670eeb9deed92d1b1e985de881942ad60b6b0fb582acc2b6617b30479857cc176637314bb48556c4d021dd70b7aa8ba3add35fcf4b74c7734115de6e9845082edc11020bb30bd987dac40ca7f8ecd74c7c843bae08975db485bd42d5ea2e92fe78783c3b9aff68d174c2ef43f7a20650f0782edc2e5e156b0eb582dac2ed61f6b055987acc2b661db30bd9823cc2f961dab048d857cc15560bb31b98a5da42ab60ae76bb48759c16ce0a5b0f2d82b1c2b8ebf697fb4f39c4115dbf698449826343b9a0d1519bb8303411aa0ad305b295e8baed3489b113a65da62eced2690b89877341446a04906176eda62be226810aad8256c2c7616c70ee38229c2ece85692fe782ef43f7a0c7d693485c4c162616af0f0782edc2b3a17c304118288c6b4ac8490617961ec92c608895c24615a62d5e1e0f0ee6b49a5dcd2681344b4b25a7c4d2172ec4b4c2004e94e0a1d3383a4f843c4e1d810f2d87f04168e15e762348284cedbdee698ef88587411260c0d59349d29c143a5ebf0b1385f0c10460a5b0f2e832ec11ce1fe70b84b812410a616ed04628984364d3e26904df749a6177a68130457789a64d8208af3409a71a4176e0a2f20d0a204338d3161d0eb19dc8ca9be0abd0be18288c759a3af905a29718b48d30a715424711a6100208931a309537cac2626210ff28598c14ea08530620b03242d0a77b8c834fbea4171e1daf6fd4afea300d30b01646487e5b7f53092f5bd477ea61a5e46f70eeb7bea6171e1d8f65d4824bc3b5eb7a9e46482cbbaf531f130ec185ff43bfa09e904c98c884148a1d6d06608574c17461f68e5d4c7e55ad52dda97b548783c8fba1dd6f1d4c27cc3be61eb30ed98262c19162760eed4c76bc126616f9044bbdaa42c5e092f477082ef4a93609af42d485abdf35185a985ac820bbf3532f970ab5875ac16d60ab30f59856cc2fd6179b0b4db46a63e26082f0eeb85cbcffd26e910aad8256c188e08a7292d822bc2eead17138f17daa61002a6a90b0e75aa61002161d7d54a9aa63cca096528f189b13f5537fe91eeb8775bb553ebf10b9766aa63bae1d8f0ad7bf2a416ea268117088556c2e760c47415482e3c47ed82a98fba98c3bf9530b8f6654ab2a42dbe16f514eb6b2a6b1ae172ee654c30d41a5e47dd5794be2a4e2bac12905e882ef5f24209f0fc54f82a4141a4f8b2dc593facf5eec0214b64827c43de2675d4870bab23c1534b9f0aad8256c2e760b7b0ab385d9c13e2cf290f786bca669a25b52e794f5ca51ec2ce7105de9c95bae53cd290592b2ca4c9e209b10ed8832ec15764c89052d8796c3cc67df0e594ecca4f1ba0c8539cf6cca63be208930b8887ac42d924c893fc48296c13f608e71f4f8214c3ea6ae40e694c2004a9ba85290ba285c443d6279570ec0831043f2185298ef88224c2e1278dd065d826ec14b61f5b044387b9c2f4a1f450429ab90417864ea2e094c77c41212715d05de8d3451ec2b6296214a48a42ab67e9515406d8a63be20a850ac287e2413e20d3b059d85cec11760a5b0f2d8556c3eb608e705338249c3ece642d2c1a648a63be2089362148556c1276) (ReplayFast.packedGroup 6 0x85e147709ba4446ae0bbd0aad9526c12b60c47045385cbca4b608af0bbab62143b5e6a9f642c9bb0ce0460c2f051787cbdb2321785065885b45190a17c51b9887bcc13e60ab30f5985e2c2bd61e4b6a7ca53e42cf98c85a9bdaffc4a3ee08f3067982414156615b32b7187bcc2d96a458ec42c338c5f2e17bd05e69266d2a0a156b0eb582dac6e6229dd055987acc2b667e9b0bf585c2c1316179b044585a6daf518f05d38285be50bc2a5e105de9526d0e09a7058ed7b1c161166d478c382c5be54bc20bbd7cd476c161a5e9b058f17ab414195eecf1798262c161266d8f8f982ce8543bae082f3ff488e5c4402752ee182c3565d9e21dd704179ffa4472e2201277b6b4163bae09290f7a9086c195e2e10ea82d077d95f195058af8a77e4159a1daf17cb85ef410fa0bcd0af18278c2ad61d6b05b585dac15661eb30ad9876cc3ce608f305458332c2b36170b0f2585cac12d615f3044585a6c171637316002857a5040a1f3105988a9543c12a20522c787abc3bae09290ad7834bc69a2172f3ff4a1784be5da20585628241441a98205e60282b142f720879283185da419820970e602c57c43e261fff22c783494108a1f8504c9823b43c1298055c02c334465ce604ecc02c57c419b258110bb4a1b8419821dc104b887a2416a60c830aba700162f0a2f9704f1855ac3ad60b6b0bb587dac15661eb30ad9876cc2f660ccb04c58792c2f3615f3044585a6c17160bb30692acfe419b20bb90b348220367f315f10f898c204120a1e0504c98782413d215d30ba4856633bf31daf17cb855ac3ad60b6b0bb587dac15661eb30ad9876cc2f6608f306658566c3c96172b04b5857cc2c56169b05c582ecc6e623cbd0af887c4c3ffe17710eb88220419821f41557c82b14108a1f8504c98782419a21e89066c9604413460ae3047682d4c8b1e0c8357b0825d355f32215657cc57c43e262f970ab5875ac16d60ab30f59856cc11e60ccb068d8792c2be6169b06928c204120a09931c2b87823a9f316d15870653e63c7a17a3043c693e6d77a2a5512ab613e63ef2f0c8fc7ccd304bdf69158ec7cc28cc2c660a2504928a09419360a9b0b4d82acc3d6615b3047985f2c2fd6172b04b5826cc16d61daf57bcc7abc2b5efa7960bc829c556f2a778cbbcc24a44e2aa058d3bcc775c1252650f3ff482cbc1a5ebee168f09627b56f31f9517e8bb3c4bf9e1dcd6f3c87a942e4a15f90517834bc3bae08af0fbaaad646ca22e117cbc820bd4af2248b173685cbcf5d61fced2bcee5642e5e74a746f47e5e7b2f279f70b97765e63be277bb050e8589c14b60cbb3a5399c1cbe0e17092cbda85e615da3210e0bcf39e43f2a619b124fb79e61a5e94790eeb82dd556b1ce79f3c48927c3bae96793ff4b6ae32cf308010b0e8799412cae4290b877e9e640ca0d2f2d4db29e4493e7fe96a3c729e6ffd21dd74a3c824a57dc2d1e10f97822bc139a537ac13cc32c4b11e16d1044083364198247f6d63cc5874112608830ba982f743c05d479864ba51e62c5e08976d5c829c5d9e2f879e05c87c94154a3f550eeb8ab543b1e092f05db85abdc0f27b130597781e63f2affb90b97823d55371ffb9c97097b0c2ab6176759dc87cbd3a624a4f05de881942ad60b6b0fb582acc2b6617b30479857cc1766373117e8a8125a0920c2f6570828bb6773161d0449828742c4e1e27052d8796c19761647047387f9c3b760b4705d38579c106a5ac76df882ed410ea08530ff28564468c21e5d74f89d04c2dda33a4d4dcc5cbc2ffaf6b949708556c2ecefeb92fe79f5843b9a2fd171347fae6177ad2690b898773414460c2f067cad1657091f6b9ce989293c40ca156b05b582acc2b6617eb0b4d8a09571c1dab9f3c4b02e4154a3f552e518775c192e1e0f7c5c89a042ab608010ef88256c2e764e1304f887bc52972365104288332414421d810ae88ef1329730801154f83104aebe724f0ff07e2e610022a5134a39bb5c5c2216910b708556c3b02173b0f7887ac4f56de0b9924f85edd81730c97502c602e6192e8338ff9cc32cc13660ab30ad985fac2d367ef2e79cc5facfde630a1436c6dce62be20cd50fb2822043e62ab390559823cc2fd609713f798334553b1ab398fd9855ac1936e3d93f796cce62f96082b0559856cc1936081b3f7960ce6125e08974e9c85eddef319d39844987ffc2e4a0ca50bfc857e417f2249f0eeb82cbc2f6e16af041787f3c176e0c2f051785bd57092172f0ee687f353a6208af461c82ef440ca09550baa829541506156b0eb582dac3ed60ab30f59856cc2f661e730479824ac18d6172b0af982ecc11021f3104b8833443ec22b410b5a828443cda15750629855b43fda22750b138556c14b608a70bb38239c3fcecc39fd708214b18730893681c87c845fa2ce090fc8832cc13661fdb0559856cc3cb617eb0b4d8579cf5e61e83042985bf419a5d0398f89aeb65d7b20cb30b59826cc15661eb30ad985fad0db21d730b9585bac2f36169b0fb2821542b3a428b0f41877f413261da321e59e8241221ebd9ceec85fac10360ab30ad987ecc105629c571ecc33543eca159d044087cc42ad220a57a58677662be21f134f6c87d9410aa159d044087cc42ad21e830efeb0764156608f304b88334563b2099354ecc266cd61617b305088b53363b31da321e5821e413d61db306a5707663e260b2b05758326cfb960992cf6cc7c4d0db20ab305758326c8c16159d058a87a0c3bfa099321e5822030db317cb2b058335375b3156b05b587dac156615b30bd9823cc2f9617eb0b4d82eccfde6155b0ee3bc84416ca08810f98825c411a21e8cd66cc58bc3b1e089773ac82de4144a092f04d782edc192e84d9e86c85fdc123a1f1d045b89594125217eb682c82accd6ae2a14e86cfb3c59ce2e0d9845782cbc2f6e1dd7682c85bd42e5e89b10bf582acc2ad65a9b2fe7bbd843b9aa4690f0779d66135e092f0b5782eddd9e20b2f064b85edc3baeab598b7a85cbdd4b215f905fc8927c145e0c2f5a2cae1243b9a1fcd70ac89b046982))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x993059882b4c12e2085304ec85f0c2f721f23048960796fd3684f93d09b9b93bdcb0b790b6287de5cdca1dcd537287cbc195ad84505baa1363cdcbfce5045769b963eea15f13ff19c88da5ca0ad105b4822043c120895046a82f042c1a2264e972c57c4e4460ad104408782418223556fe72c2cb560b29f656c2267396176e0d2f0597824bde98a8925266ea26943b5d94e5864bb13943bada4e58499a269389cbf5650519858cc12660a2504928a09419360a9b0b4d82acc3d6615b3047985f2c2fd6172b04b5826cc16d617b777b267d9616eace70f7b2f1d943b1e7ed7056690b443b5e089705db878bc195eaf78e3b2d0b4412521d8f044b85875e6ca0a5d05fb822fdca8a1dfef9b2e8d9526ca8425591264d978a8a0c3f791268d9612ee0b7704fb8203c141e1f770b5687bd5534aa1a57a229543beacb0bb70bdb87abc195ec165633282de43b1e42d1044bb4595644ac8c9731282b341a5e1e2f0ad7a9c13a2cb1f9550b2bd8943b5da1658671ba69382cb0b75044b8763c85a21ef50b7aa59959192e6250566834bc2e5e15af69d2659963c7e34c11360a8b138ccbfa650ec7b8993f4cb1fff04808565c172e0d570babbb19419c6c8c944d2a01a5534a0916f132c2edd04ca1eaf7e326099619c685a4fe32e7e94176e0b8f0f17bb19685a209290697856bc112e092f48328763d738a9ec54032876bc11663ae57432b4e942e5de8659708a219414e2e984c432e51e43d4abfa54b74b82e320cb1f95403282f3c2d5aa844c032fc894159ad624dfd2c7a942e4ad978cfd2c7ffc16ea089773d285c043b6e09770afb87bd5eb49e7a585c787ffd274a1e4f0f4f8267c2cbe0b5f6b1287bd42dea0acd0ecf85e7da74b26c17b6264e9685a209290f7a8763d7b4a092f6b126f696159a092f0ed7822cc1a5e15af55ac82cbbeb4b1f0105bb8203c141eeec5045982b3559b185a58497b23243d5e0b2f0bdbba697134a8924d4d2c7ab42f42ea44c4d2c29c42df20caf0b578763d034a42d0d0d2c34b50bc2ea44c0d2c225c2b5eecf10f898224c3c5e0b2f06978775cffd29f850566822b41a5a8e254e9287cbc115e17bd043ea54142ad61d6b05b585dac4fca0a2f055987acc2b661db30f90879cc11e6090b054585e2c199616ab068d8566c2e16098b0af98222c2d360b8b58b88dcc5564a29dd0617bfc94105e3a150af48251496262201111b85814190a16850fe7a412410a5ff258f89b6c9413d2322104c985d0c2fc6a7252ff182b4410da1d7105c6824334e4b0ac50f8285a6456820c11124a76c97d64a0ac560927ac97da4a0d24d592ed4946d1615f10f89b541595f20ac50bc2821143f0a15e904c9878243e86b804ce92cbe5d1c49ed258f8997f8c148a09930ba194c3b6a4b16d1056199c8dca4b156b05b585dac156615b30ed98242c2f160d1b0b4d82e2df1c18925864b85edc2b5e1eaf049790b441a5ece24e092c57c43e260d25058285c143c1209930bb6ad0239c4bf5716fc2638962df2fc24fb12c56bc1a5ef4c4eb12e98943f2ae625dce290b434c4b089705db82e3d644a15af0bdb834bc3d5e1fff0ed7bd314155df2258697b7e13644b1fff0b9f8337c117e0b3f047b82afdbd89fc258671824cd919242d15ce2856bc1a5e9f850696822b43c5e1f2f46b88775c1252f824c212c5ab43b5df825849985be4456238350f97b9bc46e626af30f90b7f14742a2ad504579b11c1a360ab3064d82e6d92e1dfc58f898224c115e6c47068d82acc2b160c9b05cda09e4145e85c51100be7158b8a83c5041782514446e1605064285a143f9e085305698264cb4f6174305feb55c3078b1f1304498f2d489b6c97168b887f3c13260c8527488314c1876085305ad82d146589c5c59f4b830bb0b8b61cf2f877e716e9b629dcdce2fd024165dd9c58b6882b0c18260d1b058d8226c15661eb30bd98562c3f1616f30b1c875c46d161f31124a77b173f0a9ec58566abb13dd8bb5710fbb6bb16165ef4093f6b822dbed8b1e2f0ed7b63e41166f2c505388bf443b9aecf14d62bfda5f0f19ac585bc857e417f20a2f7c7c830bbe58be7890f0785fe5bcf284d974c268b161a5e0bb755a289d342f6ea4c50f578325d698a0cff059fbd3162d5adf84da62f9315f48a15af77c279316159af944d262ea31410ae08bf055f82cfc2d7edf8575a2b5e23518b1daf7da2bdd15418a08ff067f85a3c3d5adf84d062e0314159a8944c062fe915de8a1e8f4b2285e84196def45f7c2ba914131e17a10b5b7dd163be20b090fab8335c1a2e1ead552285e842c2dfb45f5a28325c2b5e1eaf6fc27ad16159ac944d5a2c24cc144a092514128326c15360ab30f59823cc2e561daf0bdbb951410aec545056682cb45c4a0cad069f824fc86b679fb0440795162d5a0c9762a2fe9158c8a8b04fca2e2515fc8a7ed764a2876bc2d5a0b2ee4a2c5be59c898945d8a2a45143b5db1458b56993ac5c499145e464b5e24ccbe1ead2acb9366bfc8bae45045685ab41a6ed6450f5b6b916c9d61e36e722da37c102632ed22888895bac8b16f9346f659163d5edf85752282afb8c8b08ff067fb7e13f48b1fff0b2f8557c16be8844f522c56bd548ba0450b17826bc2d5e1fff6a2287895788a15970ecb875dd108a165ede22d0b442f6e1d8f044b824bc176e0c9745827d1177dc27a9f04db751163ffeb84505ac82abc192e1e2f0bdbb0c13708b0c974c227611619c6c704cc22c225c85a2a8458bdbb4115108b09770f2787a7dbf09d0458ec7824bc176ecf84d022c7ffcffd20aaec022c7c4c132609c31b8d77e16195e9f858f17bbe17160a7fe967c2f5e14165edb05054caa613af0b619b43c282cbdb5528af10f0761e16186ae985067182cbc3c1e8d8505bc87a942b4a1dd7266da3b84177a2f970ab5875ac16d60ab30f59856cc2fd6179b0b4d957dda3518d858eeb9336d63e2998517cb855ac156617eb0bbaa26c44d023e1137a766617cbc2fd70f4c2c927d4e09a9858f1785abc135e0caf45828775c12521ef5478282de42b4a) (ReplayFast.packedGroup 5 0xb8d58fbaac35419760a5b0b13bc3554eaa0a1cf86ac26441439b0d58400877c55eaa0991058885c441522553b0ec085c243c4e178115b76bd5610021df153aaa082415c21ee10ec0a85e42e11a7558b0e8224c2dea1d91405c85f0c104616130429833b526aa0a5b0b93ad45479d993558400859ec19f61da7563c98afdf7c1bd5584498316c2cb6095b0bad8b84414b61e5b0aad87d6c16ea09910ec88759c102e0ae70553a02e43c2617c3661c6a556b1ae2e6d0fba85cbd9c12a655062d8256c14b6155b0bed856ec2c4e16bb7724a6525d4921ef3103282acd9e72ff39599c821556e71a6558400857c52b2aec550baa881942ad60b6b0fb582acc2b6617b30479857cc176608810ba087cc43b0209710668878241422ff14f62ac224ddf2a90550f0985f0c10a60ced742a87e442fb6083b052d8556c2e4e1fe70bb3beb83d0ab1df1057087b84b90e1709052d8589ccca190558400877c518720ae10f70876042e120aed0fd8af5c3df2b0801065d82aec2d760a5b0f2d8556c2fb60a3b04c38271c3ace09e70afd87e9c102e08a70fc882b8581921d8166ca8784da0722fd10659826cc156615b30bf585a6ccbe67af32e2fbea239b2b08937d70ba25410a66c250b0a6565610020811058885c443d221d817f8aa1a55832a1df10b84830c5aa2a8d09062485bf43f76409b0fad85f9b832b15f1065d8296c19f60c990b7ea34242adaa51505f8920cc15660cb304408bf443e62f9190f4161a5610021df10b0e8224c3c821fa906a0ab2543c26d1d10f9ea72542e120cbb055d8296c3cb609c7040b927ccb4359c95bfa9aa1641891ac958ef88224dd12a17090624856ec3b760bbb052d8796c2ab617270ff382d9c3b8e8094f44ac224c19760abb0b5d8296c3cb6155b04e38759c102e08a7404ad27cd9871ff158af8858743e2608930baa8295440ca156b0eb582dac3ed60ab30f59856cc2f6608f3043985cac2be6169b05d9855d41102156d0f98889d412e20bc10aad8334414d208a70f0487db413260c53468487fb410a61fa97084ad45616061e5cea8ac7c251a12156d528ac20449a161f3105988d703722bee1505ac85d64171e1eaf065787ffc155e17b7064bb785591921daf0459878bc3bae15af4bbc77856165e15af6d827b856171e1eaf0ad785edc85a20c976b0ac32bd2c2b1d8f04d78225c2d5e1e2f4e7287e54176ef4150497a53959192206505de82dac493e15b30b4d8a0941a5e1daf045987dd5cdca1e0f04c6878a4135ae0d96c227d05614e2092f6a0ae539591920bbd1032831f43f7a156b0eb582dac2ed61f6b055987acc2b661db30bd9823cc2f160ccb0be58286c10e60c0b0b858792c3b5615f30b4d82e2c1766373114128bf441a5e1daf0459b7b95163281e5056682d543f9a08937678822bdcdca1dd74e9885c942bf20bf955ac828bc185e92e111ab8556c114e176742f283495008a17850629820bc10a6fae10676904c43fcd85e58af887c4c11260ac50482834143c12)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xaaf04978225c3c5ee7d5569a87e5577aa0b2d06568783c2d5edd350ad782095a829dd35845787cbde8b2b9c4d69ae54d5ac2a0abf04c785ab549ca17feca9ac356416b217590b12878943d8a0bc5041282cbc2d5a08ad06968775c2d5e15af0ed787f3c105e7fe90f07822bc3e5e0929258988805706aafd520ab8f6342fb60c3b052d82d6c19761687491a8be5c3ad62be5729287acc185e170b0f25832142f4a09454bea828bb246b15f10ef89b11c7d1a0d1b044d82acc2f66158b0b2585bccd986d9c5061783364190a17a51cc6825142e120a2f0f84adf53706ba03536238fa35edc22c8b058d8226c3d6617b3068585bcce9b61da8d01acbe5c3ad62be5729287acc53ba170b0f25a5f535fab1f2113f29b30c5f2e7706dbeac78241346e858cbeac268d49f1e7d584d687ab577aa1f3f1a68ae71377abc8c90ed776f56112e1eaf065782e3c2f6e1fff05578775c12520c970f17824bc2b5ed61506ac82d642eb216250f6282f14104a0d2f04d7b1754165eea4554d2ac75499b5c5d5e464b27543b5e15a50b92832942ff29ed5124f7275791921daf0459bde6363ab092f5c8a82de43d4a09a50ad285c94194a0b8f0bdba7b56192e1dd7065790b443d5e1e2f0697a1b543f2a15af4b0a82d65360986d58597b23242d5e1daf0afc82fe42b5e961505ac85d642c4a1e250f6282f14145e0c2f0fe7820bd70921dcd4e98822bd52aabd555c6a8239c46ae0a5b05ba85bd413221d91405c8208d26a9) (ReplayFast.packedGroup 0 0x3b1e0bb70b17b6f54159a0b8f064b85edc195e0d2f0f57826bc3ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 2 ||| pos 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| pos 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| pos 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110)) (b1 : f 1 = true) (b2 : f 2 = false) (b8 : f 8 = false) (b20 : f 20 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b55 : f 55 = false) (b56 : f 56 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b110 : f 110 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 16, 40, 65, 79, 90, 99, 110, 113, 168, 193, 206, 220] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| pos 8 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| neg 49 ||| pos 55 ||| neg 56 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 4 ||| 2 ^ 16 ||| 2 ^ 40 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 220).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h40 : (2 ^ 40 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h220 : (2 ^ 220 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h4, h16, h40, h65, h79, h90, h99, h110, h113, h168, h193, h206, h220]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R0.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L1Data.link m sz extraU0 extraU1)
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b2 : CertH5.Sinz.extAssign p w 2 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b1 b2 b8 b20 b32 b39 b45 b49 b55 b56 b84 b96 b103 b110


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
