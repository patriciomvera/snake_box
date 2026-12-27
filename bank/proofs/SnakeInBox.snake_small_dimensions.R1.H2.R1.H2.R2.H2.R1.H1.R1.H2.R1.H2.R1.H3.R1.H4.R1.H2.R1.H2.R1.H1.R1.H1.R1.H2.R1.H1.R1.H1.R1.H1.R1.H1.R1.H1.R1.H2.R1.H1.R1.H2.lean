import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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


namespace Packed34Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,true,true),(61,true,false),(59,true,true),(59,false,false),(31,false,true),(7,false,true),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,true,false),(61,true,false),(59,true,true),(59,false,false),(31,false,true),(7,false,true),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0


namespace Packed34Bank.R1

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(49,true,true),(31,true,true),(61,true,false),(59,true,true),(59,false,false),(31,false,true),(7,false,true),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(49,true,false),(31,true,true),(61,true,false),(59,true,true),(59,false,false),(31,false,true),(7,false,true),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (49 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R1

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866109059))) (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 13087563907)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136398098442)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))))) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 96217938911367))) (.fork (leaf 113810124955783) (.fork (leaf 120295719893927177397289094) (leaf 1187857))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697059469) (leaf 114910844559503)))) (.fork (.fork (leaf 114910844559501) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371656237074) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 30238650343447)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782145159)))) (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 48929945329673) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929301) (.fork (leaf 119307280507029) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 12550627475))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 55528357404677) (leaf 55528894275589)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125905692565637) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))))) (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))) (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128104984289447) (leaf 128105521160359))) (.fork (leaf 128105521160357) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847)))))) (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 96218744414351)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65424633258023) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 100617327796375) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 106115288604825) (.fork (leaf 1531963) (leaf 67624059232283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 35738221912093) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559217)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 55530505150469))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 125907840311429)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 98531217821732469624815622) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 118211393151111) (.fork (leaf 1646665) (leaf 99135754527527676485877828))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 128106595147973)) (.fork (leaf 119311039013063) (.fork (leaf 128107132035271) (leaf 119311039013061)))) (.fork (.fork (leaf 128107132035269) (leaf 128107668971721)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 51132458688581) (.fork (leaf 59929625469003) (leaf 51132458688525))) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 121510062301381) (.fork (leaf 130306155323589) (leaf 121510062301325)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1695823))))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 61029271330891)) (.fork (leaf 61029271330887) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131405666967751) (leaf 139639713752531290929283214))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777)))) (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 140244250521373594172883144) (leaf 1744981)) (.fork (leaf 121510330785989) (.fork (leaf 121510330785941) (leaf 117112149942421)))) (.fork (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 122609976631495)))))) (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 135804653068487)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526963769429))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 119311441764505)) (.fork (leaf 119311441666201) (.fork (leaf 119311307448473) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767837) (.fork (leaf 53332555702301) (leaf 105181121517887267174711324)))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601313436) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 122609976598687) (leaf 140202699579551)))) (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (leaf 53332690051105) (.fork (leaf 53332690018337) (leaf 53332555800609)))))) (.fork (.fork (.fork (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 57731139264581) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 56631493189671)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 128108608430249) (leaf 128108474212521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616)) (.fork (leaf 147498100659037338361987240) (.fork (leaf 147498100659037338227769512) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 62129722466349)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999))) (.fork (leaf 62129856897103) (.fork (leaf 69826572574799) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311710749391465442230446) (leaf 149311710749391465442033838)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856913457))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 139104664461525)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511223) (.fork (leaf 113039213249465437307715638) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 66528440393817)))) (.fork (.fork (leaf 66528440164409) (.fork (leaf 66528305946681) (leaf 66527500640313))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523833459)))) (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816699)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))) (.fork (leaf 141304224768245) (.fork (leaf 141304224768237) (leaf 139105067245789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)) (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 154751987681179281534091488)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4366867)) (.fork (leaf 4243717) (.fork (leaf 4227337) (leaf 4260105)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4342025))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (leaf 4342047)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4243773) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))))) (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4358527) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4407687))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456839) (leaf 4473223)) (.fork (leaf 4505991) (.fork (leaf 4407695) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))))) (.fork (.fork (.fork (.fork (leaf 4522397) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))))) (.fork (.fork (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))) (.fork (.fork (leaf 4456913) (.fork (leaf 4489681) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4522453))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4522455) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4456937)))) (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4522485) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4440573) (leaf 4424193)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))))) (.fork (.fork (.fork (leaf 11543863340) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139)))) (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))))) (.fork (.fork (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))))) (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476))))) (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 15772008494))))) (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 15772057652)))))) (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 745539))))) (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 13422518344)))))) (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 1925211) (leaf 1925339))))) (.fork (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235)))) (.fork (.fork (leaf 469803011) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 40133315338247) (leaf 40133315338245))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926082057) (.fork (leaf 79791760605869320014209028) (leaf 110511187370117)))) (.fork (.fork (leaf 42332338626565) (leaf 42333143965709)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 79724190736521) (leaf 97316510998665)) (.fork (leaf 15944596496389) (.fork (leaf 46731190542357) (leaf 46730922074117)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 83417800140907063963435012) (leaf 83418980840614172431630340))) (.fork (leaf 17044108140551) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279848181778)))))) (.fork (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 13745439023113) (.fork (leaf 84628054144109948558278664) (leaf 88520954912905)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 3959676955) (leaf 6107160603))) (.fork (leaf 33537051025429) (.fork (leaf 103914386186389) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 24741763391493) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 56628003282983) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 88858040197222780681601030))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952419553314) (leaf 22542605918217)) (.fork (leaf 57727112241189) (.fork (leaf 33538124898341) (leaf 33538124849165)))) (.fork (.fork (leaf 59927477723173) (leaf 90673421184014633310388236)) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 1482805)) (.fork (leaf 64324987412517) (.fork (leaf 64325524299813) (leaf 34638307680279)))) (.fork (.fork (leaf 65425170161687) (.fork (leaf 93696104730989123407757334) (leaf 1548349))) (.fork (leaf 139101174472877) (.fork (leaf 96114251522628260181950494) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 56630151012359) (leaf 57730333745223)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 59928551710789) (leaf 42336231399437))) (.fork (leaf 59929625468997) (.fork (leaf 51132458639373) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 52232104534031)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 102762089264516544363790356) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 53332287332377) (leaf 53332555767885))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 6644326435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 110016824868412175078228012) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 62129856946225) (leaf 62129722695729))) (.fork (leaf 62129454063665) (.fork (leaf 66528305913909) (leaf 112434676543674628493180980)))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440393833)) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 8523833435)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 141304358985975) (leaf 4342019))) (.fork (leaf 4210951) (.fork (leaf 4260111) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227357) (.fork (leaf 4292893) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4292907) (leaf 4358445))) (.fork (leaf 4260143) (.fork (leaf 4325683) (leaf 4276533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227389) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4276549) (leaf 4260167)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4342093))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4243797)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4211047))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4276597) (.fork (leaf 4325755) (leaf 4260223)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4489631) (leaf 4506027))) (.fork (leaf 4473303) (.fork (leaf 4538839) (leaf 4424165))))) (.fork (.fork (.fork (leaf 4522487) (leaf 4555255)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4489729)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 12214951990) (leaf 11678146606))) (.fork (leaf 12080144436) (.fork (leaf 12214362166) (leaf 64))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 3 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 3 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 3 (by decide))), (sz.lift (by decide) (m.bitC 58 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 63 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x77b037b40bda09ec01ed87bb03bb40dda1aec0aedc05d839da0ced02760476c01d83eda0f6c076de1b6c0b6d01b6875b035b6056c096d00b6879b039b703360536809b438d818db02360436801b07eb7c1f580f5a1bad05d601d6c3b581b5a05ad04d600d6e1eac0ead035686ab02ab602ac1cad06560256f0456005687cb41e580e5b0d96059680cb074b706960296824b402583c5b07160316828b008b7e1c2c0c2d0216820b000b61fcc0fcd03e686f302f3701e60ee6837340b98139b00e60f6683b301b3786b302b34059a1ccc0ccd813302334019a1f4c0f4dc0e98369a0b4d01a60ea6c1a980a9a094c014df0f260726819341498049b0e260626811341098009b87e303e340f1a1b8c0b8d80e3076341b180b1bc1318031a1e8d07460346c3518151a028c1c8dc1918091a088d00460f86c1e180e1a1b0c0b0dfc06183a1a0d0d02860486c02183c1a0e0d03060506e020c1c0d0606810302036000c1ff507fa03faf0dfa05fa80fd43be81beb02fa04fa807d43de81deb81bd06bd415ea02f41cf5833d013d411e801ebe1f740f7503ba86dd02dd603741d7506ba815d025d700ba0f3a839d40ce814eb013a0e3a831d011d7821d001d43f6a0fb407b586ed02ed407683b6b836d016d4136a01b41eb583ad01ad43568156bf015a0e5a832d40968116b005a0f9a83cd40e68366b82cd00cd43a6a0d340535824d004d43c681c6bc0c68146a02350e1a061ac0868106a00341fd5c1fa80faa1bd505ea01eac3ba81baa05d409d5f00ea0f6a83b540da835ab056a016a8735419a809ab8235003543eaa0f54075586d502d5406a83aabc1aa80aaa095500aa0f2ac1ca80caa0a540255c38a818aa0455042a002ac3f281f2a07941b95fe0b9403950eca836501656099401950f4a83a501a570d4a054a80a543928192b024a044a802507c5783c501c54362a0b1403158745034540a2a09140115c3c281c2a0615050a010ac3828182a04140815f000a0ff283f940fc837cb05f201f2877941bc80bcb8279007943dca0ee406e586b902b9405c839cbc19c809ca08e500720fb2c1ec80eca1b640b65c06c83aca0d6502b204b2c02c83cca0e640665f82990099438ca0c6404658219001943f4a0fa407a5c3748174a03a50ed206d2c0b48134a01a41ea5e0ea406a50d5282a900a961ca40ca502528229002970f92079281c943648164b01920e92834901497c1248024a1e2507120312c1448044a1c2506120212e082400250fe283f101f161bc40bc501e20ee2f06e202e28271403883d8b0762036286b102b1701620e62833140988118b00620fa283d101d17f0da205a280d143a881a8b02a204a2805143c881c8b819102914048a1c440c4581110211400883f0bc1f080f0a1b8505c201c2c3b081b0a058504c200c2e1e840e85034282a100a161c840c8502420442f802107c141e0a07041b0582c100c143a0a0d040505c1208020a1e0507020302c1408040a1c040c05e04040805000287fe03fe607f81bf905fc01fce1df80df902fc827e007e61ef80ef9037c0d7cfc15f005f21cf9067c027cc11f001f21f7907bc03bce1b780b7901bc875e035e60578097900bc0f3cf073c033c829e404f038f3063c023c821e001e70fdc07dc81ee43770177301dc0edc836e016e7c137003721eb9075c035cc3570157202b90e5c065ce04b808b9005c87ce03ce607381b39059c019cf0e9c069c814e4127002730f1c071c818e028e7011c0e1c830e408701073001c0fec83f601f67fc37b017b203d90eec06ecc0bb013b201d90f6c076ce06d81ad9056c80b6073660cd804d9046c006cf0fac07ac81d6436b016b301ac0eac835640ab012b38056079641cb206580a5980960716418b008b3e085800590fcc83e601e661b980b9901cc87660366702cc04cc806643d301d33034c0d4c82a600a6787260326409320898009987c603c640e30363382c600c643a320d1805198246004643c301c33f030c050c8086438301833020c040c800643fd01fd381fa06fa417d203e81de9837a017a413d003d3c3dd01dd206e90d740574c05d039d20ce902740474e00e81f6907b481da06da60b6803690eb406b4f815a025a402d21e680e69819a029a404d21c680c69c08d010d200690fd407d4c0f5037520ba803a9e1da80da902d4826a006a61ea80ea903540d54e0aa802a90e54832a012a608a800a90f940794fe07281b29059480ca074a60d2805290494804a078a707140314828a40450385306140214820a000a787f203f240f921bc80bc980f2077241b9205c809c9c03903d920ec903640d64c159005921cc80cc9f02640464803243e901e9303a40da482d2406903a93835201524129201481e4983920192414900493c38901892044904240024c3f101f1207881b89c171007121d8906c402c4c131003121e880e89f81a206a24151202881c89832201224111200881f09c1e100e121b0905840184c3a101a1205080909e01081e09070481820282602081c0906040204e080800090ff883fc01fc61bf00bf101f80ef8f837c017c413e201f01ef183bc01bc435e20af002f1c39e019e204f104780078c3ee01ee207701b71e0b7003710eb8835c015c6097001710f380738e06700a710138871c031c60470087100380fd8ff07d803d886ec4176007630ed806d8816c41360036387ac03ac40d621ab00ab180ac072c419600963c116001621f3107980398c3660166203310e980698e053009310098878c038c606300a3101180e18f830c010c4106200301fd183f401f4437a20bd003d1c3ba01ba205d104e800e8c3da01da206d01ad1e0ad002d10e6883340134608d000d10fa807a8e07501b5105a880d4075460d50055104a800a8fc3ca01ca2065105280128c38a018a2045104280028e1f900f9103c886e402e4603901d9106c802c8f04c800c887a441d200d230d48054880a443920192381240224401221f100f1181c406c4416200623e1d100d1102888244004461e100e1103088284008470e08060881044102000230ff007f081f806f8782f800f843bc20de005e18278007843dc01dc381b806b8415c202e01ce183380138411c001c3f87d803d840ec21b600b6180d8075841ac205600961c02c03cc20e6103300530c04c038c20c600461e086000610fd083e801e861ba00ba101d087680368702d004d0806843d401d4303500d5082a800a87c3940194204a104500050c3e401e4207210d900590e03201d21069081480248601201e2107100310f0510011087084184008430410001087f003f0703e00de082f0407803b8306e002e0827000707e1ec00ec1036086b002b0602c01cc1066081300230700600fa083d040e80368305a001a087500350781500250402821e400e4181900290404803883831001104108200401f8183e001e0437001703e03801d8106c081600260601801e81074081a002a0701400e40832040900110300400f8083c001c0786c002c0406021d000d0181400240402003c03838001804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2fe984ad838ea6fd30b2905be87c0c78d217270f9387cc416b61f5b04b88301c1b7616d104c28b1c27dd3175d12e44bba610a20ad119548d14275d3384905424aba610160d2a9974c7f64107238689e74c300416fa09c30bdc8381478920e409874c310c3e0520e984b885f44642209449bb4c300416fa17e30f5c826e41c820e5b04ad838ec3ef60dfb04d3825c41c0a08a30fa28310c3f0926698bfd87d6c1bb52a6985b487d54170922698b5e82c6278d30c0105be82f642fb2386987208a1a63e063069856d85b6c194d3fa9860082ca42fc609bd0ffc87dec11f60cfb04ad82d6c3eb60e5b0bed87aec100e09db0fdd834ec3d8e2329072087cc4615132a986ef8246c14c6080b069582a1249531f031c54c38ec12b60b269854c25c42ee222290b688274416d20a1d0424823b418c12329860082ca42fc609bd06688bf8412e21f710fe085ac419620a1d05b4832b43eaa0be89914c7d54188922298594825c4138a16d10fea82da270530d3b0fb84a0a6142a0b93041982a941536080b055549f2617e617f305854af262eb20bd904b782214190a0a6305a849726144631c89ce4c281453932c3115a44c72616fa32f11824825bc2f8a2a4915a4838143ff209c31e64cacc459930c01059482c9c3e4e0ca704ad87d6c2db60e3b045d836ec15b62e4895a4c300416521f7b067d82bec12b61f5b066d8396c3d760d3b0b5d8b9261c820e290494827047a112a498bac8c92618c634489124c7dec14093c49872d8b12612b61f7a9a24c32141a26384986958202c123530498600835f46bc22d091c448ca2417b20dd9072087c7c1cb6095b045d824a42fe20e5d050a8c3841556080b048d82a6c75130d131544c3a0c1065328985be838143ff209c315984d2262d5617f3064d4e22618020b29059387c9c194e095b0fad85b6c1c7608bb06dd82b6c45c13d0987048e3825a1317e305e2822d41bde33f1070287fe413722a0904ad8269c110608a29504cecc416f93209860082df411760cbb055d8256c16b61f5b072d87aec164e09db069d839043e060e4317f04cfc618020bd906ec839043e3e0e5b04ad822ec125217f1187082aac10160a9b072e8abc6172608329978c2ca416fa0a2116188e1c448e20bc50be2837bc12de1eb90f9887fe4140a09710bec85b44130a327104ad822ec1c52084905b4826ec1b760b5b0fad8301c3e4e16c5056187c0a64e30b290f5d8201c58e30b690fea8331248e326111fd84e1c61a761f5b055d881c612920e289fd8c25c410a228b10ffc85d644b62096f0442834ac1016091b19d0496c6100209d106ec8377c3e3e2411070d8246c2fe6080b05f98286c17020df5043182e4c108524b185938e2c612b608ba9458c300416fa17a10bdc8bcc61c5208bb1398c256c76630b271598c220c3e05333186008db441c8226110bb8825c4183a085106ef890441c36091b0bf98202c16560d2b055589f4470622c318fbd88b044863095b0f5d4e0c63ff2175919e88221412de0a1506ec87c7a4fa30b390f5c8ca441bdd33d18bac8221412de25511870837bc2fe23291049482ce41176251105024db464f820c1d06ef890441c3617f3059585aac40a134d1860082df4178a17c506f7825bc6bc22551072082b6c2db60ca7188883814140a17d904dc87c0a4aa30b290f5c87cc4140a0971188885b44164e1f2704ad87d6c11760dbb1e28c38a410920b689a28c334415a2096f06ef85f145d81205185be8396c15b6095b0b6d822ec3ef60ca707148c4441b120e05050282ce465220def04dc85ae447c21f03042f8379410721f1e9948c2f142dc60d449e48c30041c760d3b16c08256c3eb60e5b059382aec19f631110714824a4140a17c10bd0839027a230e8306094b4465c220e409a88c7dec3ff1251184ad82c9c622129118bdc87c0a62230b7d0f9185c8c3e052e118f5c87fe26c231fed1420498463e62341106f78c846165616e30bf98b0461c3609129a08c5f447021241184318344a70231f3106f785b8c2e8920118f5c828127fc3095b072d4bf8616520cd10610825c41c1233e1865882da247c30b390b5c8399410bd35e1860082ca43ef60cfb057d8256c3eb60cdb072d87aec1a7616bb116088b861c52092907208382419a238e185b48386412e130e18bac83764194a1f1e97b0c34a418660add0b6e829f256c30e290494829247ac30d0905b44b58610020d7d068882c4459021fc518d082e0417e61ff3060585fcc10160a0b05e58386c1b96174b12d0837b416460913068985df41b0616f9067c82f942dc60ab899d0c318c1a2523a18694830cc1a660b330bd4496861a520a7f0f6f85ea26343080106be85dd43eea08df059f8d004558217f3073548a8618023721049482aec2d761f5b066d834ec3f0e1f7105e082f326e430c0104e087f0456431f711c1082f3246430b290fb885dc43da2173105b44e48618022221071482aec2d761f5b066d834ec3f0e177105d08373244430c0104d087e846843177106e68e0861a7628218fad85e1a60430c01071d822ec2ee209a1071449f061cb6175b04ad87d6c1c7608bb06dd8d7061c520929059487dc42ee209e9070c82da25d8309ed05318344a4d830c1d040682f3255830ded05918393245830c010594833ec15f61f5b066d834ec2d760e290494826841092097104f482da256830e4906dc838a43ff216bb066d82bea4a830c01072d87bec100e0e41058287ee43e620cc49320c24a474830b7d045d832ec12b60b5b05938276c3e060b0d06104a10618020b290bb887dc411620ab113c0c2b443da22b81872082da42eb63d818fad836ea5b030b7d071d834ec12b61f5b0593833ec1c0a1ff904e187c8c3e053a8185be828cc134617a30bc285bba590308010694822bc155e0daf05c085ea418160a0b0ba54dc061a52096f067785ea256030b7d043282e94148608a50f818341c19b608a69480c2df41cb608db056d8256c19b616db05838341c194e08a50f818290c2f4934018400834a417e60d4b05c0832fc2f51) (ReplayFast.packedGroup 6 0x1fd105c04b436710a081a9a86c282c1d35250d85318bb0412a2091b157483a127c1b0e0d06104b83616360e0b040d498361d363a0d850587faa541b08f9069085be2441b1f5504224f0361a4a0e049606c256c1b0d340d860082ca4173e31950baf4c0361a520c33074a826541b2a0b95064b83a5c196e16b704a782d3c11be0cdf041f838fc552a3135041188ad4115e1fc51d7ace9d465e92af58b848308265eb0c0105be8bdd412521709072082b6c2db60ca71598483d674ca0bf29fbac25041c812f75860082df411760cbb04ad82d6c1cb60b2704ed839043e063c7904a18390c6cea0c209f3ac30044f020b289b3ac30041cb633149d3ac2884122a1eed130882df46f6a0a2506f78c1d45e61287585f982e0260eb0d8907248217c2e7232349bdacb6d4119a3bb584a48aed61c520c61045d8256c2fb52db5860082df46042177104ad834ec164e1f5b0f8182aec2f0e0e43071487e843d9922b5860082ca41a4a3c910f768c444164e1f2716648256c3eb61781045d8c0841b7634d10714830744c22084906ef825c44c6a0b68989acc7546c6a08af06928e7226c6b1fc5151a498d610a216d11d524a8d6606a2070991ac20041cca16ab0f5585fcc10160bcb0ff98b392606b0b7d045d85aec12b60cdb0bed82c9c3f0e1f0313608377c13da0d231308825242f1a0c6098eac2df479920dc50512824941a4a0def04b7822bc6caa1f3907118245418020b7d1aaa825041c820e5b056d8256c2db60d87065387c0c4d820ddf04f68a3926aab080105c082fcc2fe60b0b05e58f9562dc22e55846c85be26cab0c0105be8be54117616bb04ad8336c1cb60b270fc3839043e06090d13608d85417992f958714824a41b123d951b4a839946d4a085e9ecac300416520be5040a8217c3e3e319586248242416122b80974ac90c416d1369584d58282c2e563290954ac300416520b39118a8b054144a0d2504bc82dec2ef6095b05ad822ec1ab609bb07148eb94125133158b8483902462b0c010bd0838a41176095b05bd82c9c582a0a25069288b941cf1361586ef85bb414c632910b7182cac6cca0e12960aca714115e1fc5048a8348c4fc930158594838a412520c49070482da24fcb37250607883941c760d3b04ad87d6c1cb61ebb055d8c79253cb16e1057c4c7963eba0c010594838a4125217a11d72c39041c1232e5852482da245cb0b7d053c8acc259cb0af91a12823e249cb09651a4487f4a51cb0a631872c2364689120e58f768c494554a0af9047c85d6464ca29f90400830741bbe2c250490899941cca085f043c837bc642232909b32c5fcc1c3526658b558e9962fe60e1b12084c99616fa08d904b787d7459921f030600896941c820cd10486883a41bde2ba50b84824a2574b08bb065d8256c16b61ebb04ed8bf824b4b0e5b06ad8256c16b608bb0bbd835e46d4b0d490fae838a2754b3bc504b74aa963f960a0b068d8344c10c60c6306ef825bc514b0c1d04e887dc2414b081d0b5885dc25e4b09430f814dc9610020c990b5a82eac3f5617f3050582fcc3f960af91c92c25843ec20b809892c300414420da10bb8830741bbe2c25047c87f2c14160d1b12084b096484a24109a12c5d041701242584008386c1a3617f3050582fcc3f960b810ba082be2778b0a631d748bb02678b0d49071448f1616fa17e30f818328c164e095b04d34a71618020b7d06118811413f209c318888b604164e0ca70f768256c2db60adb112288d14178a17c506f7825bc3d720e410668825c419621f4515ac48d164cf20c1d0b668377c10c60d13070d82c6c2fe60e0b0595821ac4fa216b5166483264181d2245845a834543fca267906078217c2d9a0db916644811668f230851342828543e3e3d85070289ae41a2a0c0e9ec2c5d64630a083904ad838ec3dda280498c2c2df41cb60b27154287c0c4d0b0bb90ff28217a550b0c01061c820e41c821f1f06dc8379410bd3885870582c6c4821308586008dde42eb23af90607887e43dda08831402826e42f720def1074837041c820e5b0bad8256c3eb608bb06dd8a8146492096e9502c2ca41bb216d10f8f82da450520c5d1c02c29241c51280585be87c0c194e16db056d899e4183a0ddf04318344c68920e1b04b785fcc78d20b2b13e84a7e64cf208dd13e0487e611ba3c909f7cc20e43fb236f98f8185ee41c813af9864c835742d6a17ab0fd58202c14160d2b074d820cc1afa282907418bae43e3d377996c0838143dda1f7b04ad8396c4cf20c1d06ef89ae4181e0c990b5a8218c7cf3086b06898382c16352679860085dc43ee20da107208f1e619a22ee904b74d1e618020b2905e285f141bde096f0f5c826e478d22d81070287dec11f6095b05ad8396c3d760bfb07208334412e20cb10fa28a9a25d730c8506ec825ba4d731f5d14e44eae63dbe0ded1f748303c1932095d1d1c8288c6272080106be82eac3f56086b0bf98282c1c160bf306b582c6c1a26098306a6894e61ac208e105c04a4e654921ff8989cc34542d692139858d85ad45c730e0b04354d8e616d20cb119384e8e616fa0bc50be2837bc12de09231dcc87ae413723c69172c833446fb22731071d4df6616520b7d0bf1826f412e21f710b58832c43e8a2b5904ad87aec188e0b2705b4820b43e061f5505c282fec2ff61ffb05ad87d6c2db608fb0b638376c3e8e0e05050e8310c1c860c2106f482eb256b30b2905be87dec1bf60e050fc282e1418861f550f8182da47cb33d810f934b96618020b290bf1826f46ed20e4104e885b441cb6175b04ad87d6c1c760ac706dd82da4196217710fd68287277333f1911cc890643ff12399860082ca42fc609bd0fbd833ec12b61f5b072d85f6c3d760807069d87b1c1c821f3104b885dc4445209d10b688287416d208ed104cc5d2418c13f19859485f8c137a0bd9066887fe43ef608fb067d8256c16b61f5b0f5d8276c17f60d3b0f63825c43ee216b106588287416d21f55062282ab468330c890610490662eb20dd9141487c7a60330b7d0f818e2a46fd1)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a889431c2ca417d62aa30bf985b8c1a96081f12d0832c44b1933a384ad8221a47470c5d1e918b68e156a35a39b468968e1a9608cb0bf98242c1c36085b1751c308c4af936a38611820cc116a257c9551c2ca417d6081b0bf98382c1a961f6b057582c6c2f9a176d045e896842ed20b6906588207c178a2323937e8244a7a470c3316e18d88c17d617f30fb582bac173617cd187e85db26c470b290619839f43e7a08bd0f998e9f410b617f304858386c193608cb12d085da416d20cb10bae8207c1a1e0bc506118a0741c252dc3869482ca4186616e306718207c3e660cb105cd8216c16d217f3048585da417d608cb0bd4822f41cf924c398268a29271870c1d0fb84a30e18fe0e7f04ef8c1346c212f43860087aec1b76095b0fad87dec2eb626029ea1c30cc1c3635438bf98a9f24a87086319214e50e1c360b1b0bf98382c1a96081b1b46825f24c870a2304318304a54870c3d17364c90e14460d129121c2ad46d1a2f8304894d10e2fe6084a9221c34a418660e9506ca82e541846204497c1cd9941a953783873e825f4117a300295c1c35f4156a0e1306418244a5b0716d105b44d60e18020e3b069d8256c3eb60e5b067d8980a5d070b7d1e3487c0c1c0a2c4905934ca0e186622839f468384a79070c01040282f641c820e5b06ad8256c16b60e3b0603825c44e07098506624ec0e1c0a0a0504dc8f1a246070c010fbd833ec12b61f5b072d87aec1a763e029081c5c442e7d3e0387208c13419a209709301c86341c813a038720830e43e0532038b88821da4407304d04b84f00e184a0e2506374d00e2e220d1106874e00e192a0b1504074c00e1a520c33061e8cdb25ffb1eb907204dff616b60bfa93fec200410e21ee9056482d0413c13dfd84bf8307464f935fd8694830cc117a336c94fec29f41a5a092d07098bbf62eda36fd991e8386a4dfb3b7d06be4ebf610020c3305f987dac15d60b9b05c085f3416420d6d187ec7cf43e6520fd8400834a410620c311f6649df67d1a0c329dbec320c1c252b7d86c582e2c2fe6090b05cd85c6c4afb0c331cbecfa341225297d85948366413d209289f3ec34a412fa08e906e4499f63d8a091e9d3ec30cc54fb0b9b0f994c9f66d9a256d0428892f418ea0a7518de82b4449da3e7517c685dc42fa20cb1048f85b8c3fea0b5d1edec7b34179a1f0d04118244c611a0e1a98dec30042f020b5d12768ae7418020ba11f4e8bfa42ee122bd927687b32797b17e306c38269c765924bd984e8223c767a368d06a5827442fe616ef070d8acb2767b0c01059487d7477ba16ef06e882f44447a0e9905b487aec1b76095b0fad8361c2eb62c3d07204a8f63d820b80991ec5fcc15d5223d99ce8d0f4587b178d15ce4d0f618020b2907208396c2eb6095b0fad822ec1b7627dd9972838a277bb0c01059485e6415a21ed119ce8cb744f820e4118108256c3d760b691190821241a760e290fad82aea65bb0d25051285ebc123e28dd04118e3763fea0bcc946ecce841c36091b068d82c6c2fe6080b05058382c3e5616ab069587f2c10d63b9d04ad822ec12520e2906c48f1743eb20c55040a823e4110a0e450b5a4f176164a305d1a06833542e720be507324c17614420e490baf833542e720be5191a4ee767d3a2b9d8ffa87b32673b0c0105948361c3f0e095b066d8396c3d7616bb1e28839027d3b32ed06004ba76651a0bf29b4ec200417e60b8119d08388462d9229d86008303413820bcd04948e2763f0e289d866d85aea613b0c991f0e8987479da1ff51826826643d763e7504ad8361c128e1ead0fee825f418ba178d0f66484765d1a0c0a9f0ecffb46c392e1d9736839f26c3b3a1d130ec27442ddd3a1d85688b074783a2ded0bd74f0761c2a364c960ecb7b41a4617ae920ec361c703b3fe107204a0761afa0d1506ae8aa227fdb09d1056885bbc5bda17af1ab682fcc2fe60e1b19264b7b618020d250ffa893b41aba3ced04be87f743d5a094705ae8256c3d9a32ed872d88bb62f1a0e409e76c206c1c160b1b1596493b618020d870bc38256c3eb60e5b0f5d834ec46420e409db6c22f43e7a336d8bd487ccc1196090b042d4d5b6724a080092b6cd4b46e5a306c94b6c2b8c3e65316d8bd8885b62e36090b05c54b9b61a520c3306a582e6c50d92a6d8400839842ec20b809e36c36b4179a0d4705ad82e1a70db243118264a1b6719a17a89836c7fd41b5a094706a38256c16b60e5b0f5d824ec19760b8711568223c609a1f710400834942f5e0d230fb0825841702092505f98ca342ddd22ad8594823743d9a28ad1256c3a641b320b689456c30041c5209290fd08cc525e5b08f30b5a4dcb618ea0a7519964ecb619460bcc9596c308c6741332d8fb8824ec16b60d4714264d4b6645a284c9296c25242f1a179c9496c2d6c1975312d85fd884b616b608fa9f16c388c4d992e2d867d828126c5b39211cc6498b610363a2d870582c6c6741322d84a38351c12b60b5b0f5d824ec609a1f710492834942dde17af06918ef324f9b0e1907144ef36122a364c95e6c272410320e7c91e6c30343fb2088906104d73618020e05050287f641b720e4090e6c342412513ecd8bd483144170136cd85308dd324d9b0d7d0ff58206c14160e0b0fe582c6c2df224cd86c18344a719b0cbd0f994a33617161fb10438829441ca2230c9ba6c3004162217110bf083844111e17af0720838541cb6095b04bd837ec449a16ef07118d93667420d1b050587f2c5ca9324d87118ce82449b09d1049287e14108a0d55049c4e136716209289426c7fd41b59304d85948266417320b6897c6c30041c76093b04ad82d6c1cb60d4707208b636181a0ad106d6496362ed20b689cc6c30044f8222a107204863617b20e049f46c338c3e652e8d850587e6a6d1b0d290f8c822642f512a8d86a58ca362fe60e1b19d04f2361856090b0bb54d2361d422ac09246cd4341a35388d853e8a236117a17a89846c5fcc3ed60aeb0be682db26e1b0e0506028309416f12b0d8405833aa661b0e2105c048c362f52) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3abb85948208c62220d13059387c9c1636095b0fad8382c11760dbb04358e0ac142a1f1f0f84892b41251333b8691824541a26382b171c82c6a4a770a97055b82b7c4875313b8ff385f5c169e08cf121d4d8ee13ce1797121d4e8ee11e20bb717a54c8ee61fa0c32911dc956c1a253c3b85ba82e5c1b6e243b97a58e0ee6fd60c32941dc20041afa0c4d154d8eb6c3eea08f506cb826dc11be0bbf04918b76e1a520c3306898c52c1c3617a90bf9822f415d60b9b1f46825b275b70d7d06198c36c2e261f131a6d4b36e18aa16b49a6dc397412460d1312468374a61b70c3313ad85f9c17ae094f17f549d6e10020d29172d82a44132209a919218288c4ab70e1b198585fcc19c61f3d057585db25cb72f1b174d8866c1a520c331acd82a541d2a099506ca82e541d2e0cb70b5b8337c2fbe0923068982c6c1c16086b1c1582454115e0d11104d4d66e14462d0d198587cf41cba0e7c90cdc33dc1c7e3a1a974dc5ddc107e3a1a934dc39943e6d3a9b924d8f06a55370c8f04eb8379c181e170f07078e86a49370e5d0491825f45c1a0d12904dc34947e3717991d5c4bc6e2fae0b4f05e78e86a76370801070d85c6c2fe6090b05f982e2c170208310fd84a46e1a520e1b058d85fcc1c160d4b040d8e23274370a23150dcb4345e95321b94e48886e40223b029e0dc2004186627eb06c085f9c17ae094f04e7830bc5fd72f4b1bf5ca5ac17d527eb86118d9aa77d70a0511a582ce43ebe0ad504b24b7ae45a636eb068483664125216bb1f798336c2fb2334a9b75c2ca469d60b6904a487ae42f1a1eb1074c8aed269d70b2911698ec0c16d20afb074c8292459e52f6b94e48f0326ed70b09051c821941252292d0b8348dae15762ba516b5c7d6c1a75356b842385b6c2df5396b95868246a52d717f3040d82e6c1c160b1b11414d9ae10020d13070d8246c1a360b1b0bf98202c14160e0b05f9833ac14360e9b04358206c5ec20a7d04be87cf418ba2acb18158f0ac745609e5171583a5c196e16b705a78337c107e0e3f0f6f8303c17020a2104418300416fa09150ff282854115e085f0f8f87c441a921f090514822ec2d76095b066d8396c164e1f8707208c4443e060e0d05c6827325c570d7d0fbe8cc2a4c5708f711d04e8ae70560d7d06198d72c61953c2b8400835f42eea08f505964e0ae1a522bcb06194c0ae10020d290619838041a0239cb11e58af2e1d2a09950b5a48f2e1afa0c331ea58d72e2e261f1305e94e72e100217f5045687d043da608429765c2004165a08c10f964eb2e3ece0bb29565c20041a520c9104c887cb259970b7d059383a9c3e060b8d0fe14c32e1846330a9065c22943f493f4b8712838da5e973b0b06118f52a4e97179b07328202c3d55334b857d8381246970c2512794f52e1afa0cfd1c254d52e2fea16d904214e52e1a4a35cc94a5cb3246221314b86198352c119617f304858386c10b6397c9525c30cc17961fcb0bf98282c17360d1b1cbe4e12e41ea330b0400834a419c61f3d0489829f41c36091b058d830f42fe6080b07058352c15960aeb062d836ac1436086b0bd48375415e62f0b05c08218c2fea248a9645c7ee41c923fe29245c5b4c15a616b50421827643db209549785c20041c6221e30fb64ec2e1cfa1f3d1bc14cc2e18661f3312088d9941735350b867187cf42daa0953048982bcc1c3617f3062d4d82e100216f9047c8348464170ce105c04882e18020b290f78827c414520dd69c05c300416520b7d067a82bd43f2e17b70b6f85cfc3d7e09cd06ae8361c3f0e090f04ad8336c2f321ebb0b5d8ad827de70b7d045d85aec12b60cdb059382bec3e063cf384dc8281259e70cdb0b5d838a249e716b905024e3ce16520b270b9387c9c12b60b5b0fad838ec1cf60dbb119982da42e920b1896b9c8acc16f93573860082df43e620cb11e348aecc100a1f45153983834141a38689539c91cc12b60dfb06c382e1418e20bcc9239c300416520e5b0f5d8390416d20cd1064482e144cd20c2095d9c300416520b7d0fbd823ec12b60b5b072d87aec164e09db072082da43e060cd104868d0625567171105674cace1a860c449159c7dec2df6095b0b6d82c9c108e1f0305068273241671fd519994fcce1c0a312d05c24dcce1a7623530fad826e45c59333385b488cce609a16d104b84b4ce18020b290b6882da43d7609bb06dd8256c16b61f5b0fbd8301c2eb60e410f5c89c0c10092c338691826ba686736d31452490ce18020b7d136082f341b9a1f03060687e341c8127d386e888bb277a7095b0fe34af4e171a1f0299e9c20c441fa27fc9ee9c2df43e062e8315a982c9a73a708a105464a74e16b60d4698e9c8bb4139921d3873e8fb4e3e7a3a7c9769c2aec700936d3869d88d4c6b061f5b0bdc8b8b245a70b7d0f5d836ec5e86095b0fad87dec3e4e0e05050285f645221375384e88880a4ea71ebb17a18ad4e12b61eb9112448d4e16fa0e3b069d8256c3eb60b27067d89f8c3e052153870d85fcc75f92e53866182a326ca70e7d1329c7cf47a853a5386be895f41a26091305cd85e6c19c608e30bf98202c1936089b07418374c10661fe506a94ee4e4c1a0e7c95c9ca30c609a097111d18b68c72c62c131e4985fcc1c362f1305948308c4afa0bc5040f832c416d21f551f714f24e10020b2906be8352c14560b2b053587dac15d639129789c2ca410b6090b0465896842ed20b6906588207c178a16e311914e44e4b4209050be685da416d20cb1040f82f142dc60b4505b68330c1d420a8c9609c34a4165217e90b94822f416d21f5519f14ff8e1c5216e519d1822ea4fc717d907024ef8e3dd60beb18f14cf8e14ba3ee31ef1c246c1636080b0705827ac103631e3851e829f243c70aa1050c4fb8e18020d5d068783424127a0be90bdd87eec18f6095b05ad8336c1cb60c47065d85d1c105a0829049482684192a0e410f57834343f8a0d2305d687e8c1a2539639f31822f41cfa2dc315514f98e50c60e7d0f9e8f50c74fa0c230bf98326c1afa2dc304898304c116a) (ReplayFast.packedGroup 6 0x17f30405828ac15d60e8b0695833ac5d961f2d05968d0041aa22b6f068287e0c19092b6f8b71824c42ed9236f8400834a418460d1315258386c12360d1b0bf98202c14160b9b062d82aac19d61f0b15658db3c19e216f10beb82adc1b6e0977070085c0413ae2baf0b8a8e0dc3e6d2baf861987ccc12e60ce305798294c435d25af86be85be411b21f831afb486be16fa0a3304de8397415a6350b0fdb85b841d4a1f37058882cdc6d4a0d49044187c2411760cbb04ad82d6c110e1fc7049382c9c3ece17070f8182ecc171a17550fc98217410ca1ebd0bac85f542df216e505dc830da645f09490720488be605e382f1b6782a5c1aae2bce9c17c2adc12ee2bce9817c34a41afa0c33056e85b743dba3bf7063e4af3e548e3dce99e7c386c479f17f3117b4f73e6d9e09d71a67832542e2a0c370f9b8348c6a163d4306894db3e1a5217a906a58232c2fe6090b070d8216c650534cf84008300416fa0a330bf1823c413ce17d706db838042e0209d71d8787f74177a0c2306898a92c66160e1b068d825cc19c6350b0bf98282c3e6e098b053582bac18b61f0b074d82bcc10660a5306c985d741a92088305c982cdc3e120c29045d832ec2d76095b05ad8336c1cb60b2707538319c3ece170704c38371c3f0e1f0305d982a742eaa08650410839042e1a1fe1053c87e34189a2e270fe18f01c17c53b0f86118344c5a1a2653063e4f43e18220de107204d43e10020d291e5b8a5dc481e0cf105788d83a5c1f3a0d05254d83e1aba0d150f648292c14160d1b1bdd4f03e14220be107204d03e3fe20ca49207ca03c1b2e28f69407c34a41afa0c3312fb82b743dba2f611dfbcb4342fd6080b0541833ac16592df78bf28bdda6bef0d510456497de1a520c33157b83a54132a0d150b5a821ac1c160b1b1bdd4abde548e32f79fdd8bd2a45ef0c33057582e6c3e660ce30f9e85db251ef08df065f8e0ec1aba3b0a97bbc20041a520d7d062c83964129e09cf0bd482b5417120e6492bbce0ac1c463e7894bbc35f4186617130f89834cc16660cd7047b8d6da54ef1f5b05034c9de18020b7d061283814140a09b90f5c8e80a50ef0e0d07204c1de3d760b68903bc2d6c19b60c8706838ceda4f6f0b6306224eede1c0e088719dbc7c9411c923b786008244410220e409adbc34a41aba0d150be98326c1d3617f305058352c3fd60e7d04be822f4187a17a89e5bc34a41afa0c331d4d82b743fba0c3d19eb8f4dc162617130f898323c466e283b12eb48cde192a36669e9bcdf5c606e2837064a85c54426e2a471f1b484de667608ae9f1bc20041afa383b161b87dd411ea09b705578348c5bb52c3797a587cdc184638379a858cc2a506f283b11334c0de13ae0de706078383c487537d7856b833dc1c7e17bf121d4cf5e3eae1777041f826fc3ffe243a92ebc35f4186622670b7e87bf42e261f13044982ccc19ae16d7047b82bdc1c5e093f0fdf82ffc15fa0d7f046e8b99c4cce1faf17cb82fac2fd6081b060d85fcc10160e0b04858352c14560d2b058d831ac47420d1307098208c2dc60d1f068283094412e2deb0f778c25c166a0c850bcc8a7242eb23c0c97cbcc39c43ce26170bf982eac1c360e130b718347c184a2deb0f778825c5d2e1fe5187d87d7a5d2f309711d082d2c10161eab0bcc8a7246d4a0e29050287d7c1b120b3905b24c25e2f322916904bc3004117616bb1f798256c19b60a0d072d82bec3f0e09cd070285e3418720e40948bcda9412521f5f0f8482b5459b6179e930bc2ca41a960acb0b55829ac15d623a10bf4822f41cfa09d316f38347c6bce1f7b057d8256c19b61ebb0b5d8a3ec439a0b6896f3c5b8c4bcd35e786128efaa4bcf1ed506988bc2c151a1f6c90f3c344c1a360a0b074d82f4c142a1fe50bcf87d7c3e120d491803828a42d760cdb135d4c39e10463111068982c9c3e4e0d1b04ad87d6c141608bb06dd83a6c51f60bd304948da94142a1fe50f8485c7a5ccf1f111b33c7ebc4ccf0d23048a8344c491a0bd29133cc4ec50ce2467046e87b7a48cf383b046e8ae9a50cf327b1e1d894ec70762da715d38a91c6c763da695d3c215c167e1fb717a54f69e162239a696d3c355c12ee0abf17a54e69e10020d7d06198871c10460d1315258386c1a3617f305058262c14d60aeb05cd8316c3e161f3304b98338c3e7a0e7d1a858e9ec464e1f75047a825b2464f080106948a91c7a960e010b8082aa43e6e0d490bcc8b89e16fa09bd1b52822ec12b608870fe38249c164e3111061b8f71c1a6e09d505798294c11061f030f618270c10ba16e50bea87af27b8f0d7d052282ec4166216e10fb68b94c15f121c78400835f41866383b132385dd43eea08f506cb826dc176e3b0b16ed836f41a460aaf172385b8c19c63a7d0bf787ccc2fe60c250bcd823ac1016172d0b75821441ada17d10bcc8f24412e12e4787098dbf412d9264795238e8ec688d2a478400834a4152209910611888ea688f08010694828cc2fc62f4b0740838042e020aa906118344c66162a4b070d8246c1a360973067187cf46a1617f304058282c1cfa1f3704c5828ac14d60aeb062d834ac14361f0b1d3d883ec186e3007187d822ec2d76095b066d87aec164e0c670fb387e1c51f60bb31e03834dc17c609d505798294c1ca60a8d044187db459960a31059c8a792780f0b7d05ea8afec65f6179315e982732600f0e5b0bad8ffee12b61f5b045d836ec51f636a495fdc300461f608bb065d85aec12b60b5b066d87aec164e0dc70fc38a3ec65f609cd054e85e34662932fb860082df41c1a0a0d072087c0c11a62c8a947dc92b4165130fb8bcc8da9241f7257b0579828d413aa0d05069b830945bd60e37054282544166229fc92bdc2b4c1ca60a8d04b6828b4108617590bcc834945ed53a7b871a85b4c15e5327b854a83a5c2d6e0cdf0bef87b7c667608af0f888eaec5f753fbb86118b4325f7727bb1bddc308c1a2527bb858d8382c10d6382b050a87f943e3e085f0f8483524145208bb0b5d8256c19b60e5b135dc2bec7295)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79e105e98b7fc12a61715072f5e78617262dff044a82a7a93c308bb055d8256c3eb61ebb069d825c42fa22b92a770d85847c5a74e10689835f41b0616f905e585f2c2fe6080b06a5827acc6c21f19044c839744b4174e1870d8346c163617f305058382c17e60d4b0fb587f2c10d617cd0b7c82be484c21f19044c91d844b4167618530945828ec30e1b068d85fcc14160bf30fe5835acef4163618694835f418660d1304898360c9e0216f90fb9823cc3f960a7d0505828f43f56287ea8b0d0584c2c30e5d059f50586176244613a308386c1a360b1b0bf98282c1c160bf30fb587f2c10d617cd0b7c82be484c3382b040085b6417021f21117b5d1861a260913067193c0288c31f19044c87cd4cf420e1b068d85fcc14160bf306a587f2c1ad625a13bd0cd82cb5420af8b3d0c20041a520d7d06198344c1b060e8304c185be4179617cb061585fcc1016090b05f98352c1a160e8b0fc582aac2ed617a912d085d441b2a2ac105528323414122a3cbb50c35dc179e16ff21508397414fd5aa18400835f42db21f831a4682e02c5432efd048950a8616fa1ff534508bd847c5a08830530824942f320c1d23108a292d1430b7d0b8c8249413a20b11060e8a2941c76093b069d8256c16b61f5b072d87aec164e0bfb055d85e1c179a1ecd17bf87b0c2f6a53410f81534861a520b7d06199f08415ba16dd05e7832fc2dfe0c7d1f169e60414c20a7f0441824942f320c1d145287fd48c430e3b069d8256c3eb60b270bc387c0c179a1ec30f665f08686826420ae10c5fccd8430b9b12be530861196090b042d895f2c8430c33376099f04113222431b468352c119617f3048587bac17d6085b051e87ccc3ee60c7cb3e0dd604c78147c1849285e6413a20c1d145285eb453a6093ab1e0c34a418660b9b0f9997b04b7020e7d0bf58206c1836080b07058242c13d60b1b0635828f4122616e9179657b067286257cb760c34a418660e9504ca85adc169e083f065487b7c3fea54c10b5a85eac18d6080b0485827ac18360a3d04be5530616fa171904928274416220c1d1452838ec12760d3b04ad82d6c3eb60e5b0f5d82fec15761787115682f343d9a17b50f6188f14a683096304a18311286830d7d22c09e604a08208993a20828f418fa41410bf9839ac1c360d1304898260cc2830a6d05265050610020bf32620949041a360a0b0fe5835ac6c160af92d20c3534129a0ea10b6082e02a4830d7d06898360c1306360b1e46835329883357f04005d1061afa1eeb04f585fcc10160bf30be58246c499a360aa820c34a412fa0e7d33c0832a470560a3d0bd58202c13d56781aec085fccf7030b9b2dc0c34a418661f33173687dcc19e616e9109c8244abb030d7d28c0830ca9b0355813ac0c5fccd3015581873e95a0474f94581847e835f2f3033e2d06709aa02d3030d7d070d8326c7511518185e58386c1a2609130fb98360c3e66211d1b0555a0618661f7305b98244c491a1fd2b540c200417d63e2d0bf99e202c5030d55044a828e417495c818608825c2d90339431d295320614ba36531d29552065bfe64819c4e87b3289030e39157a5e20616c22874ac40c28f42fe61eeaa440c3044465170818ff5825f2a10317f305f98a9b28103095b06fd5fc062ef60c0706bc827129e030d7d06c185be4980217f305e55ec062fe60b9b13be5ac061b060d7ca580c27245c1e0e7ca980c35f418660e1b068d82c6c2fe60a0b070587f2c1d36081b0b7c8bd84bc0235cb1d3e5c406183a0b11049487dc45ad60abaaf00c30cc2ee67a00a700c20041a520cf1057885b2413ad7a0186be968062f060bd2b500c5df41af94a0187148c0541c920e40b100c2c443f6d4201870e828f2f803097b06fd824e418894c0186be830cc17361f331c15895dc3f560d83050587f2c2df150018400835f41866085904a78273c2df2354305e54affe10021f8b05558cdfa7bff1f2505724b7fe18020b290494838a42e120d0905248252457012eff860082ca4164e1f2706538256c3eb616db045d836ec15b6092907148292412923b7f05b44bdfe3fea22ac9bbfc212413620b189dbfc38241c812b7f865885dc266ff0aa507528330418112d7f8bf982fca6aff0b611905495fe1b160e1b0fd88c5fe1cda091290bfc2ca4125208bb065d8256c16b61ebb0fdd82da42da20be8963fc200415f21741047c4e1fe4a723e7c943fc5ba42d69307f86ae8ee4c2fa53fbf858282b125f7f0ca105c04defe2e920e4093dfc31841c813bbf950682002577f350f0b8c87c6411320c99054c834d43e6a0cb506118344c1c3617f306a58aafc19ae262a955fc2004697e0c81054087d5c6a7d34bf985f82f5c129e09cf1b464c2fe10023b3f04db8237c1a0208811a004ecfe667e083f1a9f4ccfe6a7e17770b7f8db3a5a7f17f306a54d4fe427e0ad7067b838fc1bfe36ce909fc20041a520c331ef782a541b2a0b95064b83a5c196e16b705a78337c2fbe093306078308c1a262665107a8386c12360d1b0bf98202c14160d4b059587c6c1d160d2b0555833ac14361fcb06b583a6c4ebe0c950b8a82254115e085f0f8f8937e41be0cd90b7c82d04194920df840082e0411720ad9047c49d7e10020d7d162f8313416221f5d142f8c034456a08af14728dc04613e08331aa587ef417020d5112d7822b41a421f83047c4b17e3dbe305f045783444483d285f980f8967a60bf08011b058ae7c17020b610646827d455812b9f8400833841bea1f4106a687ef41159259f84008c87c189a300d0fa18f87c115e28e51b808c27c10660bd30fde8354c6a960b8112d7822e412420e64984fc30041afa0d930bc182e4c11f21f1f059c835543e12376b0494822ec12b60e5b072087e3468223bb49f0fc3494792229c919988f03412822bc8990fc7b7c1cba08331c0f822bc483f0d251d5c4e07e1afa17831b054c07e10020a61058887b7c1cba094d06a68323467df0df505c048fbe12b63bb69ef7c34a41866222f062e87ef42f7a236f0f6e8255c1cee37bb06be8386c1236) (ReplayFast.packedGroup 6 0xaf705ff92824162a71490faf50b2610020d7d042c8396412021f01074787c54109e1ff1052a832941556080b0b858312c2fd64508bfa4c24fcbf115f4997a5826bade930d7d0619926242fca5f890f7e85c4c3e2616d7057b824fc17fe0d7f05ae9c522fa930e0d0744828e419a20c21133483112ca930c0105be8f034140a69498bec82f646df171498400834a41aba17d325048326c15360e9b06cd834942e2217f304058282c12160bf30515834ac3f561feb04a5825f47cfa35b70574823a42dd20cff0f6485ad4ec121789066a87bbc17020d050ba082212bf130c3306ae9a82417d65789a5448d50acf130ad11bdf51e261b0e178704ad87d6c3d760d3b05b48c1349a614389a184830741b0e178704ad87d6c3d760d3b182687dc415a224ecb4c4c348c11f14989af44831741a2a0b5d06bf9aa24fc115e898619952241c667a88bb44c300416521ef105f895ec2f5130d5d068a9aa26a5e24a89861987fac10360a0b070583a6c16360c230fe9835cc12255489bc449622416267e08bc44c7ffcfc11588986be830ccf2127e090b8987c4c2dae0af7071787efc1afe1f5f0b88835741a2a7d090be990c241d360cff0505830f4e1014309860e8e372fa130d8704238256c2db60e5b059385becc01145098f708f9f2f2134a093f04564261a4608f905e587f2c2fe60a0b0ff595602fc130c3335049b8266a860beaa704c2494ec130c1d0ffa82744179a2b211c368361ad4130d153978528261afa0c330f7e85c4c3e261faf06ae834542fa60c9b074d8366c2fe60a0b048582fcc3fd6094b1ab68f9f2c0130c0105be83494781a6ff1850282ee41b723a02abf8c2894198967f1861987ccc173617f3070d8388c9e020d12a9f8c388c4af963f18600827e41b7208650744839029be30b7d04818340c11ae76f0a2f8c35ac1a9979f1859487aec14f60b1905b45c7c616521ebb044382da42faa16e4af78cadf476360c5104385dbc63eee6e70ab78c7dec11f6095b05ad8381c2e0e08a52c785cbc61aba52f1861193602c5e30b112178cd00c1bed7cf185f687ec2b9e31fad15df5b3c61a220c0ea678c248c199d74f18511829faa9e30d1106f3593c61d1e0d110f7b5e3c6781e0c00ac78c35541bb217a4a478c27247cfa08190bd4583c613a20c44a078c7f4c13920d9b04858252a9ee33d0f06005ddc62fda0e8d06e659dc618020b2906c885e441c2e1f17068b838941bb20d551f995f5c668060b110f575b5c618020b2905be833d415ea1f970bdb85cfc117e16af04e683494183a2b2106c387b445d296e71a9c8823fa9ce3170906848ce72ace30e550728822128ce31efb04038fefab4e30e3b069d8256c3eb60e5b0593833ec64ed7c719e798f74ab8e32411070d82c6c728617f30705830f4c3617871840087cf419c622f70579825b41ca639d2a038c5d741a1d7fb186a68260c1a256fb186ec82e929f6317f306a585ea2af63089d0ffa829da8f630beb040d85fcc1c160b9b058d895f2a7630d290574834b414797db184658f9f42f516db19536936c617e60c0b0bf98282c1c364010bcd8c386c163639430bf98382c107a61b1840d8b872836333a13f58c20041a520e1b0b8d85fcc12160bf306a58a332f5630b7d0f888882c11760cbb0b5d8256c16b60cdb05938371c15f61f87064e83814140a09cd05a185f0c3e0548b18bbc9d4c2e1630d8d04588d082c1630b4f046787b3c179e0e23150d8da3474ca0d4ab398c344c72d6172cbd98c2ca4179a2b2106c385e1c2da2095b0fad87aec1a760b692698c2ac42ee17531861685d741a464531a6909da84b6221ff5264898f42e2630ac304e182712c2631f550684930c2fc630dbd1d3e8338c12d94e3186c582fac1c3617b118bf829f2f4630d13070d82c6c2fe60e0b04358f50c2daa16b528c8829545cd94c31849e82fa2e8630b430629550c616fa403104ad837ec1b0e0c4505e687b3412860b8d11e2500c616fa0c470593820b41b5a3c6d06a387d1c16b616db05c387fec3d9a0c4505c68bc92c7a35dd118a58da32fba30abd05b45774618020b293fa887bc413e20bf1058896b4414520cbb0b5d82d6c19b60dc70fc385e9c193a0c1d2768c2df42fc61ecd05e687b0c14860ca2ad68c2df418ea0a750bda8225410520cbb0b5d82d6c19b60bfb06e38259c3f0e089d064e838f418a60a4305a18258c179a16ad06225fd468aa217f305e58386c1a261fa32aa88298496a25e50ada8c37441c816b5192188a3ea96a30c0105be8256416b209250bcc82744514a1f851bfe824eaaaa30d7d32a8c360c2df1455185cd9f944105e0c330bcc82c448f2209730f995054619aa16b4bf28d29449ca15e51858896942dca30d1b12be5394618661f3326c88244c3e7a7a51a98094642b4a30b7d0bf19894294a30b7d0bf182984c4a309250bcc82744183a28a5071d824ec1a76095b05ad87d6c1cb61ebb05fd82aec2f0e0ba7115687b34179a17b50f6194d0419455791874699e462fda1ecca3c8c28cc124a28a53948838ec1ac66c90a9c8c2df4146609a305d185e8c1bfa3dfca6c8c35f4186608f306b987dcced220a0b28c88344c1d064a90a8c8c34a416363de30705821ac103660110b5a5da461a521fab06f587fac2d6a0a7d3548c5ba414794a91874d82f4ae5230a3304928a2948f820e3b071e9b24612b63acaa648c34a41afa0c33074a836542d6e0b4f041f832a4a982382b0bd58202c4aee0e83049285e6413a22bff0f8f87c24112a7100ad88d9d849dc261612ff08344c12260e5d36885f446186678110f995b4463dbe097f0567821dcf2224511a6108da32f2236b010bcc820041afa0c33361085fcc17960cab05d582fac193608f91ddf83a0cf0221f330fcd8282c18160b8105a08249413a249e116ff85c54112a0e5f054f82f4c14ca09a4bc08c34a4186608f30fb985ad477c660118b74829f280231f9b12be5ff862e123a40aff0c386c1a3617f3050582fcc17360e9b262087b7c12fe0acf043b824942f3209d124f0830cc3e66)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fab050583a6c55e158f998268eae2d1f360b9060783264609a1eed395c87dec11f60cfb04ad82d6c3eb60e5b053d8201c1c0e0887059387d9c13b60bfb0b8382a9c10ce0d3b074397ae4178a17c5045a837bc12de0bd50b5c8d0cc1aba5bb906aa837641aea5c79273cc2df4146617e30f8197ee418020b7d066885b449f720e4138f887cc41b862228ae3cc300416520a3305068214c2e8608650fd983a2415120bb3072082da42de61f3105a482c62bf730c450fd982d8a9f730c010594833442da20e4105a482da2b7730801060087c94776e1f6505298362418461fd3064d8366c2fe6090b05f98252c13921ec90bf882d0417020a210720906e617b20cd11f0657ae61aba6eb9861193ae61afa0d151c1587eac10d67ab985058382c1d360b1b1d445cae61c0a234b050298ce42eb20def06dc82ee43e3e0bc51e34830547056096f0bd58202c1a560c630642582e651f67f38a05cc7d746bc17f39b79c981a415f56f39a99c828129e730c0105be87aec1b76095b0fad87dec2eb61f2737f883812a6730b39122158ce616fa0e0505028d73410720bb914345d4e69d523f1b0607594e618020dd90ffc836e41c820b09314085d943f9161398712904e618c6096ebf1cc34543fa55e39868a820cadc731f5d2038538e618664d812bc49a602cc7348f10694518e61a520c3329b49c8e417527d68b91cdd5a4c3d209152eec508e63e920e40be1cc22ec1976095b05ad8381c2e0e20cab21cc30a412520a4904a493dc418225cd9072d8236c16aa095b066d82c1c1a0e20cabbecc2d6c1ab557d99ef18ce82cfb3314b0bd451f6652da0c32bdecc7fd4b4a15bd986188adf4f9e14bd99ef19708477c553d985be828cc134617a31106577661a523e2d22f485ea45e9667f1065e829f41c3a71d8b4ecc249416226828b8ecc35f41b7a67f11ef1837541a2673e932a853b661c720c20bb6cc2ca4b9b20b69070687aec12b66a18b56cc2df414660da30bd1899f2c5b30c9d044e821cc16795cd986008ae0416514cd98f5d9516412b60cd1071d87dc2f1b30c0105be85f8caab20b991826957243d7609bb06dd82eec3d9a0dcd04ad82d6c3eb60cdb050683834134e0cc70bad8391c19460e41040182b0c11621fcd067655566bc3271590f6685e1cab921f5b0b688e0a2e2b30c01059482df42fc60a0d07069516416d216d10fb8838ec1a76095b0fad8396c188e08c70bc3839041b9a08b1065182b0c19da08030fe65516618021ebb06dd8256c3eb60e3b0bad85dc411620e40b02cc357417cd4059860085b443eaa4fe90622825c41bf617fb0f988256c3eb60e5b0f5d8376c5fc20e40b1ccc300416fa178d05c6839043e060e39061088dac1bb60bdb16ff87d6c19b60895043d85fec2f8e0d67384c57a6618020b2905be87b6c117617bb06fd8361c138e1fa707338b7fc2f6a0895338c827342f1a0b8d384c82da41b761f5b0bad87c9c1c821f03066891202e1330b7d0b688342410520be904ce834f4193a0c5305a18cacace330b29051985f8c141a0e0d05a69346416d216d106849f466f8020be9053982d8a9a330c0105be826ec1b760b5b0fad87f6c2eb61f27388cc39043e0609490f98831e418c15e1985948269c174e095b0fad87aec1a760b690b6887dc2d4330c010594838ec1b0e1f710f6685b4419a2178d15c053066180209bd072d85f6c3f8e092707208252410ba0c61045887af2c0330c01072d87f1c1c8209490fce53fa616520e3b049d8256c16b61ebb05fd8c8a416d14be986ae82c3ae7d30bcb0fe585fcc14167368bef4c5fcc14160b9b3728537a61a1a0c20baf4c33241c3a48b13058517a61a9617f3070d983a41a2549e98492947a2e3d30d5d04fb547a62da20b84b0f4c2454b5d141e98fe58282c1a3633a0b774c2df414660b270fb387c0c2ea60bb2bd74c7fd4bca15ae99f1683874a1d20a0b0fe583a6c2df26b0106898386c2fe60b9b2474829f41afa0c330f9982dccb40148e986de830f4f4a150e9868d90042c1d30d7d05e599542fed31f33061957da610020d7d042c8316419f21fcb05058346c12260915067194002e6d32e6d3b4854da61866756936b49f5a61266091522b45b5a6122a5a68a6b4c2f44c261756997b0824547c596569947d9faa28ad3382b05d585fcc98016969865d82d6c1b8d71698489945a616360e0b040d8d94afcd309b306d9937c2dcd30d7d0ff58206c14160e0b06b582c6cff615a6986198f8b412fa0e7d3dc099fc42fe61f731608571a63efa0d7cb634c362c3dd60e1b12bf821c41a2653b1053e561a63f960d6b2434c5be415f25a410400581a6513a36a4a034c200414961fcb37d4c3724139216f9057c833045f7d47a986948212c17d62bccb5d4c2ec4cb914ba9977f8c442e7530c011f7c82df2c7530c0105948c44411ba0b270f938329c12b61f5b0b6d822ec1b760adb147d82da41c52092904248cc52fd534a01060057aa61a2a6aa93b5453aa64a720800bb54c2f4c60fe0c9b0bf98352c117a23a0b554c2ec4e152095d3654820cac553080104e483534154233eeb654c200419360e9b06cd85fcc1416090b05f987fac1296387eb854c35f4186665c93ae482c4c2e261f130b6b82bdc1c5e093f0fdf82ffc3ffe0d7f25048d6dc19fe6329860e934a286531fd5061a8378c15d96d29871e82a729a530c01069285c4462220b270f938329c12b61f5b0b6d838ec1b760adb182687dc446425dc8a714c2df4d0526fc90f6183a342f1a78290621950c410ea28a53114c38ec5f1a095b0623820b2d8530c01049287dc42ee20cd12214c5cc41c81782985be94e443e056829860e87b341b0e178704ad87d6c3d760d3b12615bf2618020b270f938329c12b61f5b0b6d838ec1b0e0dbb056d87b34609a178d0fb89772615a20e40b6e4cb0343d994dc98ffa82bfaeb930d152fc4557268f120b28b2e4dbd2413ca69c905ae92722d3930d7f2fc45272610020d7d06ae9fd24ed920859062c830bcb21242c8bb64c35f418665f890b8987c4c2dae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b9506ec85f14126d54d5b58a8295c19fe1f3f045f8377c18ee177f2baa5435618020b7d05e6837341c1a0a0d04c68363470d157558f769be54178a17c5055a824d4116a0c1f21aa823bac6ab7655061950d5618460c332e2a93e944436304d0fbd8d78412b60b0f25f482c9cacaa0beb0bf9829ac3ed60aeb05cd8316c2f9a7655bc3887ccaacab0b7d073e8fb4c2fe60c9b26f29f8e43ec60a53044187c0c13722ccaae2ac32543e2a4be9074f945a490aa0e7d1f6985fcc19362af0a42ac2fac3fd617f3050582e6c1d360b931b515be564b46368d278a92e5413ca0c9525f48308c9c716b9586119b202972b769506119b20497d2179916ff946945dfe29c9045d8825c12be0e0505028256c183e1fe5072d85b8c19aa73a9048985ad41d3e0a55148d5da56184644952d8a85b8c183e5c950fbd8256c3d76304d14e482c3cf92b0d15271c572564696221b04af823bc3fca3ced26c0512561b7a4be90bcc8b7fca34a209704af8307c19aa1fe50b719464412254f1585d5821ac2fe60e0b05cd82c6c5d455b1586119c5a2d62b0c01059482df4183a4389218482bd43dea0d870bc38256c3eb61ebb0fe3834ec609a177136b89c45612320e190bce5845616fa0b030b7b90e2415fd6e158711970529c2b356b21845d8561afa0c3305f58206c2fe60e0b05cd82c6c3e660ae31dbe58856fcd20a32a10ac35741a2a4d80ae0acd5b48c716c15a20a828f41cfa09eb040585faa882b588117365e056117a0a18ac0ac30041cb617db13df5c05615ce0e7305d95805613ca0b150f8a8293c109e2df7052a8d03aafcb0c330f998345419c641e4adf2c27541a896be5b078837ec17f6095b05ad8396c164e08fb3c78995229bcb0e1b064d8a074182565e58400835f42eea1f7505265a7961a2a63a52e7290792a3cb1fc506918244a83cb0d7d06118aa2418256ee58bf98212c91ca6638ab72c20042e427764a372c30041b9a0bcd0bc68a1da95cb080106be8216418b20e8f0fe287de2b9cb0c9b169f9c59299cb0c3337048ec2aa9cb0e5b069d8390411a21f70ac72c308c3fa568e58711918e291cb0c3304658242c10b630fca072c3534129a0ac1055082e029ecb1fc529d25dd961a521fe9059859d96129a0a6d073e9ec0417d56b658658889a296cb0a2306a68253414da0801073e92c0417d60aa10bf982fd450e9656586b582dac14160e0b0ff58392c8b497165874d8366c1416090b0ff58252c8b496e65860082074414a7b313858838ec1c1a381cad32c3004b4e222d3110d87dec11f60cfb04ad82d6c3eb60e5b04ed87eec3d8e4065072087cc43d72097111998fea4130a3270a032c2f6491017fa58694830f43ed21f2ca7d2c36ec45a61f5b0f938c4428f4b4c4139d25ee963ef6175b0f938c44464ed73a586f694e9616464638b1d2c386c1a360b1b0bf98282c1c160d4b05258206c8b4b6639073e5e6969d526638acd2c2c8c98825868a4d2c5e1c5ad63610a8d2c3004600e6ea51b525fa961a821f50af52c2d0413496ea586a485aec19b60afb0502838141b720bb9397c83902954b0923059f5ca961d1e1711267858a961afe17110fd75f2961a520c33074a826541b2a0b95064b83a5c196e094f046f828fc3e3e0a15311295c9412460d230f6f822bc2e226af8ab92dd894c24a177927628303c3dda4b450bcc9f4943dbe0b112e925f4961cba58c4ae92c3134a24a58c5062e8c0341a9236a50469822ec12b60e0704438f7faa24b0b3913f258496115e6af92712837b42e221edea712d6d14d9e1762585e287f141bde08af05ea85ae4d5f20a61367883574d409622585be8208c3dda72c5059c8270cb04a0bc50fe2837bc2d7208aeac12de914b68a0c0f2be2822bcdf8a311105938ffec3e4d6fc58f6f9b3e42e3268c4abe2c300416520b7d0bf185de4478a0943072185e644fca0aa304d38369c174e095b05ad87d6c1cb61ebb05bd82c9c13b60d3b11728390412f23c792e40832c47ac20c20a762c32641aba382b05d587eac2fe60a0b05f992b166ada4068b962dc114176a0bd50bea837bc178a7a452da28303c918a1edf072e9a314b18b0ad914145a316757208aea462c3134f68a08af188882c9c3e4e0ca704ad87d6c2db608bb06dd82b6c8ff17b45a5a29ad12b68b0c992f5c5ad1619924344a5a2c2a6470564639284082eaa868b30072f228256c14761ebb07038221c3e4a6145057283924dc8a0d3b0fad82aec8ff1614585be85b0c3eba300caf22c22ec6d496e4586008390478f209710fb8820741b617a45853090914880a08af231c8326416220c0ea122c7b7c1cba510506079b3c416fa17e327b88396c12b609a73422c2a8c13fa0ea2b822c2df42fc66105045787f14a70a0a61231c83264181e0b1127b8934141cb609fd04ad8269c1545538585be90a14930a382b231c82eac2fe60bf31ab68303c2f3241850fae85b0c75e949858b8c83264181e728520c2ceedc12b608bb354291fe413760dbb05ad87d6c190e090719db5aa161ab62077046d5ca1616fa16c33142c220c47894285860082ca416fa17e30f6f83974a20a0c0f2c8285c649a0a09fd04a18390c154609a706d385e9c12b60b5b066d8396c3d760e0704438276c2d761f2519e287d9418920e490be482da41c8208d106105341616fa17e3075188f14134e16c311f7564167056463905d58b5fc98815105864c9bae2c20b56053dfc917e4b00a1719147d97ae4181d56058530910143dbe0e5d36789a816193278f106ad8236c16b60cdb06438341c3e4a08e50fb28294c1b1240f0a202cc44460d223b6ac02defe48bf23ab9188882c9c194e095b0b6d822ec15b647f90607832641aba4eb8a3fcc2374fd517bf985e285f141bde096f05ea85ae48bf2304d1d5c977e63e4631110b9182c9c6032095b1a88517e616fa17e30f5d826ec1b76095b05ad87d6c3ef609a706438241c3e4e1ff90f928c444128608e50b618228ad5f34f39347c963e2e5f30c0105be830e42f821f03125887f22d9f30e5d0491828547056) (ReplayFast.packedGroup 6 0x1fa33d185f7b615fe64cd04d75b7b62ef24639387682e34119a178d0ba69c7b4c50969ed8568988a43ee171ed840082df417fa0aff3a768250415a2546d07109f3b4b4da3dbd0b7182c7c144a1f713880834ece21a1f5b17695f3b618ea786d0fb88b5ac174d74ed860098d341c820e5b04ad822ec134e786d07145c3b6122a0c0105949e5b4c69a6b6d0714822ec12b60e5b0f5d8390416d22a4b3e365adb618ea08950b8a915b4d2da436d92768ae72fadb0d870bc38256c3eb60e5b0f5d834ecdf19456d860e9a5b2f2db09412736951b2d2db0e9f04af92434f46261f52ada505b6183a0c0d05689b9b6f5ea1f70a736c35f4a8ea17f305e58386c499a3bbead36c2ca41b0e1f8704ad949b619b61ebb0b5d89f72f8db0a210b988aed4a8da0b39163f551b610020b8113e485b82f0db17e32566561b690da686d950d9885290db5fad05bf8a86c15fe4389260690c22bf5b79ad04f2831d4192a08950b8a94eb487122a1b04d792434d6e973ad86319e8c2a75b1eaf054f8397c921a45ad06169abd4f4620c632d8887dba8b5b2a1b063f5e6b65dfe692d150d830041a520b29063f8b7fc11760cbb0b5d8256c16b60cdb072d87aec14f61efb04038276c15f60b690bf482924965a1f051546907a45d3a0b050bd4839549a5a1eaf048a98cb41c820a210b9896d3416725815278a85ad411aa57f1058c8207c1b3a0cd538f88397a965b1f6f04928274493c1632d8400825042e120ad10686950b29a5b6009193b8397c103e1fe5066a964b69e2a16b4b496c2df4543663cd3c1682e343e0647b10400838745bfe740d361a8283419765f49297a9add4179a5ecd05ad8245483d22e9d0738825042e1209db2a16c2e04184217591ddf5e0b618020e1d16ff9d034d86a08bb06e6827348f625f49297a9add412b60a710706824541cb6634d07209605414420b392da658f3616fa0c1d26e6977364d822bd306e65373616520d870bc387e1c673a095b0fad8336c453a1ebb069d85aec1ae227cd05b457b36180208bb0b5d8256c19b60e5b0fc38c74af59b734d3c8656b362fc6434d05f452b36192a0ca2b966c256cc03152cda26682df2c59b0c0105be89f041c82094904588b6d413862bb4b266c3254975144cd84a18390c184158cd860082ca42fc60e5b0f5d829ec188e08c706338390416d21fcd0426822c4157a43291bbf56d36100241e9174e8b392e69b0a61231c9f5c2c69b09492d5a50d361a7a27b6bea6c33449db15d4d851985f8c2da27d18baa6d07a43eb208f8b2a6c3004103a62b4bca6cf0343ef60cfb057d8256c3eb60cdb0f5d834ec2d7635c0b726d713451f62eff16ff822ec197616bb04ad82d6c19b60e5b06bd82bec3f0e578d2426571363d760dbb11698256c3eb6097b0fbd8361c2eb61f272426c3814140a09cd39d4828341c1a0d38afc6c3574f9296f8d859487dc4d8522d82abc6c300416fa0a0534a483812b71b0d292dec93ec4d8d1738d9d16821aaa71b4ea904a658e3618020e5b0403839043d7209c4a6c6c2df41aaa0dd90f849af94188a0dfb05fd85fec12b60b5b0fad8396c197608fb0f8387fe4ca7209c3158059a361a220e16a346c24a4d2d2089cad46c300411760cbb04ad82d6c1cb61efb05fd972361c82170506e882e12e91b51691d295523618020b290494822ec19760abb04ad82d6c3eb60e5b0f5d8276c3f760d3b26b4825c416d21731072082f649bd15b0d8fb7823bc2f32560cb986c27949c71530d8fbd82bec12b60cdb072d87aec2d766568ba86c386c163617f30705986c2f21b0a61231c90bc2d21b1f7304895243614ba6af4b886c300416521f7113e0838ec1c82095b07048c1daec1b0a4927f455836189a0c1d310a96832f41b47d90489568361c3a720d3d74834bae41b4639048a914c43fea640d21c482f34981b0c753a06c7e1c513a7cf4b206c300416fa6bf5063a8b7fca90208bb065d83a34171a178d04ad82d6c478a0e5b06238351c18860e4104168b632d7eb0c0105be9bf24d3ea27c116ff9520419760b8d0bc682d6c478a0e4104ed8250c15a22af4b4fac26d483ea091328fac386cc3eb17f32a3a507d616fa1f630b71831bc11061f0304e187b0cdb924670bd7ac34ec50421eccb57ac24549c714af58746926943d9952f5863f823bc124a5cf4be7ad39c412515cf5860082ca416fa7035308a992d4d6ea0cf5057a87bd4117e09cd060e8361c2f0e095b0fad87aec3f8e0d3b182687dc42ee21ed1388a82da2d6eb4389052b833fc3e7e16cf04d78377c18ee177f0fe29ded43dda35a306be82df41a460915231c938e497d2179916ff8bbfc1176095b0753951d42fe60bcb070d8326ca3ca0d130fb18220c1d060d830f8182f4c11f20b8d052982ce43f8554758400830cc13160a6b0fb582bac17360c5b0be698d543e6622f706ea827541c420b30bbdac27943dda35a3355a82c3c112a1715161983a7c12be46393d18956d42fe60b9b06198d42c3e6555b585e5832ac17560beb070d8326ca3ca7d110fcd8282c1816080106be82e4c1b060bd31ddf823e417020a652f5256ad614925cd8b55ad52d414161feb161990852c56b50d538588361c2f0e55c904ad87d6ca9c954b586059b852c96b0c010594828cc11e21ef104f882fc43dce1fd70b5b82edc1aee0af7051b829dc3f8a1ff521848361c170e1f8704ad82d6c19b61f6706e385aeced120c9d071e8364c176609732f1a8279414ea082906eb904d41a460d5d0419504d618663543064d578d61002220b064c838541a460d5d04198326c13360d9b0bf98382c12160bf304158252c6ada6fa8b61ac5de41a4a70353bea8300416fa095906ac87b3c9c2a0804b81ac300416520d9105c88395c183a43091c1082dc2efab0c01059498454a9aa08f10f7882fc43dce16b706bb82bdc14ee1ff5218482e1c2f0e1f87042382d6c3eb60cdb0b6d8371c12ce0d3b0b5d85beced120c9d0fee838f43dda72d5053a83254514a0dd7049b835742f8a6b94b96ac2df41c0a220b05a18357418a6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5823868782f9c1bae0a0f0f87827dc121e6942bfe1c23c413ce17d7055b836dc12ee0c770fdb8275cf5d20e36b5e1c20041a5259c306de9e70cf5860e010f9490a0cd84217f305458ce843ea24e30bce1cadf4ae8559c386949870c1152574310b69bb0ac3870d293d6187ca4bd873de33761c35f418660d1304898ef8c2fe66cc2bd61db6c48c715ac3851b85abc131e0e17050b830dc3d5e0bb127a15730e3f266d28b661c2e6c1d061f330619823cc1ae676911a8682f4ad1870c233a46835f45ec20daf0ff58206c122a7ab8b7a1c3a0c1a254f43b17893c0aee876139068955d0e10020d29064882a442f615b438694830cc1b2a0b95065b9750ac687092504b78318c61c95d43b57c822bada871fad1e5b5350e122a6988baa1d150c6d1955438be287f141a5d454386a585fcc1c365642b4a1d38e418ba7302b8a1c27b4b8e1514386008cba416f9414385f585facf4861feab721c37b499054e4385c0820241b91564384f689042cc870b290f5d8d8e2f48717f304058282c17e60a2b0f95834ac15561fcb2e21c20043eb208f91ddf85be417020b4106a096a0c110a17250b9c83412a0870d253ca65810e102669e4a021d580ccf057f83859485dc41c76095b0f5d9f744f3e1678385b487b44127a0d7105f4822c419120e40a9c1c214c57a563838fae90e0ea34a7d83b7268b7fc2f1a0b8d045d85aec412e095b066d82dec15f60b7905025c60e1a520c333cd88244c62960ce30f9982e6c2fe60beb04be839f4107a288cad41c7d6419496a8385c1835f295076141073e5ca0e18024309060e9dcf285070e1b0bf982e6c64763de2a641d36c48f497483860095e3415f60cdb0b5d9fc0ab1070c0105938329c12b616db045d82b6cfe070929071485c24645d4f03859483134b60673030534975f43e1d5b038594831a4bafa0a0eb981d800c151e088f150d9340c17ee092529015340e4c5a738d0587830749902720306fb82454a4060a250bfb8ce841c3617f329fe839542d6a09d51d3e5580e18020b290fd482ac4157a79f133c4835c2e4074d29361a5480e54364403058782fdc183a43892694837dc8c7251f519d05100e54360b0f060e9d8243fea09d12694938a2c0077c7d0bb48a86ce91a0d29052e8968cbbfa17a8b3fec2494df1947fd86948aa342f520e1d39fe52ff63da238c2b9feca86cbbf953fd99d08386c2fe62e6d1ef1577f6117a4bd8b6fec29749c714dfd860082df4bafa095906ac8305c106e174f0be787ff41c060acf0bcc9bbf454361eceb77ec30b4183a5cfd237e93824171d46fdad7e969b486115afd84f283254112a171504c78313c1c9e490d39d6573f61c3a1ff5287e82794112a17153e768313c1c9e09d13d188318c171d50fd8594969b4e53a4b7d069285dc43ff217d10fbd8f6f412b616e30f5d8cf843f1d4b7d859485f8c797a0ca304ad949b42f4d5d7d860082ca416fa7c7d04208364417221f91046b87b5c18ae1799213e830741ae20e3b049d834ec12b60b5b0fad82c9c1a8e1787313e87fd43d9a0dad05c68c3a2c4fb5dcd05be509f654360e56be3ec3004165253bd062087bc413e20bf10fbb85bdc10ee17990414822ec197616bb04ad82d6c19b60b2706e387e1c2f4e7bbd150d829daf77b0c1d0ffa90c24193a3111276854ef616520a33359e827741bba0bdd0bee87afc3dfe0ab3073f85e6454361f7f060e9d2f416fa17e30ffa91a342e1242bd255e8256c1b0e09470fd382f343d5a0c430bb152af618020e5b0fe3894b41c8142bd84928a29413a2093b14e9826b2e97b09e5044a85c54e61a0d9f05af82974f4621fa3063187fd48f820aeebf9ecda941a9208bb1de985e72ee7b22a11c9089072ce7b17f3051551cf615a21709132056cf654360afeb59ec2ca414665b5d0bca87e5410aa16df061f834fc12d216b30f598277c2f324cdd389e8307454360bdeb89ec2004180267dd0714822ec197616bb04ad82d6c19b60e5b059385c1c3f0e703d0bc082504ebba0d250492832bc1ade463920f4951b41a4209153aa6823e42e12089f0bac82e92e07b0c0105be839042f1a1ecd06e68390c3e0609c30b6193062cfbb094906a48317cebba0d25049282894195e0d6f05f782f9483d21739046c823e2ebbb0c010bf1826f4cdba0b8d07468a86c17be7edd07208396c12b67cdcbf6ec2df4454269ed05688310c49521f70b36ec3004c5ba095b072d839042e120e0d3240824a2c5bb17e304de9f376150e16e706f9835d299bb09e5063a83254112a171506578227c18be490d150d90372a1bb0cd107069b9b281bb0bdf3d18830743fea1fa30631835bc13a26e6d0746950c2b6bb0c01059482df42f324e5d067a82bd43dea173f2f2e87b341b0e17872d368256c3eb60c750f5d87f1c1a76177105b482464fcbb0a490bce57976183a6e5d950d822fa9cbb586d304e82dfc12fe2a1b063f932745dfe729d3c2e8b7fc1176095b059487aec16d20a49071485aec19b617a72d4e5e1761a520b2905be8349453924f1512d18b7fc11760cbb25968256c16b60e5b0f5d87f1c13b60b690bf4829242f520e553cce82b44b9021709068682464184272f90f6185b0c10b9799d860082df41c8217312f4e8250c13f21f030f6196052bd3b1ff915a087ae41cbe081f0ff2905428d3b0b0b3ef487c2ab53b0b7d0bf19a112953b516919d05ca7616520e3b069d8256c3eb61ebb055d89f72993b09e5064a822542e2a1eaf054f8397c921a7a3106319d4c4b619609db4368a86cdbda7ded060e98874c69a6e1d326695834fa3a09e5044a85c54e61a172f0f9782974e7597d1d860082ca416fa5a6d0714822ec12b60e5b0bed87aec1c820b690bc685cc43d9a0c6107218270c47896e1d85be828cc15260e9305fe8300c10de74ed064a834942f1a72cd18105887618020b7d0bc082b44181a681d05fe8300c10de7ced069285c24e201681d85be99334ac1a262d2bf6969b43d9a0b8d11e28250cffc22dfeabf6c279418ea08950b8a87dc495ea172f0f97988a49902) (ReplayFast.packedGroup 6 0xe1f0b889622c3e2a688aac45d222cd1170b9306cf5222e18020dd906aa95bcc17aa16b90ffc87dec11f6095b05ad8396c110e17070b72821941d124238b985c2df41466560b04c982b5c3dae0cf7071f827bc2e220b930fcf87c541bb20d550bd282c1c2e0e095b05ad87aec1276304d14529324c15fd560bb5f982e5c3f2e0db7066f85dbc3fde2103210582e4c193d420b8f8a837641aaa700b3df98c1343d760dbb04ad87d6c3ef60b07048395fcae0170e3b049d834ec12b60b5b0fad8381c2e0e0cfb2bf9c5e943ff216b904525efce514a4c93045f5afced2664f332a599bacc2e227ad334f99c2cc9be56df3856d99ff29be755f305c9829baabe775533799942cc17264c93074f5a7ce99e60c9704b7837bc1bb20d553aa98b604ade66db30f9196d0aade70c0105be95bc43ff2221b04e187ae46222290105938390412b60e8905838ac0299e708010694835f4dee60c91054882644122e7553052b83a0c170622f70b9685fcc11d56f7386be9a80411060e833fd9985cc82e60bd50b5c9a5cceae61fd912a08256c3ef6633931949324c11dd75738ffc87dec12b65169233887d8c1825697386ec83554eaa62d8136d9585cedce6417386379d54c99260c1eb739d99cc1cde755326498257acce70d2906198254c3e660b9b042d85fcc12160beb0465839f4117a4c930bd485da4b0e608ef05ae98ca48711587386ec83554eaa656f13de98f034c7520b0ebfd9c20041a520c33057885bc41c6e0d3706ec83554eaa62d8136d995bc43e6e1ff904a982ce44e961f32b6d9c2f542d721ff90fbd823ec19f6095b05ad87d6c1cb60807059382fec10ce0e87273c835d2dd670c0105be828cc134617a30b778247c2e2248b306ec83554fa92178506fd82fec12b60b5b072d823ec5a2154b38f8a9bccca16617113859982cc91670b9305cf5c2ce17261f1ea859c2e4c2e2d60b385ae9324cefaa63292e2a5bcce17260b36a799c300416520d9105c885e4411ae0d17058b85c4412e20e3b049d8256c16b60807059382fec6222373304da85ed4198a1ef905c25a4ce18020b2905da821d414ea723306c885e4411ae0d170b8882e4ccee21f17188883764164e408105c25c8cef8665fd2a919c25bc2e224233a7d28c132f8670b7d05198368c2f4616ef048f85c44609a1ebb04dd89d4c12b60b5b06fd8301c750209f9056257f4e2e227ad3182653f4e3e660d7305b98304c5c1a0e7cbde9c200418020d2906198212c17d6097d073e82dcc3e664c930bcd87e6cd82a080b05058f9f411d2089b060587b241aa60921063282e04ade209413e3887fe479d21eb9148083902f5a71ebb06dd93e9412b61f5b3dd2831bac5a70d2906198337415ba1edd05ab835dc179e1fdf0b5f85bfc1bfe0cef06d78bd842e2217eb0ff58202c14160ceb074d820ccf6a64fa518269ad4af6a71f152da9c2e4c133d6b5386be9d54c2efe0e8305c182cb286a708010ba08350411096d538fae9933464357553b1948d0caaaa70dd90ffc5954e146608e7380a5e54ec99a31111f2c8a3ea92a70d7d074182e0cc2820c12a0a9c300416fa0b75067a82bd42dea1ef50b8182e5c1b6e1f4f06df821fc2ffa0a030f769a44c1b8a0bc50be287f14156a1fef0bb785abc192a17990bae9c14a90a778150bd45c14e18467f13045f87eb499260e5d1c0585cfcab261f550b68834241252468d065d834f416b61fbb05fd8371c10ce0967064e96b341bb20c52aac9c28cc137a729d24f193a4c12b608bb05139d98c1c5236a5059e826ec14927b62a749c2ca42fc61ebb040387f1c18ce0b6730b182da4149209190b5e87e7413c60cd30b5c888a299270d7d06198ec2ca2d20beb0ff585fcc14160b9b074d8da8c3e660ce31e885fc4e165269d904e885cfc1cba516921b19ca7412e20cb105b487aec12b608bb04a38271c1cce09290f848327c90aa097d0fee87c74175a0d6306295a44e2eba35a325098208c1a4609230b5785cfc192a09cd06c387e1c12b60cdb0f5d85aec51f67662a509db974185a6c130bcc9104a8427179d0fce87bcc3d796c1384f283254e61a6dfd072e9348a88270d7d3a46829741cba4d230b9f9758c8f6243632d368273493c61fdd053e85cf43e7a7f3d30b18297c12b61fe5045d9d98c125209bb0f8482d6c193e08273d1882e7414a63a7d0bf98326cd3c70e8305e95278e16520a33234687c24e1c6095b0f5d8381c110e1fc705b387d9cc2c6766305b487c9419760abb068c829242d7a0b5b0fad87e7417660dc707438334c3e3a1f650bd9831cc1bf20d74b871c28cc137a08bb04e38399cecc60e291b5287c7413760a4906299ed8e16b608b304138349c2ece0cd30f5e82e7286c70d09049e91a32bac70b2933c885fb4170e1f872d3682d6c19b60d470b5d824a452fa0de904d65858e16521ebb0fe39f97416d16e6384718223416d9766395b082ca2acc70c0105be83904109a08b104a496054466609c32c665898eb7460cc923519318cc4027acca631ca86c11e217d7055b836dc12ee1777067b87edc2f326d23071b98e8c124a081d266c9f68c13ca091513e0830dc792267fcadd1d5c8ca7460a630fd68d43aa7470d153ed158e8e10c6350ea1d1c7cf466157da3a71c831741aba0e5d2b9191a8ccd467d71150d823c42fae0ab706db825dc2eee0cf7061b87edcdd470c952751c34942f3264cd21c159a8e2ef24aa2a351c2ca413ce08693d66937f295472a1b047885f5c156e0db704bb85ddc19ee1fb7071b82c442f32092534518218c796d68a3859483a34103a654d3c6c943743f520a49055898b34136a7f82ab91c343c17ce09d706eb827dc121e7acd27815cc8e10c66d42a991c20041a520a9104c88e99445ed6d2385319b50a9a470d292d6182454d7864e233491822a4bd85692386949848cafb21f2932115848eff867acd2c11937f42ed25ec2a711c30cc4ca60d13048987dcc84460c633fe19eb34b0464dfd0bb48d7f284470801050082c04d84217f3058585b84cfe16423bd6685da49bfa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8af283d8386c1a3617f3050582fccb349507bb7a1835f2c0f70d25325d501ee6d1a758106a557eee1a520d7d061982b742dba0c7d040d9eeee1c160b1b37a15aeee1a520c33064d83a6c133617f305058382c17e60b9b0fd587fac1a36082b05b59e2ec2e320c99069a87cd4bd760add0b6e831f2bd770d290619895f4152a0d9505ca83a5c196e16b705a78337c2fbe083f071f8303ca97608af367883254ee863ab8aa5dd310490d164bbb67883254757178bb9c158bd849c7168bb86e282f142f8a1fc5041282ad4126a1735045a95cacf8b66b3b299d85adc1aee5deb043b5acee1d2e0b572ef58315aa677775b289d8255c1cee0bcf0b5f833bc1b5e2f61053f9516c17d60d110bf985c3c17e6503aa89dc34a418666cdb064b832dc169e0cdf071f832a412661edf0457825bcf8d66cf105309e3c41cb608db04ad8336c160e0d07296d85fcc17e6098b057587c6ca076097d37ed839f2a0771feb0505835ac1d365f6b04195bf6ec7b60c4b05258392c10160a0b0705827ac1a360b6b051e92b6c129963db86be83724139217f12b729cb6c12d60d6b05b58202c14160e0b04f58346c13360a3d04198364cedb608c33731838b4182576db86a982e4c18ca1f1f045287c541aaa1fa4a56dc29b44c8572dba07282002a5b70d7d07358326c1a9a0b8304195b36ea7361eaf042b82b3c2e7e1fb70fb79316ca8b60b9b042d82984680617f304858212c17d608cb22d25dd6e3fa60c9b054d83a6c13360d9b0bf98202c14160e0b048582fcc1a9609eb0ff582dac12962f6104be839f4d2b66e2b272d5a56e172e0db7066f87afc2e7e16af3cd28243cdcb70d1120a95396e1a523ed3064b832dc19521edf0457825bcf8d66cf1051e82984c552538cbe2dc2a543fbe5deb04ef5316eeb3673eb04195516ef8d6779b20cd8212c1496094b0bf98282c12160b9b0ff58366c5ec21fd33acd820caef370801069482a4413220da9042b94e6c3fa623cf064d54e6e1866519b3acd820cc1d360a0b0ff59026aeb37719b040d8382c16360d7d061987ccc1ae63d10b8cdd026c1865519b85cd85fccabd5419b8400834a41afa761b067882bc42de21ea904bb838042e020aa90fdb834dcf5961ec9064a85e64ca36471b04199226c173617f30585839ac15c20b8306a65226e18667f1b0bf982fac81376beb073e5fc6e2d560b93059b837647f520b390b5c89a6a8e370c9b074d8266c2fe60a0b07058262c3fd6088b05b582cc41cfa0ae104a6821b445ed651b8fe98326c153617f3040585aac15560d650f9b85ae47f52175906ec83294166d761ba30d837fcbbd60b7ea30dc35f4186643eb053f825fc1cfe081f25f596fac153e1f1506aa83764d03617f305cd9cfac10660e8327e95a06e1936083306c99a80411067bd3068785e643e123fa9264985ae480e20c7f2596990e2b7d773eb15785afae16e61f32a5f5c7f4ce7d70c9b074d98fae2fe6696aa1f5d3daccdd65debaaf585fcc173671eb24f5557ae1cd60beb070d8326c1cfa49530419527aeb2d61fd2b8f5c35f41866496b050583a6c10660e830f99835cca2d20c12b375c3374143e2f6105f587fac2fe60a0b05f9835ac1d36083306c997dac2e1e179934758357c2d723fa906ec96d4ad1d70c6505c985d74133e2dff06aa87c24f8715f6ba7549aa0c1a994f6b8400832543e2a0b1520b585fcc17e60d4b05cd995ac9d520dc904e49d5ac1abe099f0bc494eaaead7656525b29a792cad7170f1c019c5acb2d70e9b34b5c282c92d71feb10e95c5ae18661fd330b5c254c3e65416b861982fac19362f61073e87f4c10660b730f9987e6c10b60a0b04858302c119679a505c987fdaf8d70d29061982ea41b2a0b95064b832dc2fbe083f071f832a43dbe0def36d5832543e2a0b15060787c7c10be63ab3dd585fcc19365daabdd5c200417e616ab275499cac9c8553ab840482e02c757094b04858366cbb5770b304195b6ae757208750bcc8c134181e1ebb06dd8256c3eb61f7b05838241cde560c6504529b2ac10960c4b05258392c2fe6080b05058382c17e609eb0ff582dacea72097d06a6827d414796cabbc5585fcc1936083306c9963c4e16578ab840082fcc2d567539339583724170217f104049bec43e3d6f2b842f85ae4aaa67ca4ab95c3134d655672b840085e2413920d2107325acaec5a6734b064d82a6c1d360d9b0bf98202c1416090b04e585aac17360e8b0555833ac13d61feb068d8252c12fa0e7d27159a8acdc570b4f1f69538ae14c262f10588938042e2208af050b97392d457722b04578fb4ae4570c010694830cc9d964b4b1f6983654172a0c97074b85adc19be17df041f838fc12de0def29199eb4cb3965df92da18886c6da6085f0fbd85bec12b616db072d85f6c108e6f8d38e582d74139a2d73070687d0c1c820a210f988318419720d8907325672e167229c4b4e5c886c9397356b04e65c72e2f1a0b8d04668f1a44436230306588aeca9d970c950f8a82c54899652cb1f695eb2e10020d29067882bc43d9209d6a965c34a41afa0c3306ca8217c181e096506b285e242efa0cb8a265c34a41afa0c3305b996d2c7da60d95064b832a43e3e0aa5051e827641b061f8306a88304c18da172cada5c30cce1661f32a5a5c2a547da5734b8594828cc3fa6083305298364c829608550ba785b7c187e0d3f0657835bc2e22514b0f8a9852aa297578b30a5c2e4c113d414b860082df48896095906ac82d64182e08370be782e3c131e1f8f0b889512ca4971ff93125c7dec11f6095b05ad9990c17f61f5524f45512e3e2a0b9306275112e18020b2931c5831041be21f770b7b828dc126e320327c587c54ef154f8babc59de2e17261736abc5d63c41bb20b070b838256c16b60b27047d8c4447819638b8694830cc851608af050b830dc2d5e17af04378385c175e0d2f234582984c5e269e506b987ccc1736085b0bf98242c10960beb23d49f6c28d17088305ae9324cb9ea09af11e287fd4171a6828a145dcc2c2eae1ebf0f7f85ffc15de) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58e50611820cc3e660d7307418284ab9af0c011b8683904efb2177aaa6bc252c12160d9b061182e4cbc7168d78bc3957243eb60b99069d92ff281af0e9b0611978e2beaf599729cb9ee5ceaae0c5d25ab9ed5a8eaf0d3d05d95ed5e18460d5d04eb8a86a96af0cc90f888308c5a1a3d4b36a18298c84ae3f4b21c15d55e184648c6aaabd095c870565578400834a4551a4f9719d0906c41c36091b0b8d85fcc1016090b0515834ac17165257052885d042f620a31061883414ace217a8a92bcda7441fa2152a12bc300416fa0975147d87aec13760dbb279c9713412b60b5b0fad87dec2ef6175b0f938c9dc140a08610be182de29f2f572329de85da48ff9679786c39ad44e8197b97870e85c4416ba6c34a5cbc34a476da0c32a9cbc5c643e320899064c85c4418465596a6cbcdb3c3fc62b82aacbde65c13ae0d2531c15e65ecfb20d28accbc208c3e461723188891014164e17270f938329c12b60b5b0fad85b6c3db61f7b06fd82c1c1b0e09470fd387f6c180e082706dd827ec148e0adb3c539a25c193209d73aa198ca4161d6897b84b97e3413ad7097afc682d74ae46748d052e9079c11aa0a35071a8a86c161e1ff52bc8820b44b4647b126d891a749a2e5b8d363485fccbde26c20a68bc20041802601706898244c67421fa30fb185b8c17ee17f71e019b0842fe60d8b0f758326c942e17b10be883884138a0b810f5c8fdd2942f08010600835f410a20d4129d882eb41b5a0b81053e823341442173d07208f1a418420d1d05ce8294cd3c5601784008386c1236171b0bf98202c12161f6b05758332c171617cd39f39159c2f6173e78400830041a520b290be8830641c420a310bd482e042fee176919e98250416d27e31072087c343d722098a0f3da39ce9ce2a1b23d892b9c2fe60a6b0fb582bac17360c5b0be698d5295cf0801069482a2c3dd66c692673938c419d27ea4a673daa441a5174e786948aa341caa17a9150d822f4afb168e7afb38389417ee41b133b39799cb34e0b0eafb3de99ccece0bf7048299cf4974d676784009ce34836216b50ff28203cbcce33a1070d85c6c2fe6090b051582e2c1a0a796705189159e1a822152bcb3c30046d3a17b104a085f441c82178d0fa4836e418c15e6784008bb0412a2250d070d85d042fe6369cbd33d819c97d27267291382fdae4cf17e3120882c6c1c16086b0b5a828543fca1ff70407837641aaa1ff90b5c98fc42e0a1f9305b185e12c0cf59a705fb964b418020a150ff287fdc101e0dd906aa87fe42d720db92e4652e9e17560e1b0b5a8344c142a1fe50fd187fdc101e0dd906aa87fe42f0a16b90b825669e10020c01069482ca4e71a2a8d174e906c42d6a0a150ffb98a9c10a20e5106a085ea4170217e9051082da4479a0e40b153c2004a94e17f306c5824ac2f62435319865529e6d3a33a11c2490d4af14f0cc9371c9e54ad14f0d0931d45229e1a520c33054a83a54132a0d9505ca83a5c129e0b4f046f820fc147e0e3f0f769289cba4e6d27220296d14181e1f5d3ca95749eea4e6d278f6f9349e1cba6a26ba93c3494b68a0c0f0f8887d74b686085f0ff29789c2d6a171914e49672c14095e2784358382c16360c2306899f60c51f64fa5209c5689e55120d7cb513c248cd84d4a27864a9c89eb68a0c0ea913c25447789622786948285c186e17a8ae13c5edcf28d6c278400834a4e5f609e5045a832d41c6a0b352d638224419220e9104c8826a43dce1fe7054b82e5c1aae1f57056b9a30c1a2a1fe5050a8379c112e17170f848220c83f60a570bae83524a9e20b7d2986828a411760cbb04ad82d6c3d760887059387eec51f61f0305dc8234ce3e216e526b4836d452720916ad63c34a4b28e08f10b5487aa413ce17d7055b836dc12ee17770f949131c1a2a09d6a263c2454186e0d1128639231e5a1a43a3073e5431e18ee5d4706898318c1c6e1fe5050a838943e6e0b370bae87c241a92530d06aa8376414521ff90b5c836e4b5195d47848d82c6c10160e0b04f58206c8402097cbca3dc7ec121d59478694835f4186667873734918e45ec2097d073e9311c18c66ffb068982e541c36091b068d9fac42fe6080b05058a90c1d160d2b06b59da1c1a994c478694830cce91a0a9506ca82e541d2e16b705a78337c2fbe083f071f825bc115e0e25068a8303c2f3264bab3c3c2984d70e0a950fef9d232d70f0d29061990a1c18c60d13070d82c6c2fe60e0b05f98206c8f4a4ea917b09ea1c953a0d9505ca83a5c2d6e0b4f0bef820fc1c7e08af06929d4e2ed0f1f8305fa83a1415d20b50bd43c300416fa0cf50b8185edc19be0a032f7d50a1e18020b7d2c43833d42e0617b7066f85afc14065f8d2f7d5621efa0e0e1b058d85fcc1c160bf3040d91e945ec2748d074b85adc169e17df0694830cc1b2a0b95041f838fc12de08af07129d4e2fa0f0d7d06898244c4a861fa304c19781ce20e748d066e835dc179e4106b883c5adc169e17df2083d381cc40e47a4af03c3a5c16ae748ca703c34a418666c073a4683654172a083f071f822bc1a4a75393103c2fcc2fe60e6b05f592a0ad80f16ff06ff8bd8419de177f06d782fac1c4a17f305f993aa42e1e09d10bcc93634142a099eb7fdc35f418c60d131a248346c3f060a0b22f856fee18020b7d04ac8356416b20c17041b85f3c171e1f8f06889492aebf71f7b057d8256c19b61ebb0b5d9d98ad3f774831e248886ae3f71f970f5f9b96c2d5d41fb8431827d4ce615efb860082df415ea16f50f7a87e5c3d7e0dbf043f85ff4d226090eb97dc20041a520e1d345d9fdec1522099104d4836a4b1f61fd3064d9f7a41d3558fb99e7830cc12260d73061987ccceb020b9abfbdc35f4d77608332fdd9edec9c72382b3ddd821aaf6f70d2906be85c643e320899064c82a641a6a1f35233d85aa42eee0cf737a1835f41c36091b058d85fcc10160e0b05cd827ac10367f692b40831f41d060a3d061687eb47bdd467b8694830cc80f60a9506ca82e541d2e16b705a78337c2fbe083f071f8303cc0f6) (ReplayFast.packedGroup 6 0xc6104c2820ec54ee0cc4b0f7c300416520e5b0bed87aec100e1f67072085e343d720c610ba482da44666093b069d82d6c3eb609db0b9d87eec19f6178737379b1bac9df0c01059482df4146609bd0bc082f6419a20e0d11818f20c12e209b9071d824ec1a76095b05ad87d6c1cb617db0f5d829ec100e0b270fb38276c3f760bfb06e38389c2f0e1f03363783114139a0e6306a18322417660b3d0f8e82da4133a6b64b737c300416520e4131c6826242f1a1eb906f482734afe20805050685c741b0a30190f719954ad8df0c010594828cc83720e4131c685e343d7209cd063095fc4100a0a0d0ba48261460320b690f7191d5c17d157af860082ca4f5a65a71110d87dec12b60e5b0bed9be34e39669cb16b98383413720e410f98831844666174905b4566be18020b29188885c8c164e17270f938329c12b60b5b0fad85b6c3db60e3b06038299c1b760adb37c682b34b95e5df90f5c827e4895d5caf860082ca4136a0bf90bfc9c2bc895f0e4106688308412e20c8919f05c2be146617e30f988e3cc445209f304f15bcbe192a179928179eb4cc65e31112efc85b34194e09f90b6d8b604dbe5632fad388886c3ef608fb04ad82d6c1cb617db04038276cdf1a0ccd0fa6944bc17b22fe0a897c30041c821eb90f98831844452097111998c9c4109208c516995e8be1afa08fd39178273ca09d722f84009f0bcd85e0e8128275f0be10020c8128275b0bebf9e542f05179413aa85f442f0fe79413a885f504f06c785e3c3dee0c950bcc9b54aa05f29c91e488886c4aa2294aafe7d3f3c129e504ea7e7d2f3ca09e1fcf05178363c846675532a2785b3a979f0b1528278293c85924dcf0bf982fac972e0e7ca6e7c352c2d562df6aae7c2d74efa965cfb89b994dcee6e6f4f064a87c54162a7f4f2d279833cb59e0d0f066782dfc3ede0a9f2a6b8308c1c3a461aad67c20041afa0c3324eb8248c10b20c59072c87bdc149e74370f9982e6c2f36085b0bf98202c12160cab0f558232cc02960cf872e835741a1d7f4f859f83974ac9d6f4fb727831741cba0b3f0bf1826f49c9e0e5d06ae8343c16fe081f0fb785e64b4ca75d716ff822ec19760abb04ad82d6c3eb61ebb04ed87eec1a761ec738eb90194df1a5663050e5b93eac9e4a4ea727c7f3c93ae097eab27c237c167e4aa5202799792b49f094f24eb87b7a949f0d7d067e9413aa49f0beb0ff58206c2fe60a0b070582e6c1d36704eaa27d7e3c76160beb040d85fcc1c160b9b3827c2c6cafc9504f861183874d175404f873598fac1ad55f8f864d83a6c2fe60a0b0ff5825f454860e7cbdc7de54c192a5556b5c7c35f4186652b7062692a3c2dfa1efd058985c4c3e260d3305998335c11ee1fbf0fff87bb4c31e0c95069293bdac31f0c8f064c835741a2a307f2f5485f4c10460c9b0bf98352c117a6ba911d052a3e1002790f2e879223cb11e4c8f054087bb4a11d4c8f84009ecdcd81e0981067b96c3c8dad588f8bf382f5cd81d488f85cb836dcd81d508f869495c3c13524f0f064a823749a1d4f0f86f383264eb91570fbd9b9b03c19ee5f572d87c2794192a1f1504eb82cdc19320d5d2a6b9eb2aba1f1f570bbb9b03a9a1f650f3d9b9143cd81d650f856b93a8a8a1f0cf72fab5e43e1a520c33056e85b742d7e16ff06ff9183c2efe09ed3307831741aba6ea30b875983e7f760c7ca307c7bb4b81e170f064c8357418462f610ff58282cbf7640d6ae07c30748eed6c0fbd9b9903ce81f368d0f768968ac81f080106be87bb4deee76f706c08316414b21f4f0fe7828bcfdee0c2d0619973c45e960a6305f587fac10360d8f0bf98282c1c160e25059582e6c1d360b1b0f998338cb7ca09130bc78208ce3ee1ef706ae95f92e3ef0c9527d28886c51f640b8bf7bc30742d9d5ef7850387d6c10754ef7846e9e3daedef77772c7b826fc2f7e72f706ae993dc183a1f3eb97bc383c192a0c1d0f9f973c414c60b6f0712993dc18ba78f6b27bd45a418464e36bc7bde54caaad58f7aebb8357465ee5f77064a8307415fe08ff2fab57dde183a0b0eb7bbdfcdcceee7777aebb83574e56d6777b6bb975da8eef0c95046e87fd4cf2e0bcd188898ea4d14e0b2706cc8e132baef0c233a465b5de18ba0a5d06ae911dc111e0a8f070797d5c13ca0c750bda87c5470061ff7373b8cbdcd8696e7786008208c622217f9150d936c4f4620b27065382c3ccaae1fa304ad85b6c3fea0bf706fd8361c15b61ecd13e98311288ef0b7d051983254cf6e09a305d185e8c137e0dfd33cb9d75c8dca0823150d8c9f411fd67b7bddb85efcfd6d7bb7860082df414665f57064983a4ccf2e75d723728208c54365b3d26d893724caae1ecd04f785e341c825dd70b8482f6c193a0cdb0be35fadecf2e75d73ca991b929d6f6c153a86825f417d61feb0bf98282c17360e9b2bf25cade82a6090ea95bd71a4e26e65373b9b9ecdcbe6e0c23305b952de196a64b79b468352c119617f304858386c1936085b2d6b582de3dda748ca05bd160493ad7f37867e835f2be6f0c5d0f768308c8e6d773784e7832fc93ae0a7ea39bd6cdcf66f0cdf245356cdef26e1719064c8da341cba0ccf04bf85cfc167e0d0f3aa18aa34192a43d6b29bc20041d026636bc9bc39741aba0d0f064a984dae26f080106409d8dac26f0e5d0667825fc2e7e5a36b71bd45a49c6f643704895d8de150249d7042b598de100209813d1bd275c3f6d5a37859f960dad46f65e50735835ac2fe60a0b05cd87fac1a361f333486839f2e86f16d504a989392c86f0ce32672510de16fa09c339eb560dedc724fd6b41bc2c2c3e16088b0bf98282c1c160b9b068d9bf5e13365ad6a7ebd6f5c3ede1eed174e8d00c54366556adebc7c143dda340329eb5cf5e3d860c60a9ebc5e64543643d796ff92cb418fd5dd785ec837441a1a2af4baebc396c2eb6095b0fad822ec1b7628fb16ff5275e1bda4d26b8ebc300416524d6904e88dd4ca91a0b690b84910a2edaf0c2d04f699b5e14c65cf0a36bc31343dda5f56ad6bc35f41866)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94b0bf98282c12160b9b068da39037c830bf30bf98386ddc830bf30bf98326cb5ad8e4186cd96b5bec830c0b25626d90618460e1d0f769a2ebcc839441432083874a6bd8641c52082d7493ae4070ed20c2f2c105617f3070582e6cdfad8a418f769a30c1b8a1fc52aa1828dc135e0e1d345d8208c124676090f576710616fa1ec311e28250c1886473d063a9a7b3a8830c4311e26510618ba0e5d052eba104146e1fc532dfb6106185a09ed68207a106e56e7dbf0616827b5a08280410f57741063f8a0d23231c883d454da6262c020c20041a520b2905be828cc17624bbf06e282f143f8a09350b9a822d4aa8617af0437837dc165e179939df979fcb5feec0104a085c2419a2e6810414822ec19760abb0b5d88dac12b60b5b0fad8336c14720e390f5d8381c110e1fc7059387d9c3f760d3b0fc387c943e06097105c685f44196209cd05b48270c2d8617690faa82fa41a7a085d0fee82ecc2e7a0835053e87b9417d61f2f0bf9b620417e60d4b05c087e242f51e6818594828cc1b120d49052487cbd6902ba01414087ad4136a083516ff885fc1176095b0f5d87d9c8eae0b68c140fd204b9020e3b069d8256c3eb608070bc39ebfc1399f4818be8b620369030b29046697a6412b60e5b0f5d82c9c16d21f5531cc7620616520b7d051985f8d740209fd438097a64139a095b05c399e5c3d760ea70fb382d6c2f6a0b690fdd82fec10ce0be9069e82d8c1766084505a987b8c3e8a1fc2c380c2ca418660823628082da42ed295010bf98386d0602622704658242c10b608631f468304b06030c33045e828642d961ecb04058242c2f360a5b0f998338c12a60af2ca80c34a41a960acb24297140618661ebb04ad87b6c18421759051c85cbc17260863670085fcc1a960acb05cd9e054c44e0c3d191d829f43fd60a0b074d985ac17a5ce018bc5832ac11d60beb070d8369418260c09061e9fe9418da0a7cdd00c2ca5e40223c55e0094b3416d224310f6d7c80616fa5e9904e68256c170e0b2705ad87c0c13b67d4cde00c2df4478a0e3964007b00618020b7d4400825241492634d072087d541a120e5b3aeb8256c112a17bb0fd397a64ba9a09436400c310c80b18801860085f8c97fe08cd05c685e34bd9a0e4116ff820a41ab609b50b8a8342416b65cd9073d8299c19626b65237f52ffec7fe095b04419c5fac7ff08bb06c38b7fc105209cd04da85c541a1249ff0f9898a14f5fe5ef7221b527fe180217e30720973641ab60cb105ad839ec180e0a6735b29ebfc8dff09e33f805ebfee2620b7cad7fc300416fa0e0d050682b34169a717f04ad822ecbd322dff0fea832c414921715041482c748efe0e4106ad82b6c16b616db06038209c194e1f9d0f8182f0c1b8609c4a3bfc2df4bafe1f030b938e3cc16b616bd041385d9c19a61f9caebfc2df418f20c61041d830ec3eb60cdb05038309c138a0dc30fce5c5fe18020b7d072d85f6c164e7118af3fc300416fa7d6d223f83834141a6c7f071d8256c1cb617db059391b941c821f0304a487cc4886d6c7f8fb885dc42da20cb10f989db6288ff0c0105be87b34179a1ec30bc688f1412860c43190491efc1c820e5b04ad838ec56fe6a18a3dfc5c2419a208293b0687dc2977f0c2339815cefe3f8a55430bd7821bcd1457dbfb2df87f14aa861eaf06fb9ef64135d65bf8f76972fa8b7f0b7d0f6185e34478a0c43311487dc42ee20cb11f3a5fafe18020b292bc88361c170e1787346b8256c16b61f5b04ba836d43f6a0e5b0f5d87eec1a764042ae5fc308c9a456cbf855a9d03a997f0c01059485de4dabe0c41047887bc413e20df105f887b9c3fae16b705db835dc3eee0af70b7b87e041cd25b3f24eb821dab67f0c4d30ef824dc2f8a703f062e835741bae0c950514822ec197616bb04ad82d6c19b60b7b044387f1c124e0b270fb38371c12ce0afb0fc38c444edae0b7d0519829dced1277710ffa910fc1c7a75ef3d588327418a60bb305c6836d41686370d0fa983392887f0b7d3bb887fd4ebde5383064e5c0fefabe59df04f2834543fca0a1506eb822dc2e6e0e1d29af8237414ee220b0ffa822ec1976095b05ad8221c164e0dc7188883274b9867ab10429836d4ddd20ce4acefc34941c3a535f35af9477e3dda4e38b0efc38941c3a74df053a832541bae0c9906ae94d7c14ee28a5071d824ec1a76095b05ad87d6c164e0dc70bc382e9c16ba7bbcba6fc2df48ebe0c5d06ae8882c117616bb04ad8336c3f8e0b27057d8c4441c0a0a050bec87c0c17860b8d0fce51d7efabe535f25af9ad7e104655cea5afc7bb4e6bf68bb3a4654d7e13da0c23345d971c2fabf0cb5055a992dadabf6b8f06e282f142f8a0825055a822d43dda5c69372f82dd43e9e0cdf0b5f9cadc1aba504eb72fd973c189a7a2f062e83574e8be725f0b77827bcf71e0bf6b92fd117c176a0875053a85e64609a7c33054793e92e8bf091f058f9ee3c2fed445f85be9c27c3e461723334f9267cbf3e59af0f818e2a441495f9f85be828cc137a0c930749832cc151e0c953aeb8b7fc11760cbb055d8256c16b61f5b0f5d87eec1b8e0e27069d9c75c46666f8d059e82b343e39499f860085ac43e6259af054783254ebae2dff072082f641c1a236ab34fc2ca4111e0c953aeb8b7fc11760cbb055d8256c16b61f5b0f5d8201c17f60d3b37c69a27c19620c7129ec82da2d13f0b2910599ab62e13f6e653b0497c7c111e0a8f3d8f57c7e18020c9514e49d75c1c0a0a0505ec8bff2f63f0c0105be828cc137a6f2f2bd7839d4136a17b50f8a82c54b03e64ef30f78256c1c760b3b0fbd8361c138e0a2704b885b445a6665ef04c48f20c1c8209b906ad85d6c15b60b5b0fad85b6c1cf60ce7065387c0c141a09cd260f82674c5b14c1f851982c64d6ca0e9d05d985e4c1939581f865887cc46ae609b905c69bfbc17b20e0d24e582012dfdf0c012e6c839042da20e5b06ad8256c16b617bb06c387cec104e0d2704e682324ebde0b1d048e82fa2ebdf0a3304de9084acbdf178d0f5c85d24100a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0ec988c205c1d2e179705ab85b5c17ce095d44707744612bac4e0ce88c35f4186660cf7488a14442e261f1305998335c11ee0c8f2e7285f4b0a237137329b9593cb49ed36147b07a44613fe7736d488c2abc1d1e1faf24eb7c446c54af611055783a3c131e0caf061b8285c1b5e1eaf070b822bcc5e20b1106ae87bb589c1f6118b888344455660857053f8277c18ae1edf0fdb8333c3dda60cf78707a84616fa0a3304818340c1b661f57046b87f3c107e09bf0b7f87ffc3dda94110fe282ad511c217af5d30834442e22088f04ae825fb2823a01173b0825fd74c25d7706ae82c44111dd81184aeba38330230c9538f47a046141654b4d408fc0443ddaa01148707c047a0220d5d07077404774c20e5d0f8882cfb402308010f8c822641932d7e10bcb826dc15be0d0104408383d74c20a6116b075f8717c2a7e1055bb1f834fc39be163f0cda341a9617f3070d8388c8a219be184f38275d74c20b11331b62f866b4608f104f382adc12ee1777067b830dc13ae0c95236b9e8dbbbc30b750fcb836dc2f6e16df0f5fb67841932368d06a58232c2fe6090b070d8216ca7e25c26ecf0d75dc18ba81e10bbcb47841abaf1e1ec20ac78614ba5cbee8f0c25749eca090f05309054b83c30b11395b607877dc20cc92e136fb861aba090eef70c300416fa095906ac8305c106e174f0be7ab384d186e761056783494eb9209f7064a85e643ff21f7b067d82bec12b61f5b066d87aec1a7616bb417087d746b8182e1860e87b3c54362f4b336b9d854b7f5ace18530b9384131e83c139d2827dc16220acef270f9d845565a4e18511ba38389c3c8e154709a7941026e8e10b88bc383d1c30c4d36136a3863e1e8f60e470c2ebd01c188e18611b2d83e1c30e7f48706c386189a0b233613643861afa8f61047ea038381c3fb61061960387cec268c30fe287abd1d82cb6105309810cc5e18f61ddb0acc854ec2e7613ae48d00bcec30c4d24eb69d870ec20c4d205b61d862e220b3efdb0c248cd46dbb61d9908298556c28b6165b06ad862e227f4ee5b0c3874e6bd8b6184918204cd3ca3402e9b0c20041afa0d810fcc8216418b2081705eb8353d6ac21fc50747b158574c20a6140b06d58732c2c5610747ae98414c268e4e2b0ee98572c20d5d0f7b6e5863e220e5d0667665878cc2ba610530993c4e54a0d1538c19b8dc9d6e524f1f3e8d10cab018161845a993c4b9ca171139529f8e4d3ca0ccf4b30839f4e3366ee505cd659863fd60a0b06b599d938cc31fc50f7682454b211ba618594828cd66420cdd04ee8377417ba17dd06ab825dc16ee0dcf0bef82afc3d7e1eff05ff85ffc1566eba15dd082ebc16ba886106ae87c3c192a846155d0832d59741846186e282f142f8a0e1f057785e64b106311134fd62186fabea061064a83874a6bee3a10fbf681863e1e0d1555d085f1415de0e1d29af87dfc13a20c1d0ffa826b4128e0d4704ad82d6c1cb60b2705c38c4444865bba18fe28348c122ac4a0f5d0d275c1cfdaba18611b4e8397430c9571d087dfc13da32f6e9d0ed2853642f4a0f1d0c2df43feabca17d50bba84139a0b8d0bc6a268412eaf9a104ad82c9c957a1f030b84830e4113a0e0510968371bf3430b7d0fbd8271c1cce0e050f8e9450ce86189a185be9620c8d1a1f030b8492af4bd9a095b1b5287dec138e5cd705a187c73dd4331112c418c444119a0b270b938256c16b609c70413822741792179cfd50c30042fc61ecd05e685e3462221f2305938329c12b616db04a387e9c15b609ad0f5696d442ec5bca186c382e1c12b60b5b255e8371c2e12089cfa50df57ca3bdb4a1862e9f57c9c720ded05ae839fb894317796d909f57ce286b14137219a30c3efe0e7f0b7682d7416facb217b208282c3f36be411ab6837243fea17f1044e8271c1b8e0bc704ad82d6c3eb60e5b059382e1c168e1ecd121987ab43d86d440ed90c317536430d5d072e839fd96430bb10f768d68c9e05b3218694830cc997ecc21056e85b742e660957073b835dc139e0cbf0b5f85bfc13fe0dff06d79dcdc3f8a0d23048a831343ddad921749085c3bb2430c9906ae9a30bd2430bb10bccac88418ea1715044a8357c133e8621062ea4884183a1ff521c496944fd7e0cef0fac87bb483d24d431ddf85ce46aaa0a1f04a0916fc457986218faea68842efe09ed3307668863fea5a5106778315482861eed063e6c8863ebae2214910fd5042efde221860e83004cf2e75d70ffa9fafca90246e50bc6a71041c81cc218694830cdfb820e9506ca82e54192e0cb70b5b8253c11be0cdf051f838fc115e5a4f0fe28348c122a0c4d27628303d8042f54106ef7008616fa1eed25a285e64183ad7c1046e8c034c686362d0f61905b486d9d7c18b8a8225410be1f1f59e0820041c36091b068d85fcc10160a0b05f982aac3f9624ded9e0c344cb18a0c63052e9d4c412ddc3c186919b90b07830e233e4a7f706b8d20d7d047e820041afa8ec1042c831642fce0bd7048087c041d1e1fc50691824549a860bcb0fe5820ac185617f305058382c12160d4b05cd87fac13360c8b1b46b7b043fa61eed38cd77b061cba0d5d05d885b843dda5f68c760c20041a529f410548826443dce0b97050082c04142e71370fe28348c122a0c4d0f76aa30418ba0a5d06ae8379d3982dcc10616972fc2f7a0ce3315077306a6460a56ce60c30cc3e660b9b0bf982c2c17960e1b0689a930410c60a56d260c30b43fea5cbf054c85b84bca216f9046c8245b51836837346183264153216e15aa08344c12260ce3061987ccc173617f3064d9689b3e8308010694ba50419e20af1070085c04186e66370fe28348c122a0c4d61a08317414ba0d5d45a0996fc13da7322c5a0c2a6410fa93410616be50326837fc320f491a747ca9c341b41bac505328209d778a082a642dc21f5d5ca0830b5ea8309ed7ca06d5061afa0d1b050587f2c1d3616f90bc1820cbf28308632e786e506ff861eed1b266650619321ec8f4a0db2fdcc820d5d5b20bc5063dda68c2d8a0c212c1496) (ReplayFast.packedGroup 5 0xb1910ff5ba0441b5dddd18694a374413520de706aeb36431ba3722766c8831741aba0e0f061195c8b4ba3080106be8360410b20c590bf382f5c129e09cf5ab0727461992ba610530a87443f8a0ab5045aa224343a3080106beb9b441b020859062c85f9c17ae094f04e787bb56ac21f19044c832d519a1e6d1d5688365c11be0cbf0f76a804573220e5d058882cfb55a3acd1058883444b49e7137329b9275c3d5e0d230f76a8044f599fcd1855aa854379a3b19106d77734618162e8d5f207b3461bdad190d668fa4441622ba60c668c34a574c20a61646882c441a227137329b85ea41a9617f305e592b954022087d2a5b7234723220de704ebac34610fa7d5ee868c2dd4172e0db70fa78337c2d7e1fbf67a883264156a090f60f0b7e439ea3a1510f76b6783eea30d235ba8c20041abaf64158a0ad505b4820a0b06e48272415f216f90fcd833041942ee4105c07cd4618020b7d0fcc825641ab21fe7060b85f5c106e0b4f046785f3d0aa28d5104c77354693ae0acec6a8ed54587820acedaa8c31343ddadee1062e9c7a41992f1e0c2a8f654530221eed6f70765461a4a1eed6f70831741abad15104fb7c546183a66d70f67745462f320d113afd87fe342a30c0105be83714178a17c50fe2822d5a4a21f9904ac8356416b20c17041b82d3c119e17cf04c787e3c171e624b452882b3c1bda9e91064a96feb14a317110ffca60457f21d251c12883a5c11be08af58c89693b04a3bc510f76ab64378a3ac5106cb82abc3ddabd90d628c30041652ea116028821041b220b910f6b8385c162e0d174828a81449e6617110bcc9816511c216ed05b8838ec4a223732c828c29d49e66a051a4eb8315b80a3ba614028c29851121ff91862eafe463dda88e0efc8c5cfc1bdadde0f7c8d275c13bdaf918594bde441ad2ba60fbc8ee984152a0a97055b8353c15be1fdf0f76a23841cba0d5d04ef8283dd4220d250bcc9620c6222728305ef8cbdc178a17c505f79a7ec1addbd918bcb8233c15bef0115cc86b6462fced360e6c8f1644112208574ac887f15cb219591d2c8b964763220a16d2c8c5de4d185c591f4c885de43f8a68c2dcc8c5e5c136e0abf48707a64711c2179704db82afd1ec20aaed8c8c5c4574c1d1918626a7a4323230c99055a8379c121e1ef7060785c3c13eea010cf48eb2452522e6916b48ad244155e0e8f527075a463f3208cf73b079a463f8afa9105a7a0f0413edfa91ed488237d81c1da918400835f561c20859062c85f9c102e0bd704a7ad5832523095d06f38275c3dee0e0f0607827dd69220df70fe2b0f03592309cf065f9d3c5b022170eda48d833dc92208df2d27792461002f891064082a05cec1f891e9b0b9d8416ea179704db82afd76c2a810c448fc444189a0ded5788b1c443f320b4f046782f3c1c5e098f44708344412ba09f6d788c2a541a9e0adf0fef824fc195e88e1068882574141dc711d4888344526229b1105ffa744336239d11066e8355c12ee0dcf0bef82afdba22))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xf73177c882ec576620a9504cb8353c2e9e0adf0b6f87f7c127e0d3f0f76af2c4195e17114a58abe437963bb31054a8353c15be1fdf049fac2c4141e0b117258a52c618ba88e0f258eecc4152a0a9704cb82adc3d6e0d4f0ba782b7c2dbe1fdf049f8348c9e05b0b1dd9882a543fbe093f069197e338163bb31054a82a5c156e0d4f056f87f7c127e0d236e68ac0c3ee63bb31054a82a5c1a9e174f0b6f87f7c127e1eed50086ecc618020b7d4518829043f3209590ff38305c2fae083705a78233c179e17cf0717824bdf9a2f3510b8c87c6411320c990f9a832d46d1a09f706a585d2c3e9608cb0bf98282c1c16090b05e5824ac19560e1b0605822ac1c56085b6318b04c41622cd50e098ec344a7e2098f0692b38c410460a237b1882b3b9c632a8d3d0696febec63a6312821bc544b7f64d973d06698c618ba7d5ee318c3254112a0c2304c78313cfabe5c43043e9d7a4171d8a318600bdf441082089104f38205c1d2e179705ab85b5df9a20bb15c1882985c8620b110b8882f9c1c2e0c99070abdd43c8630c5706f6a8044e74a668d4f486e0c7d062a0510626b20c3d0630c995868b5f839063d03106ae87bb59b21b0319ab6add43a0630be750188208d5fa1a031f7e88385c1a4a1eed2ebb8317465ee7034f7e8c348d5fa31eed2ebb831748d45f7d1cbe885edc3d7ed0d0cbe8d71a593a29bd10fe282ad5f9a2ecd15e68829fb37a31eed48c8bb3454ba20bb16ee88255c1cee0cbf053f8bd842e1e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xff9157c86cec776620a95054b82adc1a9e174f056f85b7c3fbe093f4b5882795d062bb31054a8353c15be1fdf049fbbe44189a99b1065783254141ed9b186aeafe43336317790691a26c41abac0b0c4d8eecc4141e1f5d5d9882a54152e0ab706a782b7c3fbe093f6c2087bb576620a9506a782b7c3fbe093f58f0938e32d63bb3106a782b7c127e) (ReplayFast.packedGroup 1 0x5d9882a541a9e0adf0fef824fd67620ab56cd8aecc4152a099706a785d3c15be16df0fef824fc1a7eb3b10fe282ad4116a0caf40288283c192a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| neg 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| neg 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| neg 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124)) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b50 : f 50 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 79, 86, 97, 101, 106, 113, 121, 124, 128, 145, 193, 213, 215, 248] := by
    by_contra hno
    have : (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| neg 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 101 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h101 : (2 ^ 101 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h79, h86, h97, h101, h106, h113, h121, h124, h128, h145, h193, h213, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 101/2=50 by decide, show 101%2=1 by decide] at ek; simp [b50] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed34Bank.L0Data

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
theorem Packed34Bank.L0Proof : Packed34Bank.R1.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L0Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b50 : CertH5.Sinz.extAssign p w 50 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (50 : Nat) = CertH5.slot 49 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (49, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 49 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b48 b50 b53 b56 b60 b62 b64 b72 b96 b106 b107 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3bd81bda05ed04f600f687bb60eec06ed0d7682bb00bb70e760676813b411d801db0fb607b681db436d816dbc06d83ada0d6d02b604b6c02d83cda0e6d03360536e026c1c6d0636811b021b6006c1fad07d681eb06eb7c1758075a1dad06d602d6826b601ac1ead075681ab06ab705560156872b41ff8195b0256005687cb41e580e5bc3658165a07fd0e960696c0a58125a012d0f160716e062c0a2d0116870b030b6042c082d001687f303f37e07cc1bcd05e680f3077341b9b02e604e683b340d98359b82b300b34399a0ccc04cd8233003343e9a0f4c074de1b4c0b4d01a6875303536054c094d00a687930393703260526809343898189b02260426801343f181f1be078c1b8d05c680e3076341b1b02c604c6806343d181d1b81a306a34151a028c1c8d832301234111a008c1f0de0f0c070d0d8682c300c361d0c0d0d02868243004370f060706818341418041b0e060606810341018001bf87fd03fd40fea1bf40bf501fac3be81bea05f504fa00fae1ef40ef5037a86bd02bd61bfc02f50e7a833d013d7823d003d43eea0f74077586dd02dd406ea1d740d75c0ae812ea01750f3a073ac0ce814ea02750e3a063af811d021d400ea1fb40fb503dac3768176a03b505fe0edae0db409b501fe806d07ad60eb406b50d5a82ad00ad7872d032d4096a08b400b5877f07cd41e6a0dfc05fdc0e68366a0b3504fe00fec06683a6a0d35029a049afc02683c6a0e35031a051a808d61c340c35041a87bf000d70fea07ea81f5437a817ab01ea0eea837541df80babc0df813aa01d50f6a076ac0da835aa0ad5016a0e6ae0cd404d5046a803507d560f5407550daa82d500d57c3aa81aaa055504aa00aa8395606540a55012a871503157022a042a801543f281f2b03ca0dca82e5407283b2bc1b2835fa059504ca00cac3d281d2a06950d4a054ae02941c95064a82bf01256089400950f8a83c501c57f80bf06c54162a03141d15068ac0a28122a01150f0a070ae06140a15010a87050305604140815000a87f903f9781f906f9417ca03e41de583790179413ca01e41ee5c1dc80dca1ae50e7e0172c39c819fa0ce502720472f803907d941eca07641b6505b2c09f811fa00fd0eb206b2e0564096500b287df03df6077c1b7d05be80df075f7835f015f41cca06640a6580990719418ca04640865c12f802fa00650fd20f3ec1f480f4a0e7d033e0dd2fc07483b4a0da502d2053e82696027c1c7d063e806907a970752035286a9408f810fb0552003e80a943948194bc3f78094a08a507de0052c3e481e4a07bd03920ddee1b240b25019282ef074960d2405250492804907897c1c480c4a03bd0ede0112870960dbc0c2502de81090209700120fe283f140f88378b05e201e2877141378037bc1b880b8a09c50f5e00e2c1d783d8a0ec503620d62e0ac402c50e62833101af608c41abd006287d103d17f03a20da282d1406883a8a0d45815102514157a01441e45c1c880c8a0a4501220e22c1888088a084500220fc2f07c203c286e141708070b015e0ec2836140b08130b806107a141d0a06840a85872f07214190a04840885f00420f8283c140e08360a0cbd80c1012f43a0a08bc0d05c0a08120a01050702005ec0c08140a02050e020602f0202040287cf41e783ff303fc0dfc82fe407f03bf3837e017e413f201f81ef981be01cf4367a1af80b3df82be00be419f204f808f9007cc3ef01ef2033d03bc0e9ee1b780b7901bc875e035e605780d3d04bc839e019e7829e009e438f20c780479821e001e43f720fb807b9c37701772053d049e009ec0b7003721eb9075c035cf86ae02ae405721e3c1cb9071ec0c78147a023d065c0e1ee0c3c043d041e812e022e600b81f39079c81ce06ce782ce008e438720c380439820e000e43fb20fd807d9c37b017b203d90eec06ecc00783fba05d904ec07eeff81f70076415b202d81cd9066cc09b011b200d90fac07ace07581b5905ac80d6075660d58055904ac80560796783960196414b202581c5983160116437ba08580059c3f301f3207990dcc05ccc07303b320d9902cc04ccf806607a641d3206980bdd0d4cc07b8153202990e4c064ce04980899004c87c603c6607181ddd0d8c82c600c678746034640a320ddc09198177004643c320e180619c143004321c19060c020cc103000321fe907f403f4fc37d017d203e90ef406f4817a609dc09e900ee807a07ba70774037486ba415d005d30e740674813a411d001d3c3ed03dba0f6903b4076ec0db836d20b690d6e056ee1d680d6902b4825a005a61e680e690334829a009a7c38d018d2046900340fd483ea607a802dd0dd4873702ea701d40ed4836a40b50135300d40f5483aa419b80d53c355015521ca906540254c115001521f2907940394e04dc08dd0194803707d760d2805290494804a078a7f07140314828a4045038520c29810a020a400521fc80fc9c0f9037920bc901e40ee4c1b900b9209c900e40f64f0764036486b24159005930e640664813241190019383d707d241e9207481b4982d200d243a92075c0d49f04a400a4879241c900c920a4986d70092438920c480449c109000921f8907c403c4c3710171203890ec406c4f02c404c4806243d101d1303440d4482a2405103913832201224111200881f0983c201c2416ba1b080b09f80c20742406ba1d5c05090484c02103c120e0905040104e1c080c0906ae81570257604080809000487fc03fc781fc06fc417e203f0015d877c037c40be209f001f1c3de01de206f10d780578c05e039e20cf102780478f803c079741cba065c1f7107b8c0ee036e20b7101b80eb8e0d70057104b8805c029761e700e71012e871703177819c029c404e21c700c71811c021c400e21fb00fb1c0f6037620bb101d80ed8c1b600b6209b100d80f58ff022e042e83ac40d6035620ab180ac032c4096208b000b1c3e601e6207310d980598c06603a62005d0fce07cef03ce0dce834c417380a6304980098878c41c600c63828c008c438620c300431820c000c4073a1d9c0d9df05e802ce877441ba00ba209d1807407b441da206d01ad1c15a005a21cd106680268c11a001a21f5107a803a8f0da805a880d443aa01aa302a804ce8067412a002a387a7079441ca206500a5183a70094438a20c500451f8214001440d3a1f900f9103c8c3720172203910ec806c8e0590099100c887a403a4606901a91054886a702a7780a400a7439220c9004918224002443e220f100711c3620162203110e880e4ec1a200a22091100880f08f8327038440c22049c0a110108c38201822041104080008e1fe00fe103f086f802276009c1f1d078e82f800f87877801c741bc205e009e1807807b841dc206e01ae1c15c005c21ce106700d8ec11c0163a031d0e8e0070fe0d1c1f61028e83d801d8436c305b001b0875841ac00ac38258005843cc20e600661829800984123a1c600c61e011c04610430801807e860fa007a10dd082e800e870ed006d081684134003430f50035086a8415400543e1ca00ca102508228002843e430790039086c84164006438348014843c3a0e1c061d8248028740242021c1e21e0e20062105108088070860c200421001087f003f0703e00de082f0407803b830e0e06e08170413800383f0f60076081b043580183a0ac180b0073041982041c081dc0038098208c100600ff6c3e801e8207410da007f6f05a001a0875041a800a8304a000a0879041c800fdb81900290404821c400c4181100210400821f800f81f03c00dc080e043b001b0304c00f4083a040d00150380a006fb417da1c800c8181200220401021f000f01e07001b01058080c0074060d00050104808040078070700030082804040038030600020080fb410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ae9044285ae43bba26190bcd87e6c17e61ff30ef582d6c18960c6b06898946413c6161e928cc200412f21e5f0f4a8d4441492084d0610827324c331dfd14f48780c10d632b105f98587c16b615db04bc8344c3cbe0cc30f4a87f4a5fd30c010b548359c2ece08e70b9d82aec1b760d7b057d82fec13762f6894f4c77f43c0632b10b0f825e43cbe09530f4a87f9255d30c010b548321c2d0e1e870b9d82aec3d760b3b0afd85dec13f62f698520822a419521ec118244ada618021dfd05fe8776448520a631b148b2a42d722ea90bc185ce416720a4104cf82cec2e760afb0454832a417121df111d48780c19c632b106898587c16b6097905f98797c10d60c950bf248ea62f361f9b05f987fcc17560aab0bb28bd44192a34910b0f4baa63bfa0d4305bc8780c2c3e32a98fcd87fcc15562f509654c20043bfa0bfd1a9485e0c1a861e030bcd82fcc1916172b0b2287d4414021e410eee8d1425a530c870b424d4a618020bfd0b9c8290c148216851f14c2cec5c53173b06434d8a618020d67047385cec1b760afb04dd832a41b820a409214c7914162628298f9587fcc2eb520298600877f417fa291110248d9244d921e39049c858e41482178304cf82cec1a86173b057d832a43be20b95190449b2617fa1e85044285ae410463b490fcd87fcc15560c6b1a188ca2412f208a90f2f82e243d2a35109da4c77f43c0632b10b0f8ca244a920b8904544952612f21e5f0f4a8d4446d123e4984358b92617e615da9b24c30042d520d670bb38239c2e760abb06dd835ec15f60bfb04dd8d04260930d09100848126194a0a750b0f8cc243d0a088505bc825e43cbe3289045482e246a22086b063582fcc3fe615db0fcd8da263bfa1e030eee8254c3fa53289860082ff415f616fb0f7d85cec11760abb059d857ec1ace17bb0bbd829042f060c431d884cc2618021dfd05fe878e412720a41059d826ec2e760dbb057d8239c195217830ef88350c64132fe105d58f02617e6179b0f014d0262d520bfd1518883c461e20ca505528587c2dde0d790598822142d0a1e71049c87b442e8a2cf10b9d82bec11520d4904f4877ec17f608bb055d8791c2ece0b2505e185e0a59e316a90afd8591c71e309e9055a8249261e3369113b8483c62ef60abb0f7d8ddc6119208a893b8c77f417fa0b710f3885e4449622eb1044285a143bb20a431d3885bbc2c8a1f2b0ff985d6c49213a718ba2858e4133e2bb10bad87fcc2f561dfd05fe8780c76620d430ef885e0c195227b186b38eec62e760afa95d8c77f417fa0d130fb18780c1a860ae30bc18587c16ce0b25045d8791a5d631dfd0b5c835e42c3e2ab18f018cac615c60d13041282d6c17e60caa9258c5e6c3f360bf30ff985cac16b60aab068987d8c56613b3185ca8bf82566317e305be823b4786209e304428587c3bb216450b77857442e8a169d05928229c2e7616469518c321c418222318b9d857ea786316b906bc8d0c65ea2161e9218c300417fa0ca505528587c2dde29111ce88290413760dbb0473889443d0a1685049c82de42f0539d18b54835e4166216850f38889443da20d670bb385cec15760afb05fd8b34611520d4904f44934649221dfc9c68c2b442da216ef0fef82a9459812f5186528278c104927518600835ec2ef62d810b9d82aec16760d670f7d85a1c44a208a9065485a141b821ea1052049946190e08849d28c5cec1ace22509928c23e42f05225185fe82a8c194617829a28c20042f360a5b05f98782c2e561deb0f2d82d6c2c1615cd0589836042d820b0d0460859142cc525918efe8780c19861fd30ee982e5417252e91844e8a1026d230b3116488587c55230cab1948c278c17e63c9185ad8344a592317d11c484d24612f21e5e9248ce7841a25389185988587c13c60a249048c35e42d093f1186bd8bc462e760b3a9b88c77f412461e029d88c5aa415a217c10f38834245a231f3104f44d4462d7209790bf28797a52230c010b548321c2d0e1e870b9d82aec3d760b3b0afd85dec13f620c11a08c22a419520a41068482b44402309e904cc879c25fc31dd90b1c85d94133d3be18554830cc3c7a093d0f7e4f78611520ca90ba4897862e1209e89cf0c338c3c0529e184008344416222c810b52886844ac20d810ef98202c2c160bf306058782c3b96082b05ad87d2c14b639a11ed082c7411460d130efe8780c2d860a050b0282654147125618400877f41a220b111640886841b021df304058582c17e60c0b0f0582bac3bd60b5b0fa58296c73420b1d04518344c59823da10f0182b0c518209cd0f6e87c327b430aa90619824cc1a660b689cd0c2aa43cfe0bdf05b44868610021dfd0bfa87fd43dbe1f3f1a008a30417e61dea9e50c22543caa095505cf859bc3e460bd90f024828618023521065487bec13f60abb0f5d85dec2f8e177104e0824b26a430c010f6082f04524317711de0824b2424316a90bb882dc413a20d3104f44e88618022021045487bec13f60abb0f5d85dec2f8e0b710b50878b240430c010650826846f830b710f168ef062ef62bc1855d82f1a67830c0106bd82bec16e20ca104544970616760cbb0b9d82aec1af60afb05fd8db0611520ca90b5485dc416e2161904cc827a259830d1d053182c4a49830a9d0646824b251830b1d045187b3241830c010b5485a1c3d0e0abb0f5d85dec13f608a90654832841a921e710b0c827a252831f490bbc822a4110a2e4184fd87aec3d0d264186548e90617fa0afb0b7d85cec11760d670bdd85e0c171a17c09420c30042d520b710bb885cc4116227818b688274457030a4104f4832ec7b030abb05fd4b60617fa0d7b0bbd85cec15760d670b4387a14110a0823055185e0a75030bfd051982e8c10c60cc5040f4b20610020aa90637859bc16de0d8105b48202c5e030c0b0fa54dc06155216ef0bf782da256030bfd04f282b9410861e650bc185d1c3d761f669480c2ff4167616bb04dd85cec3d760dbb0fa385d1c11ce1e650bc18210c2dc93401840082aa43be60b4b06c085afc16d1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0b0bcd891363eb624909c26c2a742ba217709826c327419620b709fc6c290c2f052f8d84008296412ea0b6b0fb582fcc18161df30515858144b1b0c6106b083602531b1fc118c6cca34180a3e8d8415828ac17e60c0b0bcd87d6c49a1328d84008fc3449a2179b052d82fcc3c16082b0b0588c32411b0d4106c04fc3610020b5b0fad82fcc18161df3051588c361b020d410b024b43614c62f79166049436199208a89c86ca3e417b2099f0f84832a42f8216fb045d85eea741b0bfd0bf185e0c3d463c0d86b385cec2dcd340d860082ff445aa2f7506828208c44a22d8106b38239c123a173b06dd826ec59ea3af5065282a942c3e16ef06bc8290415a21e710f988589447893af5981a830b45d6a2bd517f482e3a59eb0a75042a87a54606a0b8f0f2f830b42ef22fe897bacab545f6a0b9504cf8b5d43d0a2d95042a82e3a5aeb1dd918ba85cec1af6091d115a4c5d617fa0b3b06b38a9d42f061f790f4a8797a54eb0c010b9c82ce41482099f0bbc832543cbd387585f985a6a50eb0bf3050585e6c11b624d097dacd0d43bb23d3505c78dcd4123a2ea9175a89ae42dde2429053187f7c153a3035051e897025d6b1dfd06bc8587c65621e031abc87e6a456b0bfd0b1c82ce42dde2429053187f7c5d520a9d0bc18b2e460693735851e89d424e6b0b39069c8acd62f0608f9052048cd61b2634d89e9ac77f414b217dd04ba82dac3ed60bf30605832ac2f360bdb0fe98780c67720cc30f2f8209412f2161e9a1ac7a14123a2d9515ea82e3a606b0c0105b885dc415420a4113eac2b4451f216ee95eac77f414b217dd04ba82dac3ed608eb05f98302c1416179b05ed8236c6dab1e030fe98330c1a252ad58600893542d5122d5860085aa43c463e55126ac3294154a161f0b77835e416f226b916c087a14190e0a870b9d822ec167615fb04238290415a21e710f98858944f713e55932a8587c65523710932ac25e41af21e5f182a82e3c14b216951a2ac25d416d6385585f985e6c6e2130558f4a8dc4467721f9b05f987fcc1916172b05d582aac187a205896cac30f470b135958efe832ac2f361e0305a18230c10493e958efe82f7c163a3df905c78296417ba34651c8a8587c7e2a0d230f0185e6c17e60b6b19724fc5665ca2f158efe82dac11d60bf3050585e6c11b60d13168ac2b8c3c053515853082d841b01391595b285c8c7c2a085519a24f85610021dfd0b778c794110a1dd912148298c10aa097505b585dac3ed608eb05f987fcc18160a0b0bcd82a2c3e5617eb046d8780c2c8a0d13056187d443c8208c10b664c796190e173b06c38591c170a2ce51afc88b9465cb085504ba48b963bfa3c0905b54b396124a0b25045a87d8c3cbe0d130b4a8fd9611b609751bb2c282c11d5276584f487cc459e12b65840085ae412f21e5f0b4a825d416d61f6b05f98302c3be6086b0f2585fac2fca084906c082d8414520ac10b918573268cb0bfd065282a9414ea161f0b7785c8c668a16b906bc82de412f226b90f2f89b142c820ad11d92835ec16f6177b0b9d822ec15760d670bdd8211c2d0e17830f4287e0c18861ec50be085f543be233b904cf82fcc3b960bab1392c20e42ec93b258b5482ff42fc60b7d0f3885dc419621f310b1288f142e7615fb04138359c13d2172d0bc1820d4118a084706238291c11760abb06dd82a1c194e1fbb059387a142d3a1f83062185f041232176c91e2c5aa417fa0c870fc387a14158a08c50fc1820d42f0609e91b62cf6042ecd26c5860085aa42fc60b7d1f3c829042ba21ed1059d832ec2e760abb06bd8229c17f609e90f9882dc411da169c99a2cce14528a0885049c858e4760a3d0504cf4a516180216a90bf182df4190e16870b9d82aec16760c7b0afd8591c2ef60aa7052082cc43ce20b711b6c857443da2169d04f483074570b16c905d04ce162d5217e305be878e415a20885064382a1c2d0e173b045d82aec2bf617bb042385dec154e1e710bb8832c43e62169d04f4820d43d8a166d1f82c5a242f812f0586c98239471b208329d82c2ff42f0622391a0248c162e760d7a9e82c20043bfa0d430f0185e6c14b60bf30f058292c17561deb0b058ecc410120d810530827342e420c289a02c5aa417fa1783135c82d9c2ece0b31045d82aec3ce21e4705fd87b442e8a38f09efcc5724107a29589afcc5f4419c61f8d068982d6c2eb61f5b05f987fcc1816081b068d87cac2fd617ed0566834b4115a0cad06a24a3e62f2216d1171c8e3427ef30b5b05894bde650520d449bbcc7fcc3e5527798efe8bd443c060aab0ff987e6a7af30d39059c88ae26af31ff305558f0c272f31f830bc14a5e63ce217d1154887f127cf30c0105fe85f8c1af20b79052082cec2e760d7b064387e1c2dce1e710f4285a8c2c4a1f8305624bee6188e0abb0fdd49ee613d2083504624aee612fa179899dcc77f410d6179b0ff28d6e612a61e0292dcc2eac2d360adb0aed85d942bfa0833055e82e4a4d730c0105fe878e4127222b985208f2e62f062cb984dd836ec11cd24b9860085aa42fc60b7d04428321c150e16870b9d822ec15760b3b063d857ec2c8e17bb060385dec154e37d9052082cc458712e398fef85d6c14c61ff30f958351264731783111cc35ec2e760d66961cc79c416e236d90f688574413d2169d06a483074174137d9860085aa42fc60b7d05688ec443ce2177105e0832c43e62169d04f4829b4106a0d18976cc20d43d8936d98b54879c43e4a1ed1055a827a245b3177b0bb84f36610f232b0966cc2fcc2f3534d98419893663eca38d98eed87fcc2f5530d98efe85cac3e560bf30ff985e6c2eb61e03068985b0c65613d598ef982fcc1a1535598b228791414c61f5094acc77f465321e2306918780c2f361f9b05f987fcc1916172b05d582aac68b32859122cc5a1470b32a3115744a1662d723c31102cc200417fa2ae917f487a143bb22f510b0f82de412f217830f2f824e4167216ef04cf82a942c8a1e45064a8298c2eca17410fa84ca66681220290b7782a9456d2) (ReplayFast.packedGroup 6 0x173b045d82c1c3f0e16270f238b64c103e2e93053887ec45e860b191b298f38c2f36085b05f98302c16d61f4b051d82da43baa0975051a85c94193e2e53859a85cca6ca7345305f9820ac16b616051b0985ae4164a0c9e9a29c20043bfa1df30bcd820ec4bc61f5b0605828ac3c0a16050bec8360447271fb90f014f64e79c625e296c9c57443f4a0ac50b6285f541971319385b482fc414513e939dd8832a25d27088d05b64da4e2bd20b689349c5aa412b20b5904f44ca4e18020d7b05bd85cec11760b3b0f1382904151a16d105b64fc4e2bd209e89789c30044b8220a105204ec4e15520b5b0bad82fcc3fe60b4b0b658804c16d20b51050c4c44e3c721e849089c2fcc193e0b5b1b09c884c1a2526138b7185cca74270bf30bcd820ec4bc522138efe830cc15c61ee31209c780c70271733042d8c04e18160a3a9009c2aa410b20c5905b44df8e16961f4b066582fcc18161e0b05ad8216c3c7625e38efe830cc1a2631e38f018238c2e653ee395b187d6a5dc72cd905b54db8e3dfa26e3853e82da275c70bf3040d8346c1a5a17ec9e71c77f416461e029a71c7a14150a0da50efc4a38e3fe61e1a9871c20841b0120e385b487f441b012f639c3a85e6a6ec7169b143a8366a76c71fd5068c4ad8e18160bda99b1c298c59821e510bad8dde4168925638bb287d941b261e0898b1c7a342f812163846d8282c1b352e6385ed8d98e1816099a9331c301414421e049531c20d42d893263843287a1244c70c010b548297c793a0ade9231c2aa418660d6905aa85d543eaa08d5056b87b5c3eee0cf705e787f3c3dbe09df0b1f824fc1a7e0ba9104e8f80c3c462c83063785a9456861f951951c300417fa24a31f61822a2694708890be04928e180216a905fe82e24123a31c306548a30c2e760d7b0fc38222414821f3b065d826ec11760abb06dd8791c17f608e70bc187e0c1486250d0f2f8cf0c2c3e0ba512e082a743fbe34ad0bf28bbf42f72099904388eeb413d216ef0f0c87b1267871eb91c4e85f927b871df30b0582fcc3c160b5b052d8934263870c0105fe8fb0e15f616fb0b9d822ec16760d670bdd829042f0627d505218310c4e8617c09461c30042d520b3b0afd8f9b25e870c0113c085aa24e870c01059d8f87256871fc10fca824746d2208011dc182e943f4a161f0b778fe0c115223830f7d85f341576177b04f1825c41a26179105ad8c3642c8a0bf30bec877cc1b013f8385c487d243cbe1eb916014ee0e4b0617cd19c1c2324470708a905d082bec2e760c7a92c1c300417fa33c105b885cec2ef60d67055d85e0c3df60bc70621822a413420a2c9641c30042d52086513a88247444a20d670bb38bfa42e760abb05c082bec67820bfb1218822a4153a369106a487f7c3ce2320304f44f80e61fa3a0306378219448b13a038b528f00a54070db919584c80e2f221ed111264f00e5ffa37709601c20042fca086b063582fcc3fe6082b0bf98feb25ffb0bfd057d827ec2e761ebb063d8359c2f8e1783126087f7c1a3a1f231b4882324169a0ba0977ec77f43d7217b90b0f8780c775a0ba50bcd85bbc17e636d905ad87d8c1a2530fd860082ff46fba385917f485a142f060c6f0b5287e54417a0a410b2088284131a1e1d054e832743fbe1f231a5689f547d7a1e5f1de682bec2df61efb0b9d822ec1576097b06a382b1c2f76177b0f38833245b7a16ef0531890a43bb2390c96dec22e42f82222d0f8487ac42cca0cb50f0a4faf610022cbd0bf28cee417e60d0b041585814184216e0965ec20043bfa17b905dc8f172517b0a5b185ec782c2c1520bd840085aa43bfa0b3b065d897042e760abb0f0e82bec17f608a9065482e243be23bcd0f2f87c8c695a17e50bdc82ee43c06179b052d85d2417e61e0b04f482eac2c160b0906c08267c3fb217649beec2294174a1fa504328587c2dde0c6f1c2e836e413723d5d0400830043bfa35950ffc8780c17e61f9b052d85cac3fe61e0b0b22879141556160b0bc88298c3fc60d810fef828942c820a9d0be8829047e2209709eaec300417fa325d0b2082904167609bb0b9d836ec2b8e08e70bc189304775a1fde992ec20043bfa3c5d86c08b1762c161e0b052d8780a70bb0c0105fe8967415f609fb0b9d87aec16760d670be3829042f06098d1260887b41259259d8454832a41712369d1c4e85f94779a1e5e9b4ec30042d520a9504ca8797c133e3c9d85a482c243e122b80924ec88c413d1389d85358302c2d562f50904ec30042d5216b9170e8cbb4174a086504fc87c1c110e173b045d82bec3e761dfb04548f9b419513e1d8444829025c3b0c0105fe87a841b4208a9057d827ec2e761ebb0f838359c2f8e1783197682294174a1fa504328587c3df216ef06378a7b43c460c43051687e543c3a266c94f6c93043c5a21ed8fef8787414c62f5104f1832ac595a09129976cd03418de16a50fca87c8c7ed924ed8b54822a419520b490684827a27edb2f8d05c788eb41af6177b0b9d82aec167615fb0f7d830f4180216a90454832a43d423e6d8520834246cdb174904f4499b610021dfd0fe0833e42c3e32b10f0185e6c14b60bf30f05820ac2c163fad8b0288234180937ad8ff28f9243fa53bad8efe8b30478120b5a91d6c2004123a298d1f4685814180a0d410eec8fcb41002328d06108d2b42fca1e5f057c8587c55222f509656c2fcc16b534ad8435831ac17e61ff305ad87e6c49a13f2d840082ff4669a0a9d0fef8ca341042162119e685bbc187a2fe90bc183004505a0a4105688263452f2161f1116822241951322d84ee8bc12445b0afb0b7d85cec117615fb0bdd8ec42505b0b3b0f9d85cec11760afb0443857e4779b0cc9061e822a2679b1dfd16608b43417b20b5b0bad87d6c11b60bf30ff98302c14160d1b0b8d85e6c3f161f1b0b6d82f6c11d61e030b04825d419c6081d0bf6823f43efa0cad0f4e836741726083299a6c5aa416e21771181a85e443e760cbb045d82aec110e0bfb04fc87cc413d209d10f6887f7c449b2d0d0b774f13617e6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaff05bf8e21e4d26384c9443c2a742ee130878b3f825fc2fbe269317484dc1e180215fb05fd85cec15760c87065d8baea5a0f0859062c8296468020bf30685877ac15c216cc9703c30cc16b6260785f98d66a740f201304fe4a81e3c8217509903c2d6c11b60bf3050582d2c1b3620130afe4a01e3d7a290a9803c77f418fa0cf30f61820726ff71e7510098a7ec1a252bfb85f98292a67f70aa9061982d543eaa08d505d488b545ee929fb965682d2a63f7387504fe487ee13fa15fd053e8e2ea6df71dfd100987d2c1816085b0f0148bee3da209e89e7dc30041af6177b0b9d82aec16761687175d483ee17fa26b90bc187a145c520d669dbdc5a6c16b61efd0b768244a7af70c3316bdc984c1225357b8619824ac1956083b04c285ccc3dc60824973dc3004190a1e39052082cec3e76173b045d835ec3c8e1e711c3dc5d141249287b8f4285a1416f226b89fddc3004190e16870b9d82aec167615fb0bbd8c6ea7b771711045f4b6ee6e2217dd0bcd8e1d42bf929bb979d828ea63770a41134982b443ce12ebb9889829026d770a410b9c85e0a7577171105fb4aaee4d261e70995dc36942f4a0aee9e5dc5c441a220c4e9a5dc255418aa0d8e9c5dc2aa418661ebd1b85482ee16d21f4b179dc302c10b63710939dc35e414813b3b845d8211a56770aa90f5e82ab416d20a990ef64d4ee3bfa0d230f0185e6c3f36085b05f987fcc1816169b05ad82c6c14762c3b0b718d76a58770c33048985ccc18fa1efd0556827f4199a1dec97edc20042f620a1905e48250413c133db867f85c8c7bb70d7f054e8966a6bb71dfd1209830ca73b71efd0b7682eb263b7174306794876e10020aa90efe831f413fa1efd040e833343d7a1f4305b485cd43d32172105264a36e10360d1b0bcd834b446b52f5b8430836026eb70aa90619829f46e152b5b8ff68cd6e63d60b5a91adcf16c3bf93d5b8400830cc3be6081b068d820ec1b020d2d0b1082fb46cb70c7d0b994996e10020aa90418830c47665225b9309830ca78b717ed0fa18780a68b7098b05c582fcc3c16083b066d8fe6e18662f9b93098344a6f3716a906ac8586419512b9b8554857f42fd20a289ecdc5c94193d2d9b86198d66e1076173292cdccccc461617911f0d85bd43dea271b0b6889a2c5e86329305b885f443e620c9f04f1822343fba289b8516824b42f1a1e2306898eb8c16b5271b860082e043fba268b1455830042d423d2b118282dc27237268b05164a46e2fc615c70b73883ca7c37202b04a78a06c40260b4b0fa58332c17e60c0b0f0582d6c10b61e3b1fb94a06e180216a9061e8e3ac103e1dd105e8887ac3cb209e90afd82fec2e760abb0ae3832ec5dd60a4098f5c2fcc1a3521eb98558dbac5dd70b4d14554dbae180216a9052082cec1976173b055d82bec17f624eb9b36822a271d70c010b5485d642da209d118558c5ac4b820a4119e085cec2bf609e91090835242ef608a9055d87bea62d7086505d287dbc193e2a6b0f118e9ae111a092c9535cd84c16b6175b0fad8236c17e61ff306058282c3d56086b0f95828ac11d638ab0b9d82bec195208a905c48faac17b209d504ca830142c8a15c504ba4faae18ca32ab1131858d43d720a950bf24caae3f821f49056f858d43d720a9516014e2ae7a5628ab8446828b261570c010b548571c2f8e173b0f5d82cec2bf609fb1668829027a57358b06004b4ae3be6080b0b0582fcc18161e0b05ad828ec14b625e29b15c20043be6083b06c08978c1042350a9e15c3004151a1ec10496832a4505717c71815c7aec13f5202b852c8df2c6d952fcb8aee8e22a6f97398b044689a4c12b215fb17a185cec2b8e162704b6832f42bfa16dd05a6828b27d9715dd1d1989b2a6d973e4b1d6549b2e521609fc9d65ccb2c2ba2081e9965c5b44729634cb142587dba69971dfd061985e5468a60bf3041582dac16b61e050b0282c4c1a2616c305228780c12ea085b0fb98bdca7297284b0f9187dba629715c710a5cbc4414813e4b8b688a12c3ede330b0ef98202c2c160bf306058782c16b60a3b052d8f64a50970c010432822344d1617dd1cc5857f4197a096d0b1387f742e760a2d1ac5c2cec4b170b4d05204e62e2d360d9b05f98282c2f36083b046d8fdca4d170c010ae382f1c2e760abb059d857ec2ef6212105204e22e15520c331d19827f47e170a7d063e8dc2e16d2173306658782c3c75330b92c68200246173d7314798d02a5a171ee30b994d42e1b620cdb0f0582e2a52170aa9061982d2c10762c0a9705c20043f421e6106c04e82e16da092d0f13822ec3b8d3c0b911889a4a5817323305b44d02e111a0b6d0b138789c2e7608bb059d857ec16f616fb0ee38dbcc129e26930bb88200410ca1f6f0f918358418c20d8105d28844c3be536f38b54828f4145a3cf31979c79641ab209e89e79c300411520ca904d08f87271e71f7304ba4a3ce2dea1ef51db9483ce3d46092c9fb9cdc444bc52f738605828ec2e6527738bb985cca76e7177105bd822ec3c4e2e929eb9ceecc5d252d7385b487fc414512573846482d3411b92973845d85bea62e709730b99485ce100215dd0514830a41812178906c04a9ce108e3273845d82a1a44e7169b05f985e6c79c635329239c5a1c2d0938739d108bc4a50e7169b06cd881ce17e60a0b0bcd820ec11b625e29dd9c589c3c4e173b045d857ec16f626930bb882e943f4a0865064f8207c4d661f6e9b59c2c24195126b38f918aaca7567099904544aace6c260b5b05f987e5468a52cb386148226413f924b38546834e4151217c09859c30043d0a1685069c8dcce2ef20a409399c5c2419513b3385b487e441b0133338bd088f4a46670c010f0887f84148135338efe8266c1b360c0b0505884ce145608db0b028344c2d861e029d19c57742d7a15fc9919c59f42e65223385c589f4a78670801055485e6c10b60a5b05f98302c3c16098b0fa58582c4fa70bb10bd88214414a220e291e9c300415520c33058885c442fc2161104a787dbc14820a590bca82cec3e76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x249f0bac8e162633f2f510ff282b3c2b9e369f86648927c5c821f28954fc30cc653f365b0f7e48a7e73b609129e4fc339414c60bd49a4fc7a1c3d09249f86d2893da713f08010efe8ed3c7c3e254f0fac8236419b20ad90b6c8315c176e17cf061785cbc195e1eaf048087c04100621ee9f0fc22544a9e1f59062b82edc185e0caf0f57877742fba1f950f4a82e542c5e088f0ba78573c3d9e0c890f88833243e520afb04fd85cec3d760b3b06b387a1c44a231ef84328c2ca43df0c050ba782aa418661ddd0bee827742c5e088f0f88825547b5e2faf0b99820ec17e60bab05758586c16b6170d06898b30413c608cf195d82b3c50de0a7d0bbe85bb416d217ad0bc887fa43bd217650bac87b3c4ea21e711c2c858e4166232631c37cbfa444a1286f8f7e8e8bc3d7a39cf0ae74bebe15520c7d18c787bf42b9e1ebd10d782da27b5f0c3305a58332c17e61e0b05ad878ec5f3521af8619829f43dfa3a2f0b9985b8c2e6a0d1305ad85d6c11b60bf30ff98282c10960b4b04e5827ac1a36093b0fc587cac2f561e6b0475879243d320a4d06798782412ea2b3b0ef682b4c2d5a0ce504a282f52745f083b061d82fcc3fe60b5b0af582c6c1a262cc10589829343ec609e3195d82ab4159e0bed04bc822d42fa21f250bac8591c77623bcc9ce7c2aa41866318f0b99820ec18761e3b05f987fcc3c160b5b0635857ac16360ccb05898293416d20a7d0f1a87bf42fca0aad0b8c82fb2769f0c330415828ac17e60c0b041d87d6c5f35254f9f278b63a729f0aa905a8877a44e49214f853c822827c9f0aa90b71831f4661e0d130f7e82d6c3d7a0bf305a5824ec16d217351427c813c19e5304f8f61877b2409f1dfd1fc7c594c3c052f8f8b3c85f926f1f0cf90fa48f19a771f08010b188869c1039238f84fe831f443f52d8f86198cc3c2e6624d11656820ea631f16e3063e824d43ca60d13067982d6c17e6093a9947c30cc19c60d1305ad8ac5c17e617dd041d824ec151e0a5504378254c2e660c7d049a833ca661f0c330bcd8216c17e60c0b05ad828ec5f35290f840087814180a0a211707c5d841b01360f9a9d890dc2dc6240f06194c83e180216a90b7887bc43e521eb69207ca6ec2e65380f860085aa417fa0c0d050685f5c2bee1ddf045f836fc2c5a17dd0ae385f1c109e173b0f5d85d642bf609fb1ef04fbde17fa0afb04fd85cec3d760d670f4385e0c16f21684967bc7aec13f608a8927bc25e42d0938f786a88251251ef16a906b382d9c2ece173b045d82aec1af6090705fd8b4dc13d216c90bcc4d5de796e0bfc92bbc300417fa0b310f9889ae4676e0c850b128c9dc3d1a168d115c4c9de70ee173b0fc38571c118a087104964e1de180216a9059d857ec148209e9056885a24118a2fb90be04cede180216a905fe8321c150e173b045d82cec2bf60d670bdd8290413d217830568826347e0932b78b88878ba456f16430f624f2de190e09870b9d836ec1ace1fc70bc185a342c593f37855a8f4da5e6f1e851539823124e6f0b3105204ecde2ef63a97055d82de448e53d3784f48b4de4d261ed10f38494de180216a90f68827a42bf61dfb05fd85cec11760abb06438791c19760a4106bc8e1ec1909243791eb8dc42706f0c331b8885e6c10b60bf3060585a6c147633d7130988f5a67af1f2306b748f5e2f361f9b042d82fcc3fe60c0b05ad8572c2bd60b1b0fa5828ec65ae09129d6bc24c4149a17ec996bc20043bfa0c330b99831f443b61efd159d87d0c54ad20d7922b8e1327eaf24570f384bd5e18020bfd1260824b43c5a1783054685d3414812d578ee88962a6aaf1e5b05ad8ae1a72af0d4d0bc14a55e1062265b17ed4855e17fa1783107d8c65c1acd26578ff6877b454af0d2105264c95e1a461e02912bc22ec3c4d3c5792c5858b258af09fd1a2bc31f45b3524578bbd8ea5c79f60abb047c891ca7f2f0bfd0afd82fec6e0e173b055d8321c2ece1e850b42824e464a125978ae88aaea732f15fb1b838c65e2e760d7916944fa5e2e760abb06bd82fec7a2d3a9785fe835ec2ef6173b055d8359c2d0e24670bc14e25e149a0bec944bc2d6c17e63d5a904bc5f8c16fa0d7b045385a742ee13b178ae182932562f09fd198bc31f45c0d23179731827f27a2f30871349879c4478e2dc71c938b99c45ce381705f982d6c57ce16a91b888fe6c194a0b1f0f98827a4106a3ea69c0bc20042d521dfd05a5824ac195609eb040d8346c76cd2be78b54830ec2c761e3b0ff98282c3c160b1b050d8332c1a5a39a10af4827a43e620b1f06528278c578d22e7840085aa43bfa1f9b042d87fcc18160aab0af582c6c3e960d2b060d8ed9e734209850696857a413d21f31058f8329413c60c250bf68570c3e420a4c9733c2aa42d520b190f54829f413d2083515d34f19e1152171519e382bea48cf09390f424e19e1866081b068d820ec1a5a17330b7187fb24f4f089b0b4d8a69a574f09dd1f5388e9e2eb608db0ff98282c19360d9b14d3c26f43df931a786a982f4a434f17210f4c4fa9e180217dd062785c24177a0d1904038301c2c0e173b045d87aec167608270b7d8349c2e5a0b2906548328412aa0a4104b7836342d4a1f230bb68318c162539279f13829f413fa338715634f89e484e09fd063e8ef1c5c0e2d9b1b8882fcc3cb633871a13c598c3c2524278b5485a6c558e0bf304f182d2c163e39a10f988fc4a778f381306194af1e46b60d1299e3c5cec158d23c78b6e8f51c5b8f1e751ae3c804c4b8f0b4b0fa58332c17e60c0b0f0582d6c10b61e3b1d63cdc447f352ac78b5485a6c1b360bf3050582d2c10360d1b046d834b43fda0a7d1cd0857a413d21f31058f8329451b60d129ea3c30cc670e36470b4d82fcc10360d1b041d834b46cb61fec9b23c5aa4186609fd063e829f42e662d9b0f1d82fcc3c161e5b05ad8332c734215e904f487cc4163e0ca515c3c598c12253387855485aa4186609e30b7182c7c2e661f31041d878ec13d20bf30f05857a42d360ccb05b488a1e14fa09fc9e43c2cfc17fe) (ReplayFast.packedGroup 6 0x1f29057d827ec2e761ebb059d906463d0e31eebf48c5aa43c46225105898359c2ece08db0b9d82aec14160afb05fd823ac84020b9504cf8322465e60ca8b648c7c8c3f2a0b1321008dd9411b544918b6b823dc2bbe4710b448c215c1b6e1fcf051791c42c1230d9705eb91c42fe231f7104fb896fade23365b061953c46b0220b12bb88c2fd43bae1ef72388c96fcf62363a1061956c4610021dfd04669e584fc221ff504068575c2dee1edf0fdf85c8caa230aa9061982c4c7b5e0b5b05b482fcc14fa5111868d820ec4c261decbf08c77f4186672110f898224cf42156118bec87f6417a9461184ea825d2f4231ddd0b9182c4c7dc61dd2b908c30ccb8221f9704db82f3ca7415c11840082aa480220a910b48879a4d8c2353b2c08c2d6c5b1e0bf30b71831f41a361feca008d9984eac26d61040082aa43bfa0c330bf194d841aaa0b550baa87d5411aa1ed70fbb833dc13be0c3f0434877742e460b131ee18dd8c16b6175b0fad8236c13fa0bf30ff98302c14160b4b0bcd8786c2fd608eb041e90804172a1f950f4a8267c18de1e5f0644833241a221f290b7d827ec11761ebb0f538579c8ec2090d0586826b412ba1e0306c08b43410a60d430fe08f3646e0232bb0b51883ea8ec3080105668213419da0d81273087eb2a6c3353b31b0cdd8c5b1e0c7d0eee827f2dac30b0f069f90182eac31e0f0b1f90182cac30931040e5158682c277a0bcb0c353c111e16b705cb82e3c2c9e1f8f2030505863bba17230afe8858c16254e61862882194acc317591f4a599861b6e1fcf0f9790182b4c3080105ad8336c17e61e0b0ef982e2c1b02083105d85b186162653811df08d4eaa8c30aa905ad8236c17e60a0b05a58366c6dc570618688823baa0c30bb904dc87cd280c3538112df5fe868482086cafd0cdd8c4b7d6fa19c2c93e864122287abbd0c2004186643a104c087e5c136e0bcf059785abca74325bf31d0dd6042d3543a1bb408788cc48246a122d087e3cab4309550f91859ba8b431f2338d0986841a9e095504775c686172e09550b2b586869d42095505b7831bc3f6e3836a750c5adc171e164f29c08d83a8d431dfd061999504180617130f898224c19260933069987cdc196e0d0f0b87826bc167e0c7f05ff87ffc16fe0d4f0f9198282a1430bb933105828611de1f110400950842d361e9b04cd8366c17e61ff306058282c3be60b4b0495821ac3e561e1b05ed8236c2fa609130b6e8278c153e0d8506d292884183e45c11ed0918841b021fc10bac8aba4dc431685124f85ae42dbe66218f1a87f928c43080106a88e3dc2d820c6ca510cfe5ce842170906ac832a413f63ef70f5d824e4693d7421bee085aa2a8430aa90b5487bf42bfa0a7d0b6e827748582091304f185bb4153e0da53f608586c12360bf30f0582d2c125608ab05b4836142bd245c1060f8fe5cfb8359c104f4823241af20b4d055887964470545c18eea82d441a8959c18b548fe5c50f609e90f43879642e922cf6bf60c200415522f7f043688efc17e61df305a58360416d21fc105a88307c50f61759157450b0610020aa905ad85d6c17e61ff305a585b2c179617ab0b758786c16d26b4104a8831b42d820ac106728286410ca17590b2f8775470b20c1f0b1c8c98ad6830aa90b86831b43fd20b511ca78307c10ca165f0bac858e470b23262b2a0c248cbc8253810afe827743bfa49810f018eefc2f36598117bf579063dbe16bf25008586c3c360bf30ff987a6c4c7d5a418f7d888b494830abb0bbd5c9063f8e0dbb04c358906112a7c40a120ca38c2eb57c41861992e043fe61e1b0fcd8c1fc940237110499834cc1a1e0b7f06a7828f42ba61f950f4a82e54640e08ef0b6f8597c12261f1106448278c6d3e0a9ea5c0c7a6c2ba615fca9c0c77f42d360d9b05f98282c2f3608db37405d60617e60d9b041d8282c11b62d7aacc0c2fcc76f569819c2a85a6a93031dfd0b0d8786c17e61ff30bcd85d6cdd031e0306718244aed031dfd058982d6c2eb61f5b046d8336c17e61ff306058282c3c161df304858212c169617cb0495832ac2f36165b0fc585b2c2dd61e1b0b8582f6c11d60d9b05c58ef843dfa15fd063e829f42dba307f16ff970049402460106da87ed47bfe080104ce87e543d2a0b9516c78343c7b420d810484859242e1a0a191d898e76c175a165104c2833b43dda15e105128853acc030d0f1ed05180684021dfd0619940046f7d4a018400877f42fea080d05d6508061552780106195700610020aa90619878041a02400134009e00616aa175504ba5a0063bfa0c331c4f940063e26089305e95000610020aa90fda88ffc16d20951050c82b0418d923ff8efe8f7fe127e1e0296ffc200415521dfd061985ff43ffa0d4306718edfc14021e011c4f82d542eaa08d504ba8bdfc19da1eed051287b4c3b861e950fca831e25eff080105d68230410d93b7f840082aa418662d8f06aa82d542eaa1f77061f82f7c171e097506c082254189a2a7f0f698770a54ff08010510824843f720bb1063787c442eb22462943fc2c5c1765307f840082aa41922169104364defe1866240f16c74eefe3bfa3c0911df4cefe2f4a0c7691dfc2bac2c360b5b0b8688a7a4b7f08010efe88e3c2dba389f0f118d83c3eb208d9066c82b642db20c5705db85f3c185e172f065787abc12021f01040185f74111e1f230eee827742da609d30ae985d3c2c5e09550f888d37c3dfa0c7d053e8e8fc17e6263f841d8aa7a747f0aa90bc582b2c17560b6b05ad8aa7c18761e3b0ff98782c18960aab0635835ac19960a4905b48305465be09b50f9a87d9413c60c2504848244c2fa20a19053185e44119e08650bac8fd5a65bf097518cf8575419121ece9a6fc2aa43d7a177d112f85b8c52be0b690b9a833cc12760bf30bc582eac2cd60b6b05ad8782412ea3c9f04894a57e1696174b05f987fcc16b615eb058d8244c149a0aad0ef64897e186617331c5d820ec18760bf30ff985e2c17560aab06358782419ca1ecf06448c67c1a6a1e3505678573c1b4a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d2a234c5a14493e16b93434c7f942dbd4869a0348783c3dfe62c8b034c2fcc16954069bbd4822dc161e0d3f0eff98b22ef5308010554830cc90520d6906aa87d5411aa0ad70f6b87ddc19ee1fcf04ef830fc171e612905898d2b47b860b5b0bad87d6c17e61ff3060585e6c2f561e1b051585fac17b67ca904aa829543caa0c6f0f2f8267c895272a99f5e87f643c0a09410bb25f2a6d9520c3d32545b2a617be44a9063783444c65164a9aa949dca2895308010efe8a43cc1520d810b3088e4c2c0960a9840085d84161a1f410ae6833f418d977298efe96ca4119a246306a18780ab6530bdf0eee87f4c86520c6f3194c21947d2943298efe8780c3d8609c304e68598463195529840085e8416220bdf0eee827342b9a084d2894c2c341b0161298f119b8a412aa1f2306375b8a66e22179b0fcd82fcc3fe60c8b0b9582eac16b60aab04898278c2c3e0ba52a148233411460c6f06888fa52a8530bdf058887c8c18de0c3d1a2c5a0a62e764a88a414c2aa4186666c9067e823f493920d3d0b1b8203c87920b131b888777413ba179b24c082fcc5efe0bad057585c3287931dfd05ad85d6c17e61ff30bcd8786c5efe34010f018338c189a6dd0a4e4d5d241626330f05ad82fcc1076093b061985ccc2dc6284eab64c2324148166c9b26482aa418661e3d049e94e042df972c985ad94b2617e65048b164c2aa416d20b4b066582fcc3c160b5b0f1d8f5eac9931dfd2fa487df4aca2371105898b63c16b616e305f9824ec91a15f49aba482c4c6ec633170b7e55d26aca23710b3a4cc95c3bf9474986088778414815b49868683672d6930801055490224ab1276490b4087a0411e20cf13ca453526105215fd2aa4cd98c3c9565498f7e831f46f7d79498bee8215410520a4b0f2582fcc1816179b0fad92122bc930a1105f0829029c9317f10bb25d926cc9215d727c459926b4920b2f29c08ef82b49352490fcb82f3c8e2172498b4a91e22a4930aa906199c12416aa1755056b8215412ea5d89047582fcc1416179b046d921266e220b12b824de42480c1504986198346c107617330b71831f43fd94f898f6f85afcf62217dd11c751e2610020aa90efe833642db20bcf059782da43c6a1f890bf25762616d6169b21008ef844b7d55898efe830cc3e2608930499834cc3e6e0d0f2e445462615760946b0c4c300417fa0da50f4285a1416f20d791b5d55a263d1a0a40b344c22ec3d7616c70ba394a22d5130b630f6252a261a8e0ac72944c59941229628986008244410220a40ae44c2aa42fba08550be98576c17b60bf3060582d2c133609fd0afe9422614fa1ebd05b45022615521dfd0619915843c7a0cbd0f5e93024861217130f898224c1a9e63092d889e022c613095520d850c261002420925049a82412aa0a552c849a42415027909ab2899742b2136c9106375a42610021dfd3d8895944ec121ff5040685bdc2cde1f232a885d826100225bf0b4082ddc6e22318f16c75a826b62276b0a504c5adc172e0b8f0fc791c42841308b70587834fc10fe4710a604c2cdc3c1e163f05df87ffc8e2178098efe830cced620c03050187c4c11260c93069987cdc196e0d0f0b87826bc167e0c7f05ff85ff416fe0a3d30d89fac411de62f10b4d87a6c1b360b9b05f987fcc14161e0b05a5824ac3e5608db06758f684162609130f118278c153e0d8506d29cdc494420c1f25b887ed43c8a17591c2c8776464c562f1a5d89c1c4fce20bf305b582d6c122609e3054f8369494420c1f39b8983c43d2a6e510b6f583c696e23da10ba587fcc18d617591c2c8ef34115216850b6f82e242d720c14a5b8c5d64d2e17371860082bec13f63ef70b9d87aec2d1a0b3b0f4385f1c2c5a1e8505a685ce4148169719de6832a42dbe0c890f1a918442cbd7e718b5482d2c1396086b04f58346c7b420b19053e827f42ba66471054f911c4190e1e870b9d87aec2bf609fb2f2889ccc13d1647184f19e1c288e30da537105e1c61a6a1e311dc78293410397071858987d6c18160bdb05e982e543d2a165f0b6f8322419926f510f94827ec3d764190a5d8c788c44a20b1306b385d9c3eb6173b055d8302c15f60bfb05ed9794417a60ca91de682e543d2a0c890f4f586c63e2241b184779fac63e461f9505898fb8c17a576b1b4489aac4f5620a3d05ef5eac6f6220a3d2a585aac6100272513b8891244f62256512c58952c4e9620a8132e85d2c6c12278b0aa58c7f5c3e7e1df712df5e2c6162270b0ac58c78dc181e1ebf12df5c2c610021dfd0619908c43c460b131da782d6c3eb60bf3060585a2c13d60d1b041d824ec2e1617330b71831f413fa318f2728994c43fea080d0ef6594c610020aa932e88e27c2d021e010b8087ea416ee17593f18c77f4779a0afb0b9d8359c44a21fb72c68877f4138a09b1049885b84103a3b170b02508c610021dfd06199ec44aca275d10bfa87fd4101a15d70b7b827dc471e55110bbe87c8c2cde6dd104f185b8c5b36091f0b9982fcc1b4a0c3b0b0d87fcc3f5a0b1b0bc882fb42fa2175913a8879c2dba3091319ad877b2eba365d13f889c742cba30801055483204152216911b8893c42e3a308010efe828cc4b7e16811b8882c4c5b1e0b5b0f3985b8c18fa318f05f982ddc12766f51372882bec13f6173b0f5d857ec1ace0b170be397944176670d12c68c59dc166a48d19fc7833cae1a30bfd045a96d44d2a217931cab858b2dea30b3b065d9dd462e760abb057d82fecbca23bccada8c3004dca20afb0b7d827ec2e7608bb0f5d857ec1ace1ea70be397944d2a2162d04ae82d347c396951860082ff43d1a168d052085e0c3ea6378eaf28ccbcc2d516e518bac8ef329ca30db50f69833caaca30c330bcd8216c17e60c0b05ad828ec5af572518554830cc1aaa0b55046a87b5c19ee0bcf0f6f8277c187e0bdf3648831bc3e227e9121c882c4c1226371104f185e6c2c3e0bf306d28772c2e560b6b2510908042dde0b9506a2879141aa20c38a1c8c236c141608eb210082e543d2a099f0f2f832241992) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb906c087f649eb14b8585898344ca70b0c33290c952142cc6420104718981c3cb575858efe8216418b254853f4282c4c1a2649858b3185b0c12b616050ff9830aafd0b08010efe82d6c3eb60bf30605877cc16960a2b0bf58e684521e16050ae187ee4daf228c0be42c283c3e5e1eff3842877743cfd54858efe8780cbcb2179b05899a21617e675b8a442cad6c1a257085844690214820a3be0a042c2ff43f321fa50ae882c44153a384d06bd82dec2ef6173b045d82aec167615fb06b38211c3df60bc70496828b4ad321fc3047a903e42f0579058554830ccc20a1e3d049e904142df96105afbc9e812820b1e9b210c8366abc0b1ff304ad8598a9c0b0bf33b02c20ec7f35560586658782c3c763f9abd02c30ccebf27805062c8dfec40260b4b066582fcc3c16089b0b4d878eca80b09bd0b9985dcc2df97805a33c9ffe2b00b1fa50bac85744153a384d0fb68895c16f57ff98554830cc1076173326fc985e413fa1e9b06cd82e6c3fe60a0b0f058326c11b60ceb04de8344c183238f2a6fccc81c7f3575f98554830cc16aa1755067b87f3c2c7e0ba905ef822348df209750bb5833ac3fe61e0b064d82e6c137a15fca37cc2ff43f321fa50ae882c44153a384d06bd82dec2ef6173b045d82aec167615fb042387bec178e36f30496828b411ea1fc31d06903e612c60a430f6257de6d4f246793bbc53de613da0accbbbcc20043be6179b3cbc935e43eb60c0b051585fac521e160521bcc5734139a1f2136bcc5b041b014d7985898344cb2f20c0b06ad8598af2f377190400565e63bfa0a2b0f7585faca8f15179841d985e615520c330b998a42c2ee608f3060c8fd941a256679bd3c919e617e64878bd3cc27f4a0f22d9ab53cc20043bfa17f50ffa82b3417d617eb0ff98302c12b61f5b260c551e63c0616c305619e4643e1a0accb43cc5b042b9948798f2d82d6c98315079861985dcc1ae60d131f7187f4adf7317d50f2a87ce415c957b98608879c2cf7332072ddc51ee613ba2b172ddcccc3c49a16bb9b4dc857ea9773539939dcca0ac145953b9845c8d28ac773169b22dc889cafb730b1f04d2877badb7309bd05f98226aeb731e5b0b31556e6182237d8b2dcc266c2bf945b985f9877cc5c1559b98f8e824b2d373173b0fc3526e6110e1e470afc87c92c3730bf30415506e617e6083b112d57ae610021dfd061991ae411b216af3c2c51ae63bfa0c33365c858141056162b05f98282c107617db280085ccad97308010554877f4186616c30be29b4e43c0a082b061582fcc3fe60b4b0be5824ac10360d1b041d87cac12b61733319c8f6843c6a1699064c879e43e427438b19cc2aa43d7a0819342c8598ada7308010554877f4186635db0f898224cd47246392d0c82da43d7a4a1905f9877cc1b0217d90b318256c3fe61ddb05e9518e63c6a1e79350c85f2ad4730801055487c84124264390b4c9286417e6081b068d9d0e617da0aad0696590e6a0c26a1904b55e0e61852554904fe5a0e610021dfd061982d6c2eb61f5b046d82fcc3fe60c0b0505877cc16960d1b0bcd8326c2db60a2b05ed8366c3c0a16051df082364d3b2500116cd5d7662ea21facaaecc2a7416220ca90bb89676694821efab4ecc30cc2c660b73047987dcc2e6a5ad90f7e57b663bfa1e030fdc94362edb308010554823c419e217c90b5b56b663bfa1e03040082aa43bfa15c30fdc9936415221691282453366115224ed0fa482902c9b30aa9286c826a494b21f2d0ef682ab4bfd150d9840082aa41b020b690fec85af49eb30b9305e95dd6610020aa90efe8236444e61e030f7e85e6c3f36085b052d87af417e61ff306058782c1056166b05b58572c3e96160b0b02825d416d2561106c08248416421e98af2cc20043bfa0b5b0fad82fcc1816179b05158780c11b21e04a52cc267413797259858387e1c19721ec4a12cc77f478127798ae2cc2fcc10756c598400877f4186608d905e782cbcf0b31e051303820aad0b31e050b22828ac1b0a0c0b05e287d6c1a255f998b3282c52df330bd904ea87d92ef33082b05b58796c16b61e0504ba82c4c148a1662b9ccc78d410295399860085aa4195208a9044485c242e9208c915c055666180216a906b385d9c11ce173b055d836ec15f60bfb04dd832a411521749046498a6413d1569984468dbcacd330d490b5885e62f5330a35055a832d4153e16df0f5c87f92c5330d09052050a662d520d7b0bbd85cec157615fb0f7d8dacc13d144998689827b4139958998ef88322411ca165eb84cc7cc416e1509985048254411ca0a190fd58302c3d954f1985f9877caee331661170755c6613160b5b05d89ec662bda0d12ad8cc20041a820838a58cc7d9411ca0cc1041c58c662d520ca9057d85bec2e7608bb0afd8301c13d21ed1068c5e4661002160506a0830129233080106c0828e4ffd161198f2a82f4c2cbe15db05ed82fcc18160b4b0fb58f6842baa0974ad0cc2d2cd4330bf3250cc576c17a572199a8a8ae6aa433176b0475908663fe60a0b04ad8236c9833166305895d0662fba23170be959066170a0d24a20cc77ac2d360acd0f56857f290330b2106c05c0662d920a40a80cc2e841481601984638a5cc2e517fe9933182002bfd36b490fcc8216418b20a590b2c85ed418ea1675377482c4c16b60bf305a5977a43e6e6600aef4c2004cbd20c81054082cdc80d165e9b4f4826dc179e0b2f10095a7a610027ee90b7b87b7c1a0208811a005fba690d2163f20345bba615520c330f11913a41ad20d550faa8235415ae1ed70fbb833dc179e1fcf0f6f8277c187e163f049f834fcc2520b8ea274c30cceed21f9704db82cbc2d5e201305a58332c17e61e0b05ad878ec5af577698400935a42bae16f70b5f87efc1a0208811a0082fcc2c360b5b25008244c2dc638baa6b4d95a4166e1f372034595a63bfa0c33243487c4c11260c93065b8343c2e1e09af059f831fc17fe0d4f1ed098c241696174b05f987fcc16b615db06358244c13c60a9f05d287c8c11de0d1122348e1642dba) (ReplayFast.packedGroup 6 0x4a54bf5ac5fc43fe20b92b75ac995c10014eb58ee283612ed6b17dd1b889e552cd6b08010614828a43c425854b55ac2c44956b3cbb05475cad62e3a0bb0a95ac24743df962b58b9187f5a856b67490bcd87e6c10b647d505f987fcc18160a4b0575877ac2d360c4b0fa5828ec2bfa6335040082aa4a66a1ea90f5e85fa457361fc90b4a82524140217210f8685b32a66b26e3055458cd615520c331d198b02aba6b0d1105c75b4d62e46162ea69ac5afc3cfe3be117b199d228a6b706106a75e4d62e9e0d1104475a4d62e46177ea49ad7924180171358bea858e42dc9613586148ae6c11320b68af1ac57443d896e358b528d32cbca976358fe9830a43fb61e0b06a55e8d68e920c00ad1ac7c742c9a1e2ca51ac30042d521e9106c88795c3eae0d570bd2858e42faa2f36aa1acf2ec1622096ea21ac30042d520bfd0606828342fae15f7045f82afc3cde162d043282a74524215c704e8892728fab179b042d82fcc1816169b0fa58e81aa7ab1dfd05a18c76a87ab6f25067f5f75610021dfd046c82b6412023558aaeac22242e1230aaa2eac775414a21644aceac200415521dfd0b4087a0411e20cf10f01820a457f6179aa76ac361c2c8e6418ab6ac2bec13f6173b0f5d82cec3d0e30b2a56ac35ec2ef6173b055d82cec1ace168730c45b356b1aa0b5b046d8c81c17e60a0b0f5e9ae52b1ab0c33068994a5411c61733041d828ec17e60c0b056d8576c10b62590abaac27f41a2617730b99828ec1816085b12685cd5610020c7d0b719412419e61ded0b298a95a9aab083d06275d55617e61deb224c595562ba217592aec5e5563bfa7a7905f982d6c2bb60d130fe98330ca5297e55856182732bcab227304fe999e4a0f221faab2ac2fcc1816099b1f655e9561866083b17298d5ea94ab163905725c95617e60b4b05b45895614ba088d0ffb5f1562d360d9b05f98282c107608db1fcd591561552081906d6826f2b0ab174106c05a1561552217316b95c1565c1650558ef98202c17e60c0b05ad91092df2b0c3313b9827f2ef2b0b5b046d8c81c17e60a0b0b5e9ae561b3626caa5cac2234b3717395840082aa47866699512f1820ec14761e3b05f98302c3c16098b04058332c4fa56995840082aa416b60cdb05f98782c3be60b4b11195ba5618166d24a74ac25845eb576958efe830cc16260d13294a8238c158617332e2c91062a52b1dfd06198780c6bb6179b0bb98c7ea992b0bfd0f888c83c15f616fb04fd85cec11761ebb06b387a9c3d0e17c70f2e87a142d0a162d0f218588c2f05671585fc9b0528e2b094d0b988df02b62b1fcf0517834bc3e5e4d151e718216c18166e150fa58804a9a2b1dfd061997e84402637fb0fa58332c18161e0b042d878ec63c56115bff483602822b7fa105895f856162642410fd65b85679c6179b05f985a6c4b7d66158b54824b4524215c705e387b442e760abb0afd85dec13d25c15845882dc2d82b1f2d041e87c8cf20a7c852b1282234fc4a7f6504fb828bccb49501585e18208c3e494015841a85c24adc95fe58bbe8b66c2dc61decbbf2c262c2d360b5b06d89ec643df95be5860085aa414660b3b0afd8781c162e0a4104f482ecc11920ab115dc55796186617330b31820ec17e61e5ab4f2c2c4c16b608db05f98282c11d62e07049a825d4964a15d5148555b96177a0d18b372c790c18a546e585fe973942e761f870ae387b14125a0a2d05218353474195ce585fe8209c1ace172d05b68e82c3c4e0b27045d836ec3b8e0a47051687b141a9a3f8cbfb2d3d94becb3daf10095bd963cfa09e8a7b2c30042d526c650b7887bc42be20b1124b287ca42df609fb045d87aec3d4e17c70af387974153a556585fe85f8c145a092d0fe18210c3d45496585fe85bd43dea08f50f2a82ca42df609fb045d87aec108e1ea7060b85f1c14ba1e5d06de8314c10861e4304b1824b43cda1ec4b632d2e9417e60b5b05898318cd74a17a13fd299692d0cb0af50afa97944d7721ec4b032c774414814065911897942ff4b0c0105fe87b642bb21fa50bac85744709a0ac51d9d82dead74b59452a4252e962f36083b2ad282abc1866175905889c2943ce61732bad2c58d412e955a5bf529e692cb4b0b1130d2516963eb63f9abcd2c30cc2e665b250689831f4d0724b24b0d2c2ff42fc64ea4bf52c2ff42fc617a12752c7e942eb215d1054e8e1341af60b7b0bbd85cec11760abb059d857ec108e1efb05e38279c6de60a2d0496823d43f8640f90f515a2962c9a48a58f8e828b2e14b0a330fd28e134b24a0d7b06b190492de4b0bfd051982e8c2f461fa304318340c7bb55b258efe8238c3c054b2585548236c474e0a0b04758366cc84a0974b692c2aa43ed60a9b04cd825d43dfa7925860c826f2b24b0a330fd28e134b00a0d7b06de904962e76287ebf12c33dc3f9e163f237c9486484015625b2a29cb14f28a5825058987774a4494a2586199f0942e65522585ef90892c44b5605100950896d10a7604be12c2aa418661f730bb9825d44f4e6425860c87bf2884b0a3b1fcd5e09611123a40ac12c200418020b5b0fad82fcc18161df30bcd828acf2f20bdf06bf878bc17ee1fa50bac85744ed8a61c50eec835041b021fc104109c7141482088906c685f04177617bb0b9d822ec2bf60b7b1e8b5c71616763e97065d58716180a1dfd0f0194e642f720a550baf5db1615f61efb0b9d82aec2bf6177b0f3885f447a2d72c5bca2877f4d98a0b13068992614a9096cc585ad87d6c17e60c0b0ef9828ac2fd61e050b029796410021dfd06a18570c3f7217b906dc836043fb216c114609f6e43c5e175f0bcf85d642ba20a550644832a415f616fb0b9d822ec1ace084730a2595162f4264453ca2c77743e7d59458efe820ac16b616050b618344ac28b08010efe82ff416b61f5b05f98302c3be60a2b0bf5878142c0a1dd90ae187ee41b021fd90b608a3042f3e0d7f0bea85e0c12c61ec4b222c20043bfa758525c282d6c2eb61f5b05f987fcc18161df30b6d828ac17b61e050b02952141386))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x789d0b6e97e74c0ba5e5105fd82aec2ece22510eee82dfac0bb1ddd05bf9fe76ab322250afced5a7413ba53992acc82bec13f6173b0f5d82cec3d0e0865060082aa43d0a16850eec85ae4c63a165f05ca82f4c2bb61ddb05f987fcc10d61f8b0bd587d9419ca09b505f4878243fca16411b9985b7aad3b15f52f28857ec17f63f970b9d82aec183e0c87065d85d9c3d0a16850eec98c742cbe09d505ca8936417a5789daff692874a63a15f52f28857ec17f63f970b9d82aec183e0c87065d85d9c3d0a16850eec98c742cbe09d5398ec2e5469b1531dbe8e8774ac63b0c01139a82ff2fa3b0aa90aed8776c17b617db05f987fcc18160a0b05a585bac13361f5b0ff5857f413fa0d13053e82da43d7a16bd057f9fbb4107a0865241693de416fd4a1d8bac9bfb43ba615db05ed85f6c17e60c0b050582d2c13361f5b0ff58f6842bfa09fd0f5e82bfc10ca449905bf828f490595fedb3f69bfb63ba64fed85ed8302c13362286b3f6c774c2bb61ddb05ed85f6c17e61ff306058282c169616eb04cd87d6c3fd63da10afe827f41a2615e90f5e85af415fe74ed377682dfc9ef27eed840082d043e196eed860085aa444a20a3d06b385d9c11ce173b055d836ec15f60bfb04dd9794413d208a90654835247c3974eda24c9d1b416fd64eda66c8300289db4e9504005e3b610aa536d23b65a3b62f6266b5395a5c3b62d36099b05f98302c3be60b4b0f259a1529edb0aa90b4c87c64f071676d9a8a820028edb0bd33a0c8576c17e60b4b053e8f682a6db0aa90f54826c4bcda0bdd22b6820ca9adb08010614857342e425128a2b6c20042bb60bdb0fed82fcc18161e0b0ef98266c1a967218af36c77f41866532d0f11951b42e261f130449832dc2e1e09af059f831fc17fe1fff05bf9a3d4b9120aff3a36c2a748d59546da436858bc9659446d855a87ad417c6161cb436c36f412b9486d8400877f418664b2d0fac8236419b20c5705db85f3c185e172f065787abcb35a092f0f5e85f7410aa15fd190385a6c13360d1305f98302c10760bdb22d6c5ccc12e61fd2acd6c2a748d5a174f0bca8301410560a2b05f98302c1076099b0fad8344c2fba6f94a356c300410ca171111288359c2ece08e70b9d82aec1b760d7b05fd826ec4d2654ad8bb888484b65944ad86bd8ca4c2e7608270b96522b618021fa50bb882dc415a27f2d869882902be5b0a9d05168571c178e173b055d857ec2ef63886ad96c5b4414816b2d844685bfa965b085530665ccb6aa9a16a8a996dff34112a5d2d0fee934b2ba5b0b7f0b17983329a5b08010efe85f74f05a712d046c833642d5e49f523165c4b63bfa0c33306687c4c11260cb70b8782ffcd1ea0c553ae685b7a8c5b08010efe823642db209010f8085d3c2caa1ecf0bf8857542eca17ab0ff982c2c2c961e9b3dfa5e0b62f9e0b3f30665a0b64b7e0d6ea416dd034111a0a9d134585b4452417fcd8efe830cce71a16952c668280c3e260893065b85c3c167e0bff05bf87f74eb9963cd860082ff464c6168536e6c24e43c722b34bae6c2004155217dd0be99a3d42bb61ddb05ed87f6c10ca171105f987fcc18161e0b0ef9824ac3e561f6b04cd8352c2bfa2b9b2e44820642fd20c19057f820a412ea5cf50424858d4183e0d8106c2835042c8958cdb866983343fba162eb866d4134ce9a60cd861985f749e9a169b3d868981a9e9b17dd3f86913d2ae9b16d1380c59d3610021dfd0fac8315c176e17cf061785cbc12021f010401858bc2e9e1711043294532aa9b15c705e385cec157615fb0bbd827a44d265c14a8a6da934d71a414dba0682a742b8e0bc70b9d82aec2bf6177b134985dc42da2268ab526c5a6c13360b9b05f98302c3c16168b04f58346c1076170b0f25833ac149a1ee1061985f741452498d0b995413610021dfd05fc92e3411b20cd93dc68266c18160a2b23c6c7c8c18097b8dab7a87c8c631d6b8d92df824ba971b17dd2a865ce36eb1a16dd042a87f7416fe162f2a869fc34e019758d8619914342c666e8ca2c6c30042d5216f10af898952931b0aa9061982fa412ea0b350fb9823cccac16e8d8400877f42fba08553f8687d6411b20cd9062b82edc185e0caf0f57824043e0215cf0b17962343e460c05283c828ac6cc609fcac46c5d3cb7ea17110afe950343d7a740d04975fc3615520c333d86827f42bfa795504798306468a97b0d861985a6c13360d9b05f98302c1416179b05ed8236c6e221fd304b98344aaa1b1f232d3a9b8d28a1b490d288685c4c3d5e6ef4a486c32bc3ffe6ef4a886c77f418666df505fc9c0343e260893065b85c3c135e0c7f05bf85b7c2e2217dd042a950342fa6740d05ed82bfc18161ebd32dc5d036153a3a6aaa06c571c3f8e173b06dd82cec1ace09873cba5c036186617dd042a93bd4100209010f8096fd45b360bf306858292cf7eb1ee115cd56fd62d36099b05f98302c1096170b0f25825243dc20c28b6fac20043bfa68f5042a85f74ddea08d9066c85d3c93eb1f230602820ac14560bf306058266cf4f16ef5861993bd689ea76f5930385a6aadeb08010efe913d411b20cd90ba785f7410aa1f233d3c986e418097cf58fd2973d6153a088d0ae8824b452423c0b0ae3513d6186608551c099dad2d1eb1dfd06198280c3e260893047785f7410aa17d30aed82f6c3fb60bf306058782c3be6099b06a58cc2c573553758b4d8366c17e60a0b04f58206c1a3608db375a8244c14c60d2cbcbac300417fa086519319c5d62d0a1f790bbc8daea82eb0ba504925f9d618661733041d828ec17e60c0b042d8f38cb28a35daad3accc2c3be6080b0b0582fcc18161e0b05ad828ec14b64c759e718fe6ae8eb0c01068285de413ca09890520561d617fa1e8304c185cdcb76950758b54857ec3c0e179904f457ed62d5215fb0563827a4196a1714b3dacd16cb4c21f910bd856ed6121e43d4b5dac321c150e173b045d8351c118e1e65389a576d6155215fd04fe820645b360bf304c5857b41b6159b5864382a1c2e7608bb06a38231c3cca) (ReplayFast.packedGroup 6 0x5963842a87f4ad2c70c3d26aa5258e73167954b8b1d84d415515163b3019f98c179e7c02bf31da40cd0065e830fca95e8aecc71ec905205598e18c616c4b331c22ec3e75466391d38e84c4f4d5a639ed782da2d4c72d0b06195298e111a61a4b931c300417fa0c0d05069fe8c2bdd5c63af28835643bf64c033151822ec12520cf9053d82e82d0c70c311a2d9cad2e0c723a7270289e9ac0c70ce30fc6877b2ff4743a3055f57e8e17fa0a3305d18218c54c557a38554889cc8f06658305b4896fcfcea167d0f7e82674bb4543a38fd282c44be595da38bbe88e9c97094da384718594c19e555a38efe82d6c3eb65e5905f98302c11c6093b0515833cc13861604bf51c22e42f815ea38b5498a8c13d21e8d0afd85cecdc8546a385fe828cc2f4608631ecd52a8e3cba0a5d043987ef2c5470c0115c085aa2f9470c0105fe85f8ca6460b5913499ccb42bf61dfb05fd85fec145a1e2d0b9d822ec15761ebb0b4687a342dce1f27065d8289c3d460a41044182f0c2e620b2d050e54c8eb2867523051682f1ce65a0abb0f6888b62ea470c010b5482ff42fc6168d0f469488c13d21ed10bb8835ec2ef6173b055d82cec104e172705e3829043c5a17310f5182f0c143a088305965488e180215fb05fd85cec15760d7b065d82dc42e620a40b211c5f742f2d4423860087b44106a60430f62879c43f0e0c47059885cec15760b3b0afd87eec76220a40b3e1c300417fa0b4d06a6829042f0608b90be0969043f76087b29cc82aec3d761e5505038311c1b4e0a173a615670e180216a905fe82eec15f608070fc38571c2d4e1de7040b94e6411ea1e553061858b4169a0d4d3a61827a417f60abb065d85d9c14821783056894ee2e9870bfd0f6885c2416520d1905ae85ef43cba0c530f2188adac18716a9051985f8c2d1a1e8d0ee692d0c13d21ed10b849ed0ee4b20d19053982d8a96870c0105fe877ec17f608bb055d829ec197617673aa1c29042f0608c9059885be4174159438b5485b9c13ce173b055d857ec2ef609e90f6885dc2dc870c010b54835ec2b8e1771051687b4415a20b4d15c05290e18020b7d059d831ec174e1e6705208232415ba0ba10b98835f2c8870c01059d82e9c148208c9066e5210e3c0a16050fec8b2f2c08716a906bd82dec2e7608bb0afd8211c5db209e8b3c1c5f74149d478386198d14c17e60b5b2ca28344c59825d82b1c1c2fcc1816083b22d25760e6bb61f73212c5360e1b1a17c0bac1c2674ce2a5b14b2c1c2d2c19960bf30f0582d6c3c760d132e8182c4ac3071fa53f415060e2fba0c8ebf41c7b4411895e83855487aa43f2a6082bb41c20ac14560bf3060585e6c10761f5b12f152a0e17fa0a3306b382c5c2f060b5305d95720e2d5215fb06a3827a4bca21e650ba4980643dc958838efe8598c3c062cd90f2d5420e111a65a4b041c89ccfa060c0b0405828ac10b61edb05ed878142c0a1dfd0f018270cb28a0bf305a5820ecbdb22a9ebe81c7d6c88495d038619820acb28a1e052c8187dcc2ee6775929c25640e2e660c32b481c20043bfa08d9066c8281414560c0b0fad9d80c1a254e038f54983f2ec071f950b719b162cc0708010efe9880c11b20cd905e782cbc8ffa0a04b101da00cb8067c038fca9c00ab8071f952afe5b00e17a24014a601c57ec17f6173b055d82bec197623330f945a00e77c21f9511395c00e3bfa420105b587dac11d60bf306058282c2f362132abfec5bec11761ea6a3fec20ac14560bf30605820ec13361f5b37ca8344a87fb0d133efec236c14160d9b158b537f6136675fd86d9961d2abfb0c331139857f413fa51793f3a927f617e617731e48547f63bfa0c3306018280c2e261f1304498324c12660d33065b8343c2e1e09af059f831fc17fe1fff0bfe858cc84ba0bf92bde963f42dba1f9505e993fb4ffb958fdbe3e99df4112a0bd32a6e9ff72c1fb09b12f36503f61316089b05ad95c642f620b13322a87bf2cefb16a90fca82f4c2bb60bdb0bed9ff7417e60c0b050585f743bba0b4b04358266c3eb6162b06a782dfc7b420d130b02857a43ec609e30b5c82a7c174a1759058894e6415f61efb0b9d82aec2bf61e070bbd827a4acba3c873d4c93b52f8fb733d312e87e5417a61ddd04ee953743bb60bdb05bf87fcc18160c9b04cd87d6c2eb20b1129cc82bec2e7615fb305e55ef62f424b3d0b6e82aa42d5217dd0fca82f4c3bba09dd06a7953742bb61ddb05ed82dfc17e61ff3060582d2c10d617ab064d8266c3eb60d130bac94e6415f616fb04fd85cec11761ebb0afd87a9c2f8e15e7305e8f6842bd209e93d4c85d24d17a1efd065e830643d7a5899057f82a74111a683cb45ec21f4a0ea09e30f9882a7ac17b0aa90b5482c643d5209e90b8499cf414fa1efcb39ec32f4137a2cc1060f820d4c6314b3da99e9ccf63f2a61dca99ec2aa43f2a793d06a78cc2c3ec20ce104058302c3e965e6d05b45e4f6a7ba47dd055482f4c2bb61ddb05ed82fcc3fe60c0b0ef982d2c2f56099b3cbc82da42bfa0b7f065e830643d7a1759057f96264111a0a9d065485bec13f608bb0f5d87a9c2f8e15e7341ed559412b9483d851585faca07b1e050b02900f686f20800bfeec2aa42bb60bdb05f98302c16964add05b451f7617a615db05f9877ccf2f20a3d05bf54f7610021e55052a9846417a6165f0b6f826d42bb634d905f985fe41a821df304358360418420c14b0eed3fb417a541dd98158ef32fdbb08010f25828ac14520c290f028581419824818bd6ec2aa41496169b165952b7615521f6b04cd87d6c2bfa0d13058983064bd720974ba6ec26c4a65954dd855485f743bba7eb104ee82f4c1a9e15db0eed82f6c3caa0a5505f987fcc1816165f0b6f82d2c10d609eb068d85eac2dd61e1b04ad8266c3eb66f9906898598c92ba73992850822642e320a4d0f7e82ab417d9495d855482da43d7a15d5284c87bf411ca170d0b76877a42f59565d8b54857a43d7a09e90f7e85d24156a1f31043e85e62c4bb17dd06a75097611de78ed06a7825548a6a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16850f4285de43ef264d305205672e3f1617ab12b15272e2e461f3eb8e5c5d3c2e226d34b0e5c2dfc2e2208eebf65c30042d520a330bf182df448ae69e3124f89a4c190e0a870b4385cec11760abb059d8351c158e4a8904238271c3d2e16650f0a92c4c3ce20ca10f988290413d21e39041a87b143bea0af30fd9857caee974b19040055d2e15521ebd1aed859f416d15b4b8554830cc1ad20b550baa87d5411aa0ad70f6b87ddc179e1edf049f82ea410d2099f05ca9f22cbc9617230f9182f7c18de17113b695792ecd167e8b05fc9182c171e091d377985d64e4960bdf05889ee2ae4971dfd0eee9fe2cf2f2483d060587d6c1a26604b05f985e6c3c060cc3056187f4c139a17db050587faac097082b0ef5940f2ff171dfd0ef98582c17e61e0b05ad8576c14b636d4bdc5c2334cb16758b0b6e8918c19923bcd0fa982bec2e760d47056397e62eb17458b24c58587acb1716b91fb65162e3bfa2a030f018ca442f35498b845a877f4f1e6173b2dd992a22fd170c6f3b6995a2c163a171105ef55a2ef9a65d34b345c32942d4a161f0637822d412f276d30bd0974d42fba4732be45c2ff43c46091d3e0585ae41046488b065285a942c3e097906375222e81e67cd305c79ac2c18de09790b0f99c2c44a20d673ba885d9ace170bdf0eee94b8c3f3267f2b585c30042d520bfd0bf182fe4741a0a43062185d647eda09a30b7387b9c13ce173b045d82aec167615fb0f8385eec2ef6266d0520827e44faa57b90f98897842f81460b852c85f7484020b6b0fb582fcc18161df32105ccc2cfdb97c0b8efe975cc3eea08b5065a8587c194a40f33e6982e3c9be60bdf0eee99fcc54061e0313bc8296c13721e0b1a288582cf2f167f386378fa54cc661659210094b8c16d61f6b05f98302c3be617eb25b1900f29be708cd3f79831bc44a20d670bb38239c2e760abb06dd82bec17f609bb2b195fbcedde615c933795bbce2cb2420128b1916e416d566f3b7a89e3cc2e76097b0afd8351c158e16652a7982c543e9258f30bbd82aec3df65632aa79c2ff42f860c3d12315e3ce15f63bccac79c3004148227d50f3885dc4193a1eb0a079c5e84cee6753306379458c14b20b1105c759dcef9a60b8f2e9a82ff42fc67a35059d85cec2dce437384d18240c1b455d7385fe85f8cd1660c6f0b529b9cc2f425163052c82e3c16227a353e5982cec1206173b0b738268adce70bfd29d982334d8e6420128b182dac17e61df3198582e3c2eb24873061e85f0c568632a2b639c2ff43f320a590b2c82e3c90e617c33dd985b7448c54873a54485cec15f667b32b19877ec17f608bb055d85b1c168e5288b3d9c7ceccd1216babdd9c77f4b7670a530fe98576c789a0bdaa9d9c30042d520bfd0bf182f7cf9a60b8f325987e64f966090305218310c134616e70f738579c2e7608bb0f5d82cec2bf60d47056385eec13f6166512868785416921f490f14827a414820cd10be05f2ce17fa17e306d18e8342dce17c33414592ce8402516305b593c64f2f168b385fc9bcccbfa65dd3329987e64bca26c1305c75bcce2f42753305ef87774ba6a4733852c924d43e7616bb045d87aec2d8e17470b32824543c2a0a5305c49d8d2ea672251165c98a22ca675fd32ee9960cc110a1dd93319889441ace08e70b9d836ec15f609bb2b199904c171d5633851e993b2cc670bdf1f4a877742cb22335210082dac2ed61f6b04759f0ce17e61ff306058282c2f3616db05ed910ce11b625910689560ce190e173b06a382b1c2cca1e1515ea83324171d5fd3865282a943d4a161f0b77822d412f25dd313498fa5497a70aa311288328c1ace43d39d8285cec4ca15dd385fe85f8c2bf61dfb05fd85cec11760abb064385b9c2d8e0b470bb3822142cca22510521824542f8616a2bb69da78cdf260bdf058e99d4c2d72177904bc8587c194a5cd32169c2e3cf9a70a5936095734ebca23e950b2c9c34ca5c6099eb269c300417fa173906e085e0c4f620d28b869c3004adaa5763064385cec16760a41360982e3c3e126552b3a9c5a14190e1e870b9d87aec167609fb13498fa542cb21ea522a99b04c171e0cc90644834a2caa70cc906945154e133e545305c7993b42dba0b950b919080416d6176b0fb5823ac19d60bf30ff98302c14161e0b0ef98326c17b60d8b046d82e6c89da08330589857f42f620d93322a5514e17ba08e106ca9080416d61f6b047582fcc18160a0b0ef98792c1b1668ecb7c9dbf8c171e0a5913498247488260c87054385a1c2e7608bb055d82cec3c0e164706a382b1c1ace0b170bdd8211c118e0ae705f385dec138e6c13065282a9414ea161f0b77822d412f220d70bee9744c2faa16390efa9624c95270bfd051985f8c2f065b13060082ff415a21ed1258982904bf6a0b3106118db62b1270c010b54828cc2d1a085304a1827943f6609890f4482ecc148209e90b7982cc415921798ad89c7b143f660b62a589c30042d520ad10f6882904159209e8ae89c20041802166525448785414a60b893f0987f4c2bb61fdb05f98782c3be60d4b2d095f84e10020c011b8885e6c14b60bf30f058292c2c165a138614820a43be2094106c087f0414827c138f1c82b4462c56c13b209821546e222ee321005904e10aa2bd4a209c927c2d0a57630b0f85ae4133e0ca506ca9080416d65fe385f99738adfc75e51048e92f8c194a0aa50b0f85bbc493e6be3861e8a44297c74de3059d85cec190e16852bb18267cb3c656e2a6f1d578c83ba1e86aaf1c5a146166099f3a719678e2cb276e2b4f1c300417fa15fb05fd85cec15760c87065d85d9ce2ea1e84bb71c5ae467f556e3ba7182cec2e760c87124f85a142c3e16b92971d738c17e60b6b05ca90802b9c71dfd0bcd8d654556174e38efe82e5484020b6b047582fcc1416179b046d8dc441a260c3d3276827ec3d761e87124f9e58aaec70bfd0f4285a1461660b390fbc8f2e296c7676d227695984171d63638600858e4110a1779052087c24df72161506945958e3bfa0da53cb1cb4542c3d) (ReplayFast.packedGroup 6 0x177d33c185d64a7325fcb39b887d7c2e3e16350f4a8278c964a0d12a0fdc2dac11d60bf3050585e6c107608db1d6359bee87fa46fb9b888248c8faa6afb863e8d76a95f70c010b5482ff4153a414d3a06828343c1a15c705e385cec157615fb05d385dec4d260b71221a83664133208dca07dc2ff41b061f0f20a685bfa9ef73ce32abd5ddeee482740cabbdc5f746e22092304fe8216c6bb60c0b0fa5999eaa6f71dfd0b4d82fcc2f367a5504618780a9af70bdd2b3d5d5ee9bfa0a32aabdccc2ca2c5657ba4bd826f413fa0c9b34bdc7fcc3d35497bb6dc8a42ae2f775fd0519545ee14fa1e98b0bdc21542fa5417b85f98fde2fcf70c01059d831eca0314e7b854b859cc1765567bbd3d90ad2ccf70aa90b3e95d6af4f76749145e99db2d4f7080104c08315c3d5e09010f80912ecb0f65fbab63dc225418aa16550ae787b3ce49215d52724561ee18661733042a826c42e461ee10b7195c6aff770b35041257eee186668bb0b99976ec977643bb046782a9459824f3b2cb152eee112a0c550fe98794c2b9d43bbb95d821549b755dbb865287b8c1a254dbb861982b3c3fa61e530529825cc2b9e775b0f09822d412f217a106319fb2c7f2e4fa10bea858e4190e1ec50b9d87b4416764b132fda52aeebc6a72bb8fc38211c2e7608bb059d8359c150e493531e65d2eeeeb60d130f5287b8289771e23345d87a74817568bb8619822941b4a0d13168582b3a81777b3b042a87f4cb2064f3b8619825cc1a261e1305528598af6770c330f969c4ec10aa1fd33e9d85e8462e6675abe9dc30ccc276173304b99dd6c1a261ee1065282a94119a0acf31ed8233ae2770c330f528be6ac2770c3304d89b8ec10aa45acb71dc30cceeb60d130f7083294154a0bb5053a85ccc119a0acf0467833cc14a608330f299e0ec2b9e0c55045a825e411da703abc1dc2aa43d5209493f5a93522e0770aa905b482c64f7b6096505c983434fe365b49056682bb43b921e98bdedc5aa495125dd30b9d89a4cb1b609e8b1edc2aa42d520c33346d827f42d361e9b04cd8366c17e61ff306058282c1696083b04ad85b6c17b608db0fe9820cc3c260a530b998598c3ca61f2d0f5e82af42b9e0b6905c983154116a0979058c8259495125dd304f4823b42e7626932c6dc7b44412d68dba0f588e3cc1b650db85f98d15ac1b71e5b05ad8d09afeb708010efe85fd43fea0accbbadc2154ceb5575bba6e82da2ceb7080125159adaca3d67beb3d2d87cfc2c5e621b0b4d8266c17e60c0b04f58206c1a36093b0f25830a4c2b643eb0b9087884f5d6081cb0adc2aa49eda08990bc49e86c2e320a4d0ff68c01c99d60d2cbd2dd096c3eb20a2f310d85a6c17e6179b250d5096e10021dfd394d8788c1a260ca50b5287a94176a4d9b04c08315c176e17cf061785cbc195e1eaf048087c0410066feb3a36824bc3fa6621b267585a6c83d61e5305f99e0e4b7ea09eb068d82934f4354d9bb10d820043bfa169b04cd82fcc1816168b040d8346c2f36093b0f25830a48836569b0ffa820342fd9569b84009d06c1a5a17ed0ff685c8414fa43eab94dc20043bfa09b13b8d82fd43fea080d05eb827dc2bbe1ebf304d859bc10ca1711280d88e3c90560cbeb04dc5a943e460d12bf8dc2af42f5a0bad053185d42ee37621b2b8dc20043bfa169b04cd82fcc1816168b05a5821ac13d6081b068d85e6c3c960c29250d833642db209010f808200cdfd60bf9055482934f4365bf505b494cb4194a0bb51d6b87f941a5a1e5326755e86e155208990b8c8207294371dfd27b58fe3cd9d5621b84fe831f45b365c1b85f98292cced67162ba0dc77f499d630070f015106e10021e2127d55606e18021e2d049682d34ad11501b8b4d82fcc1a36083b3788877b2dfd708010efe8236419b2174f0b5282012f7d7082b0515858ac17e60c0b050582d2c895543eb840082aa42d36099b05f98302c3be60b4b0f258c64c1b0159eb8f018594c2e6549ebbbb5993ac8fa951eb8aed981a4b15541eb861985a6c13360bf30605820ec17b666eb8b99835cc3fa57aeb863e953ac99d66ceb0afe8b66c17e60a4b044d8ae6c13796cebbb7a830ca99d70c333b7a88e3aa9d770ed17e5593ae2d4a776b113985e6c10b60bf306058292c3e967162a075c2cec2ef60a41066885dc29ed737110fe95ddae2d4a3ce328b159dae18660ccb0f05878ec6cb56b6bb2b582d2c19960bf30f0585a6c3c765d6bb788827f2dad715cd04e682b042e420d80b2b5c2004186658ab26559aeacaf5609010f80931aca66a17230fe9857341ae67a6b3b7a9c58accd75c590b4d519ae2d4a6a2abd35c292c2c961e4b05f987fcc181616eb04cd857f47d961ebd0f86531ae13fa78390b4d82fcc2d16081b068d85c8c2b9a0d130f09832943d4a4fab0ff6822b41a594fab855485c64126157abb1d590ad413fa15cd2cd582732d75708010efe85fd43fea16ccb1d5d0ad42b9a09cd06898784c154a59ab0afe9c58c3d5a5e050b25566ae1002169b0f4d8266ce1da0bf30ff98302c3be616eb0f25828a49ada66ab856087c328d5709cd04f6827f48372169aa555c7cc4577172ab8efe90ad4139a0ac304f6877f48faa1e02a655c5fac3fd60c0b0505912ae1336094b3a15562ae17b61fdb06058782c13360d4b3a15502ae18020c9d1826998548e2a0d7b0f468852ace570c01256a8fe5c9f420c87054385a1c2e7608bb055d82cec2f760c0705539c4ac14820b3106bc879c45a6e24b90ba28b3c2e2571e392adc544ae15521ebd0ef4821b2fc570bfb1fcb82aec2ece2250bb15de5e4b455562b8643832ec2ece225130c4568ae163a6a2b84519458a94570b5b0fad8236c17e60c0b050582d2c3c960d9b3a15dc58c13f9542bb3b69c58ac85708a33cbc920f2f05717590f2a90a6416e1482b8fee90532e0570bc725208ba42c0570801041c96c64d0f15fcb86009bd44fb963bccbbe5c790411a157cb8efe85afc77c22f630f0156f2e3bfa0c330f018216c18160a3b3f8685ccafb970cc904fd87aec3d0e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16a906bd85dec2e760abb0afd87bec49d56bd7844a825543caa0a5504b785e7c2ebe7c272f4b9b054dc4d75d78efe96e5cbf4273c72f2b82a74feae4a673a6b9359c50e66ed719478cc3c3c056ed7860085aa417fa5057045482bec2e760b3b063d857ec148209e905a6834c4145a0ba106218208c741974d785fe828cc2d261e9305818320c19de5a5704aa82194169a5b6719e05fd5e18020bfd05c085b44151a735705818320c19de5657043282224abb1735785fe9359c50e66557282b828b41a9a3a0d05219e094a7316557844a85bd43caa0a550bb89c09c3f5e086f225691ee418c669e4af2bc5bfc9ace0d6ea72bc5b44895a1770ab2bc5bd48f2e177125208279ab4af0c012533829041676173b057d85b9c8f2e08a8ae2bc9a2c51556c578ae382f1c2e760abb059d857ec2ef641a6ac2bc2a74151a16d1382bd609c2ee150578b548571c2f8e173b2fcbc7aec2bf609fb12755de5e10020d811eac85b828f2f17e33db35ee5ed72e5b97afd09d5ead72f7d970bbf97e842dfe414d32139d032fb2f6a97044a85bd412aa1e55052a9e65cbf424026bccbc25bc2f3e175f3e1396a5c3e5a48272f4b958943bdd5e978efe9719c2f7235db0f019c39c126a6e95042d56a5ebf42167eb54bd5664e42e5fa1060082aa42d52167f29cc82bec2df609fb0b9d822ec3d760b3b0afd8781c1b0e16470bdd87a1c13d20b190ba49445c3f0a37e33b418b4ac170a0b690eea9585c12de1f953f0b829043f820d31333385ae4fcf641fb04ba828d482ea1799058f85d742c6a5fb50baf5445e3bde1fa50ae89db12fc2f08010b20822242da20d8d33f35585ef2ea61890baf82c7c3d2a1635250bd07ec12e9721785fe97e84c3ce5be706a685e0cf8aa080104ce94e64884e4ac70b4685becd05a402704969b39c11761f953b418b4ac2ce21641044485eeccfcf0d810be087764ffd15be7860082674a7324427256382bec3c5a162d3e2a9a0b4804e173b063887a343f2a0b3b253382904fcf61fc10b5c9999ac3cf0bfd054e93b9cbdcf24c11cab878b29dcf16a90ae382f1c2f8e30ab0b9d82aec3d763c2b0afd85dec13f609711d59827a2b9cf09dd39135b39e18020afb04fd85cec3d760b3b0be38f15ab1cf5a672d135a39e2fc67267068c5c39e3bfa0c330f018d76c93fa179aafb3c200416b61f5b05f98302c3be60a2b308a5ed9e12aa1ea2adb3c5cecc8856b67bab382ff296cf0c0105fe89704148208c90b988960c10462382a6b3c2554ff39756785218310c2f816567860085aa42fc60b3b0afd8781c104e17270bf38290413d20b2d0fa685cc43cfa446d334c5999e1002768316958feb2b4cf17a128b1950d294cf08c92f635c99e2f7a6a88a933c2b44fd456267851985f8c3da27b42ae33dda0c17b20c04a633c3004193a6ec6aa33cc98c190e16870f4385cec15761ebb0afd85dec13f636c0a033d8e9cbca2559929cc82bec2df609fb0b9d822ec3d760b3b0b8387a1c2f8e6ea73cd358e9e2bf60bfb1fcb85cec15760b0706438571c197617673cd3c7a142d0a162d318e85a343d1a0ab8b0d3c5f7487f541a78b5485dc4915a22fab753c300417fa168536e687a12cd4f0aa934319c95481f95aa785b5881cc11d54aa7b3b682732e54f0c01059d8591c14820d790f925729e147a177eb653c2ff42faa1639064492aec3d8a1f8704238311c2e7608bb055d82cec2df60a87066382214c6c60823158055c9e1a221e56b393c32a4affa0a5cbd93c29042f0a1dd1046252c9e18667c553efe95d52c64f0c010b54832a415f616fb0f7d85cec11760abb059d857ec2f760c070bbd9b00c3ce209e90698829043c724d82b713c77bcd84e0beebb13c225492c5562785ad8236c17e60a0b35ca5689e2f425163255a5289e2ee60d12b913c2af450e615fcb113c77f463c60c32be13c2774904d5c278ba49810ad84f08cd3a135309ed4c60d12ba13dcf1ca1060baeb213c5bd4884f17c718159809ab04f177b15e0828b2904f1f9524b15c09e2c9a702b05165809eabaa0ca8a013d0534186e0aff065f824bc1ade1fdf0bfb87dfc2d4a091d1ae387c8ce78f516336e382fcc16b6609b0b719c21adb8f0801061985a2c13d6081b068d820ec12760d2d3ec385ccca0921735059a8208412615ec78ba498a8add8f4847238a8571c178e732d0b9d82aec81d55ac784058216c9ef54ac785fc82194a98e50c7060082ff43db209d906979ddec190954c7860085aa43d220991051b82a74e81a3bc106b85431e180216a9207d9b11c3ee216f10af88265c176e0cf704fb8283c2e1e1ff704469d0343b8e0bc70be387f1c11760abb0f5d836ec3d4e0c170bbd827ec130e458d0f2e832f41b7a091d3d2387bd412aa384d0f5b829dc14b217dd055294c1af48f0bfd0f428c83c3c860a590bee8314ca60e16390552829dad88f4afb061b82bfc197e092f055f87f7c2fee1f7f27c35211e18020bfd0496878b43d1a168d0f268253445714f87861982474ae0e0ca50552879d4176a0a750b8f82fbc9b0e5d872d43857f2fb0f5c8706195761ecf06095525105361ebd0e371104918304c3f36085b0ff98302c2bd60b1b060d91bec1a5a177d375a57a1e18666c873f1593e844d26291133c19121cb50f169b05f9827ac10360d1b041d824ec1a5a5c87b9aa85ccad90f0955062a99e0c3ebe50872243c27f418fa345705f99836ce10f0ce31aed5421e3bfa169b04cd82fcc1816179b05ed8d6e49ed5570792e38804c83f66307044a82554cf0646fb24b154c1e5b7667b8b183d701c940e55070afe8c81c2d362cd912685541ecf06175929cc97f2cab323859057d9cdc43ebe1e850b4285cec2e3e1e95059d8278c2c6a631d0689825d43f3e15d52a305281e6e2209230bcd82fcc2d366afb0f7e5701eeff63711049191bec3f36085b0bbe99e0c3fe60c0b0bac857ac16360c1b29cc834b4e6e26eb504f185c7aeff74dfb337d8278c2e3e7dfb064385cec2bf626931c2c8293c87f7085524b15f7ee493e1f5f0f4a9258a9bf7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3904ba832fc111a6a1f06af9647c13de4eb522ea5647e17fa17a50bea858e4aec60c8705438261c2e7608bb06dd8359c118e1fc704f2858b4b43f08531cab5a87e2bca1635048f836141b4a45d504f785f54b36a4fa0a60fc30cc1292501f0b9982e4c3ca617d2ac0fc595418aa0b9f06af9407e2baa0975049a9640affdf0aa90f549dfbce3de2286bbf7c2294154a16a50f528284c1826166f3bad87b841a160b0b0b8582fcc3fe60c0b05458786c133617511f6587eb4a18d59ef85f98342c3dc27adcb8f7c5a6c17e60d1b041d913bafddf1f8f2ad095bbc3e4608650b3755bbe3e46166f0bac9ebbe187a5aefafe59019ca7320b4d06a682bec13f673710b9d87aec3e0e1e870efc85a12c9df16bd1485513be18667b110b9987f8c18fa1decb877c59645a0d50efadb782aa2c1df0a9d1c39503be15520c333bca8344c7b5e16e30b99820ec17e6169b2db7c57f413fa16bd13715cdbe17b21764a9b7c2674bf9e43af062c831d482de16d7047b85f3c2bbe20130fa58df8c18161e23042d9d4bcce9217dea0b7c2004a7320afb0f7d85cec15760b3b0afd85dece95e0a9d313783204150262b52d17589be100277af0b4087a043c021df70b9196ee416b6175b0fad82fcc3fe60c0b0bcd85bac2fd61dfd0eee87c34159a1f8d0f015debe40260b4b0fa582fcc18160c8b0b958216cfbaa3daf24e58dc42875f76af0aef94e6415f61efb0b9d82aec167615fb0bbd9d2bc153a1f3f06199272c3bba7dfd3fad8344c3bd616e313035dabe10026f2f0be782404a7320afb0f7d85cec15760b3b0afd85dece95e0a9d0b1785c8ca95d74afaa5683002a95f0c330eee9f7f41a2616e30b99820ec17e60aeb0ef585a6c3e1a4f7904fe5bcbe17fa0a33219782e8c2f461fa30431836cc166e1e0f06819d5ec67b66360a197d98bc3c46452f3a9785c8c2fbd752f86009d034153a55f6a297ce164a732414d057d85cec167669350f9185c8c12de1e850b429585cc63a09d50bcf598be6fc65aa73117968be10020aa9054885a44a45f72c92ddc588be1552642f3e17c26a4b7720b5b05f9820ecde2223a6b217d4f3cc6c20aa93b4792d3c6d25482fa82a9d8aae05f0c01375387a1c3d7609fb3de757f3e18020d67047385cec1b760afb04dd9ef3e195208a9044495b22979f0c330b9a85ccaa79f16a904669373ccb9e0ce93b478793a9b9f16a904749da3c2f1d65cfa86782d3c129e5fa128e785a3c3f4a44cea8e7ca1ccb54e0a4f054e91ee4c99e0a8f0fca9133c174a1e8f1b0982d6c17e6674f0eea825d4166a2d9aa167c30042d5217690458879f4a0ea574d04b85933e8d5a4ac6a267d7e84149e0a9d20a691ab4e78e0a8ea867d3c3cc19f15e93fa75033e3f4a41a6bfa7c2aa46fc60b6904ce95d3aee9f09d1144355d3ebf426b4eb3a7cd84c16b60bf3148588e9ad69f0a7d383152d3e2e120ca90b7d822ec180e5fa10b3f9153c13a20bbd1db182e542f3d454f8554859fc13a20bbd068c87b5412ea0c993fc796ee2fc9f09dd24b15793e18020bfd3b4787b6413b20a570bdb820bc115e1f030b41878bc2eb27c4f2fd0834baf89f1f2d054e9013ca89e7cf506675513e889e50573a065113e112a09550f2a829543e9e09cf0ee79f09cbd2d404f84ce9de3aff1f0b5b05f98206c1a5a5048bbc7c2234fb1e089504aa8795414aa56570fa78273c3b9e15d12f4b8333afb1f16a9282b93f5cc31e086505b8822142fa20c87144d85cec13c615fb168885b3ac31f16a90bf18a46c3d46173b2fcb8579aed1f0c010b5482ff49e1e1f810f488264417221737055b820dc2eb26f0f054e825c41af60b7b0bbd85cec11760abb06b38789c178e5f0f0446828b416da0d4d1cbc57c3ebdce0bfcb787d7e84146d4f0f860085aa4fc1e08410b7887bc42be2090f0f8782fdc2eb20b29057d85bec13f6173b045d87aec1ace1ea70be38579c921e5fa10ffb5243e153a088d3a068797444a25564bf07c5aa4146671f7059e85cf43e7a08bd06df827fc1966097f0bac97e8411fe0a9d23fb82ff42fc6088d339382224dfee600f0b9d8571c2c4e1de70496825b43f061762b007c300416760ba712b982902dfef1fa51c268574416f6225706b651fde112a09550f2a82954ec4e176f062f8337c13ba69e5063197a5c111a58050ff7557de41423a2118a5517deb9ce6cd4bcfbc2fcc125559f78b68822244c8149f7afd085bfae3ef16a9051997adc19aa0ad50b6a8777c3c7e173f0b7482acc2d6617df0bac92edcc5ee0a9d2fd0820fac5ef080106009e5dc11520afb0b7d827ec2e7608bb0f5d82cec1ace08c70be398ddc17021641393b821943f4a0a6f0f779458ced067797051087e54b8ce0c0504448367c3bb20ae4b1bbc300417fa0a4105a6828b43c5a0c430bc18208c2f864a42bcbbc23241992095f393b821943f4a0ba5053787bbc3c3e0a953b4187ae42c6a2f151b098301412ea0b5b042297f8ae4ef0c010bf182df4c0ee0d4d0b2697e84107e7877052082cec2e767bb6bc3bc2ff441424e570b6887e0c64721770b03bc3004cf6e173b059d8290411121e8d39dc832a2cf6f17e305be9eede3d8e16970af9877d2976f08950b7a825543caa0a5505378367c12be7c272fd0916daab6f0ad10f469c15a8b6f083f34f282a74111a0c632f4b87bbc2ba270570b2691b92bd6f0c010b5482ff42eb248b70606828343c1a08bf2c5b828b42b8e0bc7282b85cec157616f50afd82e9c2ef60b7104f483664f16f1749046e562de153a68b7afd082afa916f7b973aeb85dfc1afe5fa10b3f9af5cab324fd73e9b94e6415f6173b0b54857ec13d217490454827ec3d7615e72feb5f4de155216a905fe8219470b241fb12e394e6415f616fb288b85cec11760b3b0afd82e9c2f7609e9058c85d2416d21dd53e1b85b44af72088906c6836642f8264d30fe185f0c15b97c37860082ff414820d312c1b8290c1a0a17830fe19f9eab06f088514a0835e42ebe0b1f0f4a9d692806f0d0b31c185c2abfaf0bfd0bf190dca9faf) (ReplayFast.packedGroup 6 0x1639044272d0614661717273d7cd069ace22511b629794326832251124f78d061866173306b985dcc1a260a750fe9907ac2bb615fd05f9993bb1a83083b0f1d82fcc3c16169b0665943bb4a830c0105fe82fd4181a0a0d0b068783417061dd70f7b830bc2f7e0a7f0b8182a0c123ac981045283294154a16a50f3a82ed414ea0d1f0af7879bc12aa1759041eb99032c831ebd050c79907a4821e2304918dc442e46380f0bcd8216c117e0bf306059c98c2d361f4b245f7490727020abf0476bee043bba380f045fb6104106a1ed10b84832a4ce4e16fb0bde822ec180e08470f5382f9c182e1e5d3473858e418a5d841851982df49faefc817fc085cec15f60a675a80822a4779a1fbd0efd85d254e01ff818b5485f8c2bf6164705d385f9c2c2e9d0104f485d241b32097d066e8778c11a609791b6c7ee063bfa0c3311c785a6c17e6179b041d824ec2e6641eb26d18780b270316a921d185744117e1ddd758093f5c3ce21f3104f4857ec2e760afb0b1385a9c102e08a906548332419120b5f2843857f4197a0c5d0bb68358c18a5c981841e8d71d1d021e230f9185c8c3cde08bf04aa858b42b8e17c70b9d87aec2bf609fb2f28ad4031d0368b70f96b1a042eb29a80cb40c237419ba1ef306be71a06112a09553b139f93c3bba74fecd40d2c9c13ba1ddd3a7f822fd96027c5575809415c2c5afc81065eb68043df9fc818b54828ccce4e0c895f8085cec2bf60d47056382e9c2c2e0b174e80ad40413d216650b7d87bec1732174904be822ec15760cdd05d987a9c138e08d3062e878542f660c730582877d37e030a3305be82bec2d4e08175a80822a4779a0c5d0efd85d2418a6a701845d87ccc2f4e09670f0b8234c1afa1f5cf580c5c24177a6726e580c5aa4914a1f1d0ee385f1ca0ae08bb0f5d8789c13f60ca91bcd824641ad99d018b54857ec174e78b704f46340619c61f8d0bf66d4067bc216a8ea80c300417fa0a410fa685cc411927e7b169b8208ccacd9901c88085724bf42c901840082aa42e021fa9267fa8403220373ff042aa680342031dfd19879ad2449a20b5b0f01b68045b1e0bf3067187bf42d16092b06558346c155a09850ef687fb42b867fbb04987680618fa2d8ecd00d739c92c616dd0bee87774e7fee4016a00950d4bf421f7106db823dc3dee0c0f0f0782c3c3f6e1df76600c2555180308650bac9359cb5ddd401a6ffbe0043df9e4018b548365c3ed258e72f277e00610021dfd2fd0878042e0240891987900dc769e0aad126885b843c060b5b0b0282fcc2b864bdeafffc5aa42c9a0c9d26339f28cab6e17690ba4822c496ce0b752c1f5cffe189e17970b5b87adc191e084f2c7394f3a9bff37bf040082aa41866167d0bb9823cc1ae63b4f304d82d6c2eb61f5b046d82fcc3fe60c0b050582d2c2db6170b05ed823ac17a6097505c982d942baa1e053ff482da43c0216e0a67fc298c811174ff85549d1fc3f2a627f287f9b1fc1552466304d49a5faa1ff0c33198b8344c2ee64d7f3dbf9d9fcb1ce517f2f27857a46eb57b7f8efe830cc2e6670e7041d8330c2d860bf32e3382b6c2bb64f58a6bfc20042c020b013b0282fcc1a1616e13f3a5a5feb1ce15e92f27945fe189e17970f5b85e3c3c9e0c8f042799cfaecff1f7106cb836dc11ee1ef7060785fdc3bee16b72841831dac4ff0aa92e3f9f0bc98fd5c7f9a2d91afad8ff0da92331531fee0aa5162ba3fc21dc3cde1f4f0f2b8595c3f6e096f04d895afae0ff1f933436541fe3e46371104918574c2cae0b6f0fdb85e6c3f36085b05f987fcc18160b6b0b4d857ac16360c1b051d8aa7c2efa25bf2512834b4dd6955bf84ce926fc3e46165705b787edc8df549bfbf5f92c9ae37f0c330b99835cc837f0b930ee95fafe77c2169b0f4d8266cf8660d9aab5fdaad4a79d66bfb2b18344a8d7f080105548324415220db0a55fc2aa418661f55046a87ddca97d7cbf8efe82e942c3e2a030f015d2fe5c920b4aaa5fc2ea410d276d306375e2fe3f2a478cac5fc2774157a15fca45fc57f4ae9609fca85fdfcfc402560bf855285a94175d7f3f8fa58332c18161e0b042d878ecda7d673fa4b185b74cb9d7b3f868e917dab67f0c011ebc82ff2967f697b0b655ccfe2d361e9b389f8266a867f0b1d24175f4fe1b02080905145b4fe1a3a62271bfd5d4fe2d5215fb13b2594fe100216053c8c85f94f2f20c213bcb5c4fe17e61ff30605877cc12561eab0f9585eac1456563f840082f64180a7fe90f028360412821e4139b78591414ca1eb906c2570fe10ca5466b61fcf38c2f2a49eb052d8c2f46615443f86099dd6af07f42cf27ef560fe2d520b7106bd85cec2bf66f65283a500fe166e0caf0b1f82474e2f54fdf84f482744177a0971068c85cc42d120a40b5efc2e94123d4bdfa888830cae7bf7eef0ae4829643fba7fef3f6f822942d4a1ea506099dfbc2cde775b0f7085c2c1816099b0afe8e8cc3d7a50c6bf6fc267410aa1f230b379337c958e4adf05f98d0043d7a71ef0afe52b7e18660d0b0b4d87b842bfa09fd3bad85dcc71754cdfb46f8d00417e6089b0b4d857f4471e09bcb46fc300415520bfd0619857a4853e15fd04fe832f42fd20819060c87af410fa0cbf04469417c2dea1ef505ba8595418aa0b9f06af8d15c17e6098b052582eac16d60b5b06d8820a412ea17d105c48779411e616352eda941d411ca1765048f8244c2e7609930eec8318c3ef60c870ae38589c2d4e0ce7064292e5412ba094305bc836242f061ec10bb385db415760c270b965417e18020c331a2b82fcc1496172b05b582d6c15b615db0414825d411e65db50b998d55c12260c3b0b1d8318c3fe60a0b062582cac1292163505f2823b4123e0d8530bd836948baa099305c98776412ca1e85064382a1c2e7608bb0413823ec3c4e1ea70b96825742eda1ec106c450a7e1552169b0f4d8266c1b360b9b05f987fcc18160a0b0f058212c1256083b05e587cac3c3616db0f2582f6c1b160ceb2c0f9307c10521df10bf4877a42fe20be90bd6836c4173e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17eb05ed87f4d7522164f0bacbea4411be0979125c824e4760a0d432be57ea4612a657cadd48c2004ceda4aa70514935b4cd5615ccc548c200412aa1655062aa624417e61df305a5820eda922676d0514830a5e92208df042f821250a21f491a6559caaceeb5d4918b278d2edf122a49185edb12461816099b162b7e24618661fd30f2985ccb31230c330b4d8576c77c209fd0fe9835cc2e660a3b0f1d8302c3c16080b0665950ac69769f1184a98d76bde230aa90619835a43eaa08d5056b87ddc187e163f069f82ea410d20bdf0b0fa244412aa1655062a82e3c133e1e5f7c88b544417e61dcb044d85a6c2bb615fd0fe9826f5b7821f9b052d87fcc3c160c6b0b05b0783aa2308010ef9821accedab6e13e9f6144610120d80fc88c292c1a960bf30f0585e6c3fb6dbc10fe9624463bfa3e95057a85d644d260b8f0afd82fec2e760abb064387d1c168ec8110af28799554220a4b04a58352c17e60a0b0f05877cc2f361feb0fed92a9c3fa6ea118f618780b54230801720882fcc3b960bab0ef58576c3fa6083304c99c4d4133e9e210fcd8296cc0561ff30f0585d9418d6160b0404adb841b01e4118400877cc10d64b635b70828a41b021df1040492954133dc8118f2f825e556825b4ad808c2aa4186608cd537085e6c3f36085b052d82fcc3fe60c0b0f058292c3b96089b0b4d8576c3f960c6b051d8582c77c215fd04fe87f4c10fa0a5306b985ccc1aaa1f55046a82b5c3dae1f77067b87f3c13be0c3f0b1f834fc17520c6f0b778587c137a171160f0b63058582d36125e993e84957e245706438797c2e760953059d82e9c819e1fdd2510a8d8415ba0b8f05c4adb845f1dc1e18400825542caa0c5505c78267c3cbeb6e106c082025c2c225b8db70c200410920c29051085f934dc3f0c16f308576c3bb60bdb0fed82fcc3fe60c0b0f05877cc2f96086b041d82f2c2f56099b06a5827f539c2d4e16e70c7f3c68ad9ce18bd09aad4162276d90b88831bc2cae51eaea70f938418de3456f270c300415520c3376b0af98468ae1f55046a82b5c3dae0cf704ef830fc2c7e0d3f05d485bbc2c3ee2c16c60b4d8497a64abf27d08915c3cbe0c8704c385cec1b760b3b063d87f1c834ea3610fee858b46aee1e8d06a1829043f820b3105d0859e4171217e4e9b0c5ae468199361a7d0b8d86e482162cd1b0c2d341a9a17cd135c93e847f761f3119db7b58612aa1655062aa85858ac23456dab0c2004155208f10678820a42d6dc561840082aa418661f55056b87ddc133e1e5f05c78205410920d81040485d95c2c35b1905146858618660d730619b6f042e65be6186aa8d15bbcc316a90efe828cc3fa6083305298264db8c20ad50b6a820bc3bbe1e3f0b9f829bc3c3e17116530831546b72095ee530c77f43c06095304af825e4122a0ac70b6385cec11760c8705b3a4d03b8c30c0105fea41843db209d90aec8295c2f6e08af066787d3c2d9e17117830be186110ab861864382a1c2e7608bb3a9f8211c106a6182f830c77f418aa35b90ee764186180216a90efea4e842de21ef104f8857c419ee08770f3bade8418aa35b90bbb6de863bfa0c330f018594c12a617330bbb820ec116a1fdd05f9834542d360ac70afe85cec197a16a70b2e64e8707420c6f0b2b87edd804183a18b54877f41466fca1059e87cf41a6e0c0f061f836fc13fe17ff0ff78227c2e22b9a1062a8d6e419bdb9a18efe830cd0d421e030b298330c12a61733066f820ec147608b504bc87f7417e60c0b25448796c16b609ab0b9d8784c14ca0c870b538598c110a165d0eec877c44b7186a18600858e42faafa21045a825e4110a0c87054385cec11760b3b05638231c2e2a09e504c49d98bf943eca1045b82c3c1a7ec020f650c30043bfa0bfd0619a0c84181a1e0d0eeb85f5c3dee09df0af78347c7b76ef210f018594c12a6173305af820ec18aa08b504bc87f7417e64a890b4d85cec2bfa16a7065e83173de4316550b1c85f557642a3211349857ec17f6173b055d8321c3e8e0b4769906ec861af60b7b0bbd85cec11760abb06a38231c2d0ed3218b728221412f21e64d190ce135f7020abec190fa7054782d7c1481085c45b182ee214f10a548416ae16777e1075486137640ceca90c77f41866c92104ab831dc3c061653066185ccc10760bf371e072487d682a12169e0baf043bfa1e0304a9a7083424308b504bc9fb2c95120aa3065190f4b3c435b4b6de07b88612cac221056b85bbc2c3e16390beabad045b02fa21661082a8c957dfa21860082ff4d76a088527d08208c1af2225114808359c1482173b04c487d1c5601c2218efeb20843c05fc218577bad05f702171ece10fee043ebdec218fee9d1b48299cc21845a825e4110a0c87054385a1c2e7608bb055d82cec2c8e0d67042382f9c138e4a930efa720862ca68821861982e4c2e665c59056d64086166e1e0f0b1fb00863bfa0c330f018594c19861733041d82fcc3cb60b5b0f09933ac2cc5d7c18efe83155a782ebc10b88b6f05978235b9056f76f063bfa35b90f2f7af063bfa35b9046b72f063fbafb8128639d1b4d90dd3c18efe8d6e416ede3c1fdc09836b47830c010b5487a4413220d910b9b8355c2eae17110f38835ec16f6173b045d8591c1ace084711288ecdc16ea08f50492824141189e9c1860085aa43bfa0c330fba82bd43dea92c10f48836443dae173706ab85d5c2e22b2c14d60825943c06165304a985ccc19ae083b04bc82fcc95120b5b0b9d8784c3f0e5662cd60d28d43eae22510b1c8359cd37208c4d960c77f419861e02c960e0b05f181e2c18b7785c4585837e2b134960b0617fa0a330bd18218c103e0c9f0b8889a4c2bf61dfb1ccb85cec11761f870f238ea041a0a0d24fc60c5c444d26d8c18afd82fecfc56173b055d958ac15ddf0c18554830cc127a0d3d1df085a6c3d36099b05f987fcc18160d1b0b6d82f6c3fa61dfd0f0189644609dd7418bcd8296c17e61e0b0b059812b0e83080106a0879042c89db41861e9359cdf41eb41ba368835b5683) (ReplayFast.packedGroup 6 0x739504ba87a541b1ec9f12ddc82d6c19b60bf30f05824ac2f360b8b06c2a97c41462e5f18f208a25b4be30c011b15836c42c8217d1052082d343d92177905d0727c610022cc10f288cd8c16b60d4105f985e6c6c55c1f1f97899e0dbde296710b4777bc62fc6acf105f985e6c107625e3046d8282c11d6097505ca87a54131e0d8f0b1c85f54110a09793a3a85e143f260b6306627cbc731e2168f250b83004172a1e9504c78363df9e316390bea8221412f217793d936b3c616d60b5b04ba82c4c172a1e9506318263c1b1e16390bea82214198a09790bc2663c610020c01055485aa4b54e37e316959ce5412ea0b9504c7bddc42f220a510f2082da41b020b190fe0827a449660a40fbb8c20050ee20bf304c585cac1b628741187161dc62f36083b1b158978c50528740f5b8c5724d2c6f340e5b8dd2fc40258b718b849bbb3e6e30aa906198355416aa17550faa823543dae0bcf0fe787b7c2c7e093f069f82ea4123ad67142b8be5c4ea667cd305c7830f5e6818571ecb8be5c617beb9718eeead9c3b2e308653e6982e3c3e220c3d255f8797c3d2afe7104ba87e642cb2385969b085a13fce31dfd05b5823ac17e60a0b0bcd8236c6e222490fb38c26744b21b6718b91be9c3ace309552169659c63ca22d0cf338c2aa42cae1fb705b4619c62beeb3b0fd38c2004155294b1053a859d41b6a1fb54a3882a442d221e6904b4858041b52099d05caad1c4ed2a175b0fadb1ac43fe60c0b0b6d82f6c837db471c558a11c41a2594718554be1c414d216692593611c73962c2b0fc38c2aa41866d071049e834f477c257cb0b4d82fcc1a366062e838c2aa41866d3b12593835543eaa08d50f6b833dc3f9e09df061f858fc1a7e0ba90434b9ec47b86762af3d8c31bcd8261dfd05c7bcec489da1df30b0582fcc3c160b5b052d89243e763175974986cec7ed62084ee9d8c77f587620b5b5f5887d6b87631dfd0689ad6c413fa169b04cd82fcc1816179b0bf59f9543c05b5b1baaab46c43bf995b18efe8780cb106417b0bcd616c618020bfd0f6c827642bb20a570bdb822bc199e16cf0688be183a363179b1cf0646c6190e1e870b9d87aec2bf609fb5a806fac617e60c0b0bcd85fad55621e02e758dc0bc7c524fa0fb58c5f5c1b7ef7510f3765ac65e22702ef358c5cccccd615fce358c30cc16b608db05f98282c10760d9b52286aac63f1a09cce558c7c349ef18ab18efe82d6c17e60d1b0bcda34043c05a2b1857085733856325e3041d82fcc15d61deb5ca8672c61866179b042d82fcc1816089b0b4d828eca80994b1840082aa4133af031485882a442d221e6904b4bc2c43fa615db31c182f6be16372c90efeaecc4186590b1cf1887f4d9262ef3124b19080416d6176b6098823abde630aa90efe830cc3f320859062c829642cb217b5063abccc414d2eb315d98c344c12e60cc31aed7acc616b60bf30bcd820ed5321f3318554830cd52620d550faa823543dae0cf70fe78277c187e163f069f82e3dd2620c6f629882d6c3eb60bf30605877ccc855c5318efe8344c19861e033fc59e5e5ae81e9318432a60c3526337e31009724c615520c330f1e824f42dfa169b0f4d8366d82630bf30ff98282c2f3616db2219678c615520c330aed82f6c2fb60bf306058282c3be6179b041d87dac13361f5b0b1587fad90621f99042c8316414b216590bda831d584621e3d049e85bf384630aa906198fe6c1aaa1f55046a87b5c3eee0cf70fe78277c187e163f069f82e3db0620c6f2e9a82554cd7e3e94ec18de5e4a079983185fc974d412aa3e94e418d080477c24962f818c2294194a0aa50b5287a943cea0bb5043a829d56022cb517be8a5f4419ee0a0f51c882fdbefa31ed7049ba8e44106d97d1ea68a4f442c6e080f0f97826fc2fde0b6f1df0879fd66a2169b068882fcc2c9e1df37ce864f461552cad1056b87ddc3f9e09df05d482f7c18de16ef7788974d42f4286d105f9877cc2d160d1b0bcdbe74513a215fcfce8c7a6c13361ff3060585bac3c9617eb5d4862747c3a2094b050587fad4da209ccf0e8c77f414520c29220db1b4417d617eb0ff98302c19361f5b04deb9b4419868d0105568784bcda31e030efe69b47d4221dfce368db5ac100186d18efe8292c15d61deb04e687b0c58baba90e568fd34412de1fd70f17822fc3bee1def5a28acd4410761e3b0bd08f2ed39a30bf30f058292c2d360ccb3a157d34768a25c596ec8753463fa615db0eed82f6c2fb61fdb05f987fcc18160a0b0f05877cc16960c9b04cd87fac1a963be10afe827f5fea2dce15ba87fd463bae1ef704ef836fc117e1e6f2a158213deea30d1152a06dd4615523457056b87ddc17520bdf063785bbdde225d3504de85e849ada4aa6e5a8c3554147ea3910bef6cd47de228d5153288292c3c960d4b05f98302c3c16083b04cd87f6c77c2b4510fe96354610020aa9054885a4412d20da90febaa5443fa652c90aed6e5463bfa1e030f8682b0c1599a951f0a8ad14392a30bfd0bf18855c2f063c0d0b516454748a20c32f0a8c20ec14760bf306058226c2d360b5b056d8576c10b615fd04de877f44b221e030f0987b0c8831a651840082aa43bfaa0510478833c415e216690607878042e021df70b3bad584105209550baca114568a2083b051d82fcc18160d0b0ef58216c15c2ea1104e66d1461866c45105f985a6d48a3cb9104fe711462f36a990c228c7f4c2bb61ddb05f987fcc10d617ab040a82ddc12f224b90eeca41462c72176504bb68147ff221dff51c885dfbff2393910f3fa2e4418669b91041d828ec17e60c0b0b4d82d6c15b615db042d827f41ae625910f09933acabc99b918619aa6448faacb9186b985ccb17231fd30aed82f6da7230bf3624864e471522899151c8f764417e6179b041daa645d321dd918efe830cc2d360b5b056d8576c13fa1fd306b985ccc14760c0b042d8780c4b221ec30f0991064abc9e991d24887f4b53231dfd2cf5830cb1323163d0f7f87c7c77c2169b0f4d8266c17e61ff30605877cc2dd6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ac77bd4c96fcd3025fa0ebd4c30043c4622510f8297e84a0aa69e506b38239c149eb989063185cec1b76088d0b4787e1c2b8e09bb05168b55c3d8983a985fe828cc12aa85a905d185e8c3f46086305df8340de912d2492c0d8788cbf42259b067f616a77352087f69546e6a618020bfd0519bde2415261e937a44b4924b0361e232fd0927dca0aa6b2d5cc4828b4143e0b4d0520a29241112087b0f2e87aec1b4db6a98400877f4130208d9066c82b64185e0caf0f57824043e02080369948223c12aaa2a90b6eb4aa7e912d24979a09606b4553e8a90f96896fcbfd20a632675b05255692169b04678788c17e617a53f158915c19565e513fdd82b3c9f420c870b9d82cec819de8a98554824bd0e529f290afe827f468ae908905f98206418320c3d0b95859158e9208cecf94c30cc2d361e9b3d8882fcc3fe6083b04ad85ccc2cc616e3063e94dd30e53225106b385d9c11ce173b055d836ec15f615c705fd826ecad31d3298bee9f7f5da5225bf60a48266ceeb60c0b04d885c2c3dc1ed29c694bd4a52a522fcac694d380c1551f529b2bd9589c2bfa95298b4d87a6c13360bf30ff98302c10960b4b04e585c6c1076093b148582a2c3c361f1b04ad85b6c2e160a2b0bf582f6cd4f5be29d2a08213bbc53ae294f14cdc445ec69d88d714c20043bfa0bf50bfa87fd4101a0bbf043f83404110286298f119cf7bf4530b4b0fa58332c17e60c0b0f058576c10b61e3b7fc46c8a62d36099b05f98302c2f36083b05edbfe23f853bfc972146f0a62cea201305a587d2c19960bf306058782c2bb6085b0f1da9723c853099d55e4690a610021dfd5e2485fd43fea0d0104409fd6ce1de1deb0bf582fcc1816083b04cd87d6cf4f209fd05cab8d054691bfc98efe830cc18060a030b8987c4c11260c930499834cc3e6e0d0f063f87ffc16fe0b1d0b918777484bacb710ee96af270e92ff496464b4325cd92b6c90619a17242cea201305a587d2c19960bf306058782c16b615db042d878ec3fa6a5c9058e8c5cc1a25a5c98b1787cfdff1185c9cce4858bc3e7e091d259366726163acec95e249fd6c3bd60beb0bf587fac17e61ff306058282c107616db04cd85f6cf4f209fd05ca9c6fb9d93080104c0824059291b6c9a4e59b4d4123a46faf364c5b74123ab0c90f119272c3bfa1ddd0bee85b4c124615d30b17835fc2efe08bf06278780c12aad2490bcd87e6c10b6cf4963a482fcc3fe60c0b058f877bc16d60d3b0fa5828ec40260c330b998884c166a0cf304ba859f43baa39a0e464c2cbc2d7ebc490f3f6c3272192d0c984efbcdc32193df491009877742c5e1f3f1bf17fd261002168159a477d263bba17dd0627825557691cf49ea4494e64bca215fb05fd85cec15760c876fc471d262f4adc48c3a4c200419028b48dda4c77742c5e0d7f045fb8d2356937dfd65a4f05241a258b498540af1243fadb349840087a052693bc490efb78d263e7ebe48d1a4c7cfcfeb61deb05f585fac3fd60bf30ff98302c1416083b0b6d8266c2fb671bf04fe79526feb61deb0bf582fcc1816083b04cd87d6c2e664a2704fe72527229243fcc4a4c24d43ca637acd8a4c30cc7176e6b0c8a4e85243e5a54aed0a4c24bd829316e326756052617fa08236d246f926d2c6b648ef24c342c3e16ee4985f98282c2f36083b0bedbfe236c9386490ef7824745a563cbb2fd0ae6230c931f85048e8f2ed3491da498fe182e83349317592fd094e64a22e167ec524c78e43ba20d8d1a517492616760cbb0b9d82aec15f60bfb2f2894e6378930b1d5cb8771267f2e5e515a80956652d620afac624c30042d526c030ae88965cc64e09e904449fcb308931f2d068eae12614c65fe8ec24c2334123af788f424ff3c41801a84986008d38c1482666304436c12614960d4b05f98782c2f36083b0fedbfe266e22a9910fe977e262ece6188cfc4c2f1ce65a0abb05ac85decee9df789d684a822531121f2d6ec485b755712fb88c3c4c5ef41765fb89cdc485f742d6e9388cdc4c5f742d6e5fa0d5c4c57243e22e38920448298dfb129389b4c0896fbc71328731c4f9022414c6fd89cb448cefcb5dddd89c6c492c9b3b13371104918216c5e0248bec6c4cdc442f36085b05f98302c2d360a3b2eb57162610aa09232cea7e6272d125aeedcc4c2004155237e3414496ee4e72a0b5b0bad8336c17e61ff30f05824ac2f361f2b05c5ada2410a20d4106d8828c418620d8522ea82da36d13362b132d8a25b2d130c0105fe857d4bca215fb0efd82fecd3c663a70b9d822ec15760c870443832ec2ece61890b42836842c461df8c144dcffcc19e7e0ede44c571c3f8e173b06dd82cec1ace098730c47d2262b8e406522137522615f609fb0b9d87aec16760d670f439862371131759307776226192a0a14cc44c26742e22a8898fee92b1b9113371104918b6ec8faa5bcb24bd6422615523f0b06196822615521f99042c8316414b216590bda831d42cea17115e84a9c244175b70986198dbec2e660c7d29ea69c2610020aa9047882bc42d6e0865658485fdc187a60eee584cdc442f360bf305d5830f470b27ee90f428298c3bb29051063b6f427da1216b704329ebbbda135a6305546b4263c460aa311289d4cc1ace0b670bb38239c2e7608bb055d836ec17760c870fc387d1c3bce0a7b05fd82e1c1376eb717f04829642d6e50bf3a368293bfc13de0930d385adbbc1361a70fee9cffc964e09dd5404826d4bf4225c73e2a94154806e9a093353903f417e667b53b0266826b772080105ad85d6c19b60bf30ff98782c10360d1b0b6582e2c1a5adc0972f8836c3b8130801060082aa42d5217d1064c8208414620b6906c087a3c2bd229570b20827a4bfca0a410bc6835e45709a809e3f8b5fc4bf427c555ff882fcc13d6081b068d820ec12760d2d3ec36ffc610020aa906458226c81fab7f13bf287fa4ef95b7f1bc9282aa3afe30aa91bf187754ae9e0b68e3f8eafc42f4a168f39cab4fc593e298f105276afc783e2d3f10b4782614f3eeacf0e9f8c2004b54e) (ReplayFast.packedGroup 6 0x1f9b052d82fcc3fe61e0b05258772c1756169b0fe5831ac2c1609fd043eb38e42caa0c5504cfb158419a6774ae71cd2afdc582d8c1122b93e843cbe0c875b7085cec2cf20b3b05d385f943fca41a70fee82e2414a6a361056e6c8e7a0728459065787abc119ec2c175a0824bd2932238f3efe85a6c3d36099b05f987fcc1816084b05a58272c2e36083b049d82a2c3c361f1b04ad85b6c2e160a2b0bf59a9ec18fa4ceae81cc315508b215cf2316b7f6417e6169b4844827f3bfb30b4b04359c923dfb3f0310f11b78a51fb31fdd28637df670e92ff496464ae76412aa0c5542ecad3654bb2f3d90b1785dfc3bdeb049237d82675ff21f3d98400877f41866bc490b918236419b216d904478573d12921733041d830ec3c760bf30ff98782c17560c6b06659b1eb4bb31ddd0bee8313b0bb31f3f0eeebb36373b3bad90b6e877743e7e17e305bea4b643bba17dd062785dfc163e1def0bac99cada4925399057d85bec3df6173b045d82aec2bf617bb060385dec154e8c4938959069daa02169cdd6cfb36595b2163f069fae165e9b1cad9e16ca4b6545b21eaf5e2485dfb25b30caf5e24835fb45b390597a6c70b67b9b2bc49065787abd89b1dcd986bf85dfd89b1ecd98f6f87cfc93969f993fad7d36729b2b4d985e7af12417bd94d9e26c8223d78920c4ee26cc20043bfa8459046c85b641202162f046782b3c2e46a95949acafd6413fa345705f982bac3bd6cab1306d6fd661866169b0f4d8266c1b360bf30ff98302c1416084b05a58272c2e36083b049d82a2c3c361f1b04ad85b6c2e160a2b0bf582f6c11b666eb353d64d672932238f0b4d87a6c13360d9b05f987fcc18160a0b042582d2c1396171b041d824ec15161e1b0f8d8256c2db6170b051585fac11b641eb353d6a566ef2a23350f67858e42faaa45904198264d7642aa592c5f85a6c3d36099b20f582fcc3fe60c0b042582d2c1396171b041d824ec15161e1b0f8d8256c2db6170b051585facd4f5aa5984978574518b226930afd82fec2ff6173b055d87aec190e1f870fa3832ec168e1787389aba1243cc98c598f3885f447116169b20f582fcc70cda4598aed9595417b58459a37dbe166133af030dc2cc572520b20aa9061987d5411aa0bcf0f6f82ea410d2f3b0c82cc20043bfaaf990bfa87fd43e7e49cb0566a7e663bd6d3910bf56be6610021dfd05fe85d659332099d5cccaf1242e4608d90b6c824043e02092f046782b3c2ba2672b41cc9cc743d9e16393653892e43f060b7964a860e661552b5990afe827f492f617e97acc85d94a1b60baafaccc31f51041b5998f4d8266c3fe60c0b0b7585c2c2fd61f0d51586e6662c5e0b1f0ef7bc0c43c46672ae4cce5265c3321e230b9182c7cce561deef0ccc7f4c1066099d040082aa43bfa0c337818823642db209010f80858bdd932169b0f4d8266c1b360bf30ff98302c1416168b068d820ec2db6170b0bf58236c15c215cd4e4c87aa4126241eb0b99825cc3c2608ad0ff667266b3960b92f64cc57f413fa1ebd140382fcc2f161e0912dc652662bb60bdb05f98302c133615fd1403827f3b1331dfd06198300c140617130f898224c19260933069987cdc1a1e0c7f0fff82a7c183ead190be98576c3bb60bdb0fed82fcc3fe60c0b0f05877cc1696086b05e585eac13360d4b3ba5857f413fa165f0b2a858e57a320b7f2a158353c2eb224b90b5c825e4d0d1bd198554b0b05d6825089057f6b4662dba1ddd0bee82dfc1a9ed519f9a082555f311e5198efe830cdf85208cd530c8300c140617130f898224c12660d330f9b8343c18fe1fff048ebf86412aa086556b47f8661a9e0a590bee82154e83278ed0be98788c2bb60bf305a5829f4e9ba3da0d30cc200580328819510ca486554320a81048ea0863543308016864ad7a43d020b0f5c0cb612324331f9704dbad7a344331dd70f7bad7a304330aa9520c879a558320955051eac06358330b97052c85f7410aa43fb59148248cd5f609fcd20cf43256bd20b0f7bc4ae066112a09550b5b829642fbab0495ab062066166e1e0f5af46c067c032d0c9500cad7a3c03308b7460068066161ef788e00cc2aa418661e3d049e82cbc2d7e09bf0f7f877fd47d21f7f068eb1fa42dba17dd66008593b8fd316fd0b4d87a6c13360d9b05f987fcc18160a0b0bcd85b6c17b608db1b88bd9c41a25a3e9848ebd7a42c9e0a590bee8b6ec77c2099d04cd8302c17b6c930faf4c2a7528d1b5e9e864ba3a43f320c59052c859642f6a0c75100982d2c2e960ccb05f987fcc3c160c8b0b9585a6c2bd60b1b069d878ec123afce97774900fde5d225c6f774c20043bfa0bf50bfa87fd4101a160305df821fc1a0208810fc7832fc12aa0865054e91ab4c1de16dd39ef8f6bbe5d30c2f0f578223cfbaa08cf04978255410caeb40fe74c7cb549d208010efe97fa47b5e1fe30491a42242dfa0aad375a87fd43bd9a4e98619823f4bfd23daf0ff185b4c19e61732f474c20043bfa091d7734b35a413020cd9056c830bc195e1eaf048087c05bad21f2d061997fa44b7e0a630b4d8266c1b3608cf05f98302c141617a50655820ec2e160a2b05ed8236c2e6616e33fdd8344c159e1e2361b48223c2fba587ae1b4c2554fc564fa12f289af8bbad30a9d0497675a6128e0abb0b3d6b5a6147ad168e6b4f39a522d20bbf043fb15a42fbaf169054e832fb8ad31f8f04aa82a74197e5fe90531827bc2f4af1690b6eb45a3e2d37dfd6f14b2d23a2d3f3417cc4645a710d217dd7bd4a79a412aa0a9d0b7f833fdef119e69854e8293bdcd3b6a95b34b39a617ea88690beeaf8a36cd308010619bc1a4fbfa886905df821fc1a02088157148344c162616e32675832fdc8d294690fc7821547b5e1733041d82fcc1a16098b05258226c2d3615fd04fe9c58cc8aa15ed06d887b8328d309556234791a618668d410b99711a6147a088d7a44824b444a26eed45b88359c1ab23e92c434d1bec964df0698b6e827742fba83a904a782d3c3f1ef789044a85bd411ea16551a5d8263daf52)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcec58ef1926e31d8b501505fe7db1618020bfd0f4685a34105a1dcd486285cec15f659c329cc82ad43e621749052a82ca43f3accc5052087cec137608bb06dd8791c2f4e08e7066e85e0c14460c230f927331617faf8c50bc182d9c51ee08bb04be85e9c3c2e08d3066e7e31617fa16f905d0859ec3cf60abb0f5d8251c10ce1f25061183373218b0c0105fe82cec18f60d673aa17fd1618020bfd362bb2d143d1a168d5da2835ec2e760b3b063d8359cb0360a410bc18232416628148dda2c5dc416e21ed10f9882cc4bd45cb45860082ff4145a092d0fe182d34741a0a430fc18ca259a8a0a41059d85cec1af6709937217351611120ad105949709c2ee1d545a83f9973b2a8b16a5305f87dbc19de5ffec2a2ea5142d4a60bf04b782a3c94c60d6ed4a2c2475f489c94585fe87f0c169a3a0d0fc1912b42ee20b710f988bd0b028b0c010b549a2942b8e1dc705e3a7e242e7608bb055d857d42eea0cf5059d857ec180e177b3c1f7e916a0fe74fedd22c79d44026e885057e8971b548b0c010b5482fe5910a08410fb885bc43de209f10af88265c176e0cf704fb8283c121e170f0f8785e0415d294455e2482fdb288b08cd7f42829dc154ac3850b6e85f743d6e09550f9482bec2df609fb0b9d822ec3d761f07056382e9c3cce0d67058b87a9c182e1e870be38894508920bfd051987fdc8b1a5a350446ace141b7a9ef9264a8797418a60bb306a685dd43c8634e30ba983453670b0bfd2d1a822353df25a1f0f2e70e17d10a9185044a821543d2a0b950f5b85ddc1aee099d4242828f43fee320f044682bec2df6173b045d82b1c1ace1ea7112887974e0fe4c95042985dd495060d14c8c2c2194133a84857242a0616123a4962ff42c5e94133aca850f7a825543d6e0a590beea12143fee384d06bd82dec2ef6173b045d82aec1ace1ea705e38279c3fba490ee542c2ff5690a16dd0bee8c83c15f609fb0b9d87aec174e0d670f43889443d0a1685049c85e0c14460d4d066e6d217d10a84855242b92163c468fd8d242c2475890bf0312593612161a3a9e297818917dbb10b45f75914a7623d10b16757d148804b910be519045283294154a1ea50f3a82ed410ea0a75048eb6265760a0bf50eeb87bdc185e09df04df85efd7c5217dd04cebc0c43c461723045fb78a55111bb05fbec82335177216dd0beea7415260a081f050fb54642d1d9305e68287dd415ea1ef50bac89a4d05820b4f3f1567416193e169f6a8c87a3b9a0b0bfd4a0282a8c1946aa056b02be415ecf21783111c8c133f20b0bfd051982df415261e93045982d3c12aad24929cc82bec2df61efb0b9d822ec157615fb060387a9c2cce177b46248b4dc834e1fbd041683173ac0b0c01065882cc5ecf20b4f04aab4924a7320a410f1c87a34b481aa058b548253c12aad24929cc82bec2df61efb0b9d822ec157615fb0b238211c2ef641a75a0287cc410e25fa304f46d0162d523f3723516501681565cf57c028253c169e8804fc02c300412aa3859692487a142d0a1e39139d6201618020bfd051982df570f2e97904fa82dd411ea1655062abd7e559f2a6f90b9d835ec3ef60c870ae385a9c14ce1e710f68894dd5df20d89173d8290416f21f3b065d826ec11760abb06dd8241c3e2e08e70bc185a342c5addf905ae92a8bbbf30a330bcc92aac1aba0bb30bc987973ebf31f310598895dc16f20d4d5cfc878e43d1ae36106426e7e6180262a3052087b4416761f3b0b9d822ec100e15c7067d85e9c12ce162d04e4a7be43f3a0b9d068c67be614660b7d4b406bbe6169a0d790b6483214174217450b3d946241249a6f9860085aa416760c7b0afd8591c162e0a4105a6835e4174216c904f48b4dc16f6177b045d82aec2f7608fb060385a1c178ebb795ebc6b3e6180216a905fe828cc16fa0b810f1c82b443d1a3fbb173d879c416f20d7b05bd85dec2e7608bb055d82cec18f615fb0f038591c1ace0b170bdd8301c108e1ea70b3382f1c2f06bd790f62858b43cc616430b4482ecc3f7a0c5d04f482d749555bb79860085aa4148272a706c482d341af209190b16905d4190a168d042e87d14760a15e365a06f5e6180216a905199f04c148272a705a6835e42c5a0ba120ba832142d1a16c90ba28ec1413d215e343c483463d2f30c010b54b630495aa4fa1064385cec16760c7b20d3a8d8526c235770f4682de414820b3105d08b4dc2d9209e8fb3cc30042d52225106518359c16ce1767047385cec11760abb06dd82eec1af61e470ff382fec137641a70416bf1e497a60d790682b31e3f8f30c010b5482dd42e0a1f054a3cb31e614820ad10be0879c42d122d10ca3cc28cc2fc60b31147b8db6413e61de2dc3cc25542eb2a7396c60a81e444a24bd306168239c1a0a0dbb16c0b548340f34ad527d08321c150e173b045d82cec18f616470bdd9069c3f9a0bcd73dc878e47621e7b98600829041af20b3105d08db643ce22d371678835243c4a2536c5dcc20043bfaf6b90bfa87fd4101a16030aeb85bdc3dbe16bf05df821fc1a02088104f78247d0c5295b9495c87e3b2b73c9b9062a8357df372ec21065f7e6e729321fd37c488794c107659ef58a4726e78582eb41065f88e3cfbfa1e9b04cd87fcc18160a8b0f0d85c2c3c961ee13a5d828a41026512b3aec7dae70d720b2f1df085a6c17e6179b1b88be1630d730801615cbe2e42d021e0f0587831dc2cee099d7818b16242d6e92b984aa85d64147aa738e15cc200415520c81064885a44166e160104cebc0c43c460a131b8885e6c17e60aeb0b0d85c343f5a8fd8fc5cf74e41466e0b90f5987abc1a7e0b4f04cebc0c4b94e1e236f1492b1bc173db39479c832bc129e099d7818825543c46de29051eae22419fd8f39dd9c8233c159e088f04aa85d65b681a7399c2c89d449f4239d11c376ece6133aefd8ed9cc2aa418661f55046a82f3c2c7e0ba90b0f85bbc171e09550bacb4d8497a61685051e8e163ba730aa906198572564721f5505e7858fc1a7e161f0b7782675e0621e2304918dc442f36) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179b0fcd82fcc3fe6082b0b95831ac90863ebd43a0a56c338ab080105ad85d6c3eb60bf30ff98302c10d617ab05159caa348ab1efb2b4c711563e46433ec22adb0fc87f5f8558efe830cd7f2a1f13044987cdc1a1e08ef0b5287c8c3f2a0bd30aed82fcc16962013048e947f37f2b08010efea845417ea17f50ffa820342c0615d70b7b827dc177e087f0680822042cde16a50f9187e55fb2a1f3f058e87774feb61deb0bf582fcc18160b4b04cd8804cf4f1fd958466a6c542dba17dd0fc7826c42eb29595065fb46541a3a5f64cacac7cb4111a65a504f782475b32a0bf3504a766561a16082b05ad85b841a263ca104f19af7ca6ddd1958b54830cc197e0d1d7f8a827bc3f4a5fe91da78f6bc18c6a09505f98342c2c36169b05ad85b841a261e050b0287d8c2dc609e30eec85ae42e66091f061dbfd15ed8a1ff3058db525416320a7d2211827a417da15fb0efd85f442e7608bb057d8791ca7320b750f9275256155238bb05b485eb42bd21791444a823d43d8a1f870b9d857ec3c0e565cc44ac3005a492539927eb969044e6e1e70d04ac30cc1076365b25ef7fc5659820a6305ad87d6c11b67e1505f98302c14160b51041d85c2c145608eb1a0085b84979e1e050622825d3362b8b15065f83474becaf168c58ac7cb5262a2013048e8f6bb262b099d0554830cc123a7dfd488a8344c1626173304f1957941076163b05f98282c2e560bab044d85a6c2bb60b2b04fe857f410660d854844adfc42fd208194410859141aca736ec88ac24742dc643fcd08ac20043bfabc15046c833643f2e09b7048087c042e9e16a50f9187e54f17e082b0515858ac3c560bf306058282c3c160b4b041d8266c2fb6088b1009b88543fa6091d48a8788563bba17dd04d885b84123a6902de0ac20041552d415054885a442cae16a50f9182474a45dd415840082aa595ca1f710478833c43dee1e0f0587878042e021fa90fdbacd242d4a1f230fca823355dca16dd04ee85f742d6e91e554a287cb41a3a2873648096ee416b61f5b05f98302c2d1609eb068d85e6c1076093b0b85828ac17b60c010efe90224ca920c6305319889c197a177d05568b63c18ee1e033b0492214fb0e4bdf0b298295419926f510be8828c4146a178d0ae182f4c2cee78bf04c996d443bb27e310f2c97944b8c668650f609300b23cb16590bda82bf411fa5bb90fadbbb941816170b0b707bb96ab462d8ed772f79256092aae56e72859642dc21dfd048e96ee4ed061f5b0b028302c17b65e5904e187f4b55cb0a59041472b97748ae8e50bee826c545cafce54172821db45cbbc4904b7a0b962d4adce4fe72c2335a9cadce5848e956fb39cb1df30b0582fcc3c1615db052dbfe2369cb080b210575396114a16a50f37b63943c4616134f1487f74804dd8e584ce82475e061e8e5ddb2a2394133a8484c472f83943fbabc4926aa743961056ee490b1578396123a55bf045285a94c17e087706b782675e0621e230b91973d412ddf76585fe87f0c741a0a430fc1967dc2dea4e56c3b2c7e0c7419fb658f3c9e46376cb16dd0eee82775a6ca08770b52aa515e6cb1f2d068ebf593a6cbbe2942a287cb41a3afd6566b2825bbfacb16a50f919458c5a5628731705a64039acb0801055485aa417fa0a3304d8b5514114a0ca50b5282ed410ea60bf0fb7833bc151e17af0baca5515fe8af6c548d28590411120ad16c3282ca415f616fb0f7d827ecb482173b045d82aec3d761f39045c857ec1a8e0ac705d38359c162e0c070bbd85f1c2cca17830f38835342fa21f310b16827a4104617c30af4820d41a3217bd056e832f41766087d0b5a87bf43e2a169b043782fcd974a1df305a58360418920b68ec32c5aa414660b890ba4a9e95eb4a9fa506ba82dd42d6a5399318c82bec2e7615fb058ba1e2413d19fa5f3d295ee41af6177b0b9d82aec2c8e0bc74762858b3cf4b17d165d269e962d5217cd2ce185cec167615fb06b3827a4106a67c2e5d2fd6941a861dfd0f01830cc2f361f9b042d82fcc3fe60c0b0b4d8572c3e960a3b28bdb99c43d7a329efad2c5aa50b4a3a0d78d29ad9c13d2223105dd6169617fa59c30b1685cec3b8e0d67045d85e0c2f765266f8d2c2ff4741a08b953526469618020bfd6352823242e924a670520820d42e120b3b692485cec3caa08070ef39670cc4ce0a435352c7e0c8845c6a5860085f8db94a17cd06a682d34d9ce0a4129cc82ca43e760b75052a85c24117662a3048387f9c3e624aab676277296180216a94b9285cec167615fb0f03a431414821fc105989f9ec2d720cf90437ba29413d20ab544527a2962e122d372cec82ca3114b16a9058c85da4b7ca0c350bc9afc943f5e1e5506449720b7e4b0aa90efea171416d2565d0b4d82fcc1096086b0bcda27132e4b0d7b057d8571c192e53990594858b413ea0b75047a829543caa1df10b848788c10de1faf68e287f0416621e710bc8bb4951d8a9d6940a47b4962d520bfd05198e8343f0608435512827a43bf61ffb045d836ec14f617a704b38225c17429ef90b5c85e742ce60bb30f39a7c4415520c337512829f5f44ad8890b8c8981c1866169b05ad87bf42e6635db061d8338c3fe61e13058d82ab43fd9fa258619831ac3fe60c3b0b997a897384a0aa8d512c2aa41632d3c5045da009414a6f025461292aac1a0e0abb0b3d82e842d729c25c2e282da52c82e825056563097968208d3065e85e74122e08dd0f5d821f43cf61efd05d085a6c2d72e82585f98212c10d60a496c447c0963f4e0c67055d836ec1a0e0d1725558234b004b0aa955e2b2d04197a179d066e87e9c10ce0abb0f5d8341c3cf6179905d0821f42d721efd42e287a6c16d21ff30b65a5903578b097d255582b741a0e0abb0fd374f1615520a33053d8241c2f4e1e1705d092aac2d7208d3066e85e742ce60bb3044b836ec3ff685c505b495974967e9640c2e2c77f42e961f4b0ff98302c18960c6b042da271614921e0304a9b6223a38b0c010bf182904c5461f3b0f98822ec120e1e470ff392aad1d8a) (ReplayFast.packedGroup 6 0x1e570bcb85c44eeb608370609af433d61b1e6f04278f6ec856abd0cf986e5435ba1a775b0609af434757617114186c35fc2efea90cde86c2335f4e1dd0d8f27ad0333a1b0a6f0bc785c44eeb617df0609be9c36a1b15c94c06b94332a1b176f5e067943618025435748687e04156e08370f2b85d654781e90de486b0033521b097f5706724363c4681f5057b8777c3c7e173f0bef829bc3dde09550bac8835d3c52083ecf06c23341146fa70d706c20043bfab40d5e0685fd43fea080d0680822042cde16a57e0687cfc3f2a1f237eca85e85e41a0b110fc77c8361866775b28f587f4c12e61733041da73443c75fc0df806830cb781b980d2adf85a9412debc15600685e84887e6ab4da06c2fe5601af3b57406a60347976840d842a9869c133ad885644466036119abc48f406e2034119a17235214620362e221f3ef806c5c8dca91b00df9da85e85401a800d6006680362e2285d8e006c26758909800d8b918304ceeb63cbaeffac20043bfa09810fac8236419b20c5704db82edc2f9e0c2f0b97832bd57ea16a50ba7a4fd503ea17a152fa6afd7fbea93f50ba7a07d42f421f2328b164fd703eac3f50bee8223b87eb1f110eee858bbfbebe1f50ba7a07d42f42793538e58215481deab497a94afd6457362bfb3d3c697d614ea793528f585c44e39659633bad858bd63ea09fd48a89706c1075b1f584cd8302c2fd646aaf0fac5a94123a1f9524fa607d62d520a3379da858f4167a173d0f9e822f43c6e0c0f0b0785cbc187e1ebf06df827fc17fe17ff0659b7dd501ea176f0feeab3d42fba1e4f04aaa8bd53eea167555ba68bd6114a0ca505528227c3fde17592fe7889459d61acf5f442a53d412aa099d4242a4dd411fd94f58f27821553eea0aa50ff782675090a08ff0ae882a74111a0d6d0b138789c2e7608bb059d8359c3b8e225117ab603d62d4a1f230fcaa91d3beebbc4904bf67dd766ea1e230f918dc442e46176f0bcd8216c12fe0bf3060585a6c3e9620130feeaadd43c9e091d2bbd6add612aa9375047f83475ef51b375fa3ab6ed518e9937585fe82235f8ea86754f3a858b41a9a0b4d64ba857d50aea173b06b39803c2f0608890b9c829743d0a32730f53615d617fa0c870b538205c3d0a0c5d2d9f99b9392eb0bfd2fe799c9c2f06088930079b39c2e763bcd064385a9d50921e43062e679d644a25fcf112885f341ace0b670b9d822ec2d4e17a7052e858a411b98675860085f8c145a092d05a68894415460d67047385cec1b7616270ef3826ec1ada096d303285d8bf8eb15c70ee385cec1176600f0f538222414b98c75f442a0613e8eb16dd74429258c163a1fdd04bf691d617f2bbb574429ecfd6092433f2adf823fc12fe1e1d0fee82ff5576ab4e50605828ed39ca330b0514822343be20a5d0b5387a9c134e173b045d82aec16760d670ee38249c145a2f5704b687f0d0ec9bbb58b6eb6ed62fba1ddd04bfaaed61362091d1ae394f3be76b0aa90619aa915a5aa1e3d049e834f41666163704078283c165e16bf04df87bfc2bfe1dff0bd4831a43c660b6f646485a943e461f950466aaad4123ad1b50b27bcad5c36a17b50b6e956fba36b0a590bee956fbc36b15c90bacbcad4136a17b50f7e9458c3d360d9b0ff98282c151616eb0f0d8236d8d6a1f7f1660aacd38d6b0a9d0446986953c6a17ef0f2a9ccfc10bdaab58b2c85c74c7721efcf95ac77f413621759729a85bd414aa1e55046f8217dba6a16dd479a82a74111a414d30d2a05142fde09d505ec82475616ab8b505158302c4899b8b5bc5f9ffa43d7217b9192e87c7c2c82c9451c8d6c2d62f36085b062d8296c17e60c0b05058782c1056172b05d5834ac1b56160b2b1f63cd63bfa1f7f068ea8cd4695acb350f0185e6c17e60c8b041582bac2c364843559af80d59069cb35840085ee412a60ce318c6828543c424884d19acb30417b20a632fb3835448229dd35861eb34d43efe0d1d63f4734d6111a61a50bf782754e67e091d0b7e794d7cc6a0c3d0400877f5bc6a1f7f068e89344bfd20b5b053182fcc3c06168b04958346c19c609852442877b454060d210498778d6153a9e358600bd225a492088d40a292ee4b0360b4d7bb282903cc6b179b0fcd8216c18b60a5b05f987fcc18160a0b0f058322c1056172b05d582bac2c36169b05ad82b6c2bb61e8b0635857ac163609db0fa5834ac1b56160b4a1a831d4a5699435e7ea8299418ca48432b1f8dc043f4ae035641a87dfc187aa034e41ac20041a3ac7e90bd6827741682170cf01aca81c1001a035854e8e134d8ae25c106bd85dec2e760abb0afda91539fabf9d5054ebcf54187adbd52b1f8dc043f4a65550ef88c8b4123a6c14edeac24742dfa0d1304ee8338c172631a6f9eac2004ca7ee5550b5c87ae41772085f0f8f83604174a1641061e8300417fab88912e08290467820b3112c185cecf0561fc306a49f9ebf3ab08010fbf834745982c7e906898dc042dba09dd0fd2b4924a7320afb0f7d85cec157609e306718351c158e177b0f8faed15ed8ae6d51f5e8280412623896f36ac300411be31a7045a83324172609650b32878542d720cf93c5f829043bb25a40e96ac200415520c337c2a82d542eaa1f55046a82b5c3eee0cf705e787b7c13be163f049f834fc17520c6f5a6c85a943e461f9504669182c171e95550bacb55543fbe0d1d051e97fa4695a3dc3053185bbc3f4a93550bcd87e6d9aaa0bf30ff99962c48c61dcb041582d6c3f960d4306898278c2c3ecb550f2f96d2c12ca49190500bed9396ab3ebd0b2083005a4920d4d432a64d563bfa1e0312688350c3eb6246306058295414561e5f0bdc994fb9aab0a550f2a8797dcaaa099eeaaac7cb5d2a995558b8e9bbcbcaab08010bcd87e6c17e61ff3041582eac18d672a8f4aac2ff4123a6ef30bac82a7574aa0a3d1231af954f97e38730fe19615cb8adbe55860082ff42f360bf305ad8344c13c6161f05d29962c70e625c10fe19615d0cab0a4105988ce0b74ab0a550f2a8797c133e9c5506898934419c6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfa2d04cdaf93416dd9f6d8554bddb43cd20b970beeae4b3eedb0aa90619a07d50eda0b550baa87b7c85a5876ddc9685b754bb209dd0bee85c443f1e507f39ff62db610021dfd7ea68260411b20cd90fcb826dc176e0bcf0597b6f33badb15c94cb687dc4132e0bb7067b827dc141ec26d62b682c75d8da0bf6e2b6f593503eaf52d05888777417ed996dc0fa85e8562da16a50f3a829d5b399b16d8400877f5fa9ad66d04c08236419b21f9704db82f3c165e172f048eaafd410b20c590b3aab1b3acdb9a6d0aeb87b7c2d7e091d6b26bf8b43bba0b110f9f669b738da0b110688ad3650e92ff495e24825bc3e46091d6b269639b84db1e7550d6609b7f45a0b6efe36c202c60269ce4ee36c2c7598599c6de066bb1b6162281f4d636c2aa503ea17a1543682c441a2287497fa482da416960bf304159bfadac9a0b1d057eaf0a350db8c2d044782e5c2d6e1f8f6836c2bf5d109906d85fa8775c3dee0c2f04ef826fc18fe8fad052c879d4109ebb8d5b9663eb7435a091d57c66deb63e46d7ad840085f7569cab04968728302c14520c290b028781414760cc10590a73941b01f3ad860082ff43eb21ed904ec8215c14ae0db70bdb87f3c145e08af42d6a36b43e9dcdadde24878bb1b5bb5ad622a878bb6b5b08cd048ea8e342dba41830ae4a5e330b5bd9ad7f26824754719d9ad843282475471a16dd0beeb46b4191df1ad854eae1241a5dd1ad8bac8344523620884d0d6c300417fa08a5065282a942d4a0a75415687d643db209d90aec8215c14ae0db70bdb87f3c145e08af0fa785b3c199eb8615956878bc163a842d04aaa16c3655b08cd0b888221412aafe4d048eb14b3055becad0f6b87b7c18defa2d5a6c7b2b7995a091d7c96732b7a95a15d70b37824756a59d4ad860085aa5fa9aaf2d0fc0822443d22099106cb82adc3cae175706abb7cb5de5aa3c10b8885d64c846f68d0f0e835c41af63a511d9b77cb63deaa3c17796ef124106daf2dc0fab3cb62f42d9ccc796c5b74123af68cdb96c22fc163ad84ccb96ef1242fbde72d8b54a1cb43dd281f4c396e07d41aaa16d7047b85f3c2bbe0a3f048ebd4b43bba17dd0bef85e3dfa9a08650bac97f3c44a2752f041fbdea4194a0aa50f0fb3ac43dddf52dfb46a21a36a5b0bf505eb828bc2bbeae4d7f16714b7725af68d51c67e4b63f2edff4dc96c2005225a0a81044887f5de25a16a558967c4b7a25ab12dfd168595ba25b0bf92adf644b79c5a0bf90b52b6134ab7efe2dfea682f5c2dee09f70f5f821fd5c19ce2dcb1682f5c2dee1ebf5a06859bb2c5bba2d7b468365c3f6e1df77d16c5c4503e9ba2dec26bb0b5545a0d9744346a8b610020aa97ea6a70b5571a1f710478833c4181e0b0f0b5bbde24112ab0495572670b63f6e950cf616c20dc3beeff0ce616c233508598c2d852c879d4172e084f044782e3c2c9e0c8f6b26610b7479a9bcd7016b40b57b9a0a8f0b3785d3c3f6e16570637adc33a05b1f590517a6033c05b16a577e687d6410ae0db70fe7828bd08aa0c8ef7e6f3f343dbefc0ce7e6c20043bfafd4d4f068236419b21f97062b826dc176e0bcf0617b6f362e5eabf4cde6c2f74172e16b7044787e3c171e0c8f5ee682a3c2d4ac454d1e6c2cbc2d7e4d3540a68593b7b9ba5d976e687b7d69b1edcd8400bd73419020a814c067d737fa9adff54c0682fd417ae16f704fb87afc10feb00d6f2676737be9a08cd058eb7b354d9a1f59042b836dc3f9e0a2f0f97826bc3e9ef68d068882f74191ddecd86aa85b5c11ee17cf0aef828fc167e0a6f7b468344417ba178ed366e03341a229ccd6d6682ffd4999dacdc96682fd43bae1ef706178277c137e084f05eebac33259ba4cd0b1e878dc181e172f061f87afdc99a1e4ece66c22441b2e0c570f6b82f5c126e0cb70bcb82f75ed19e4cd85eebcc33499b1dfd0619a9765819ab0cd0f898224c1a661f3706878353ca3d617d2d866e1d25fe92ecd95a6cb7fd56819c0cd8affb2323019b166f0ba7823bd7891df4db0e5a6d343cde166f0ba787d3c14de1fb70b2b82dbc12de1e5706379aad4162217dd048ebcc33369b17111edd83444656e1fd70f3f85f7c106e0bdf0efb858bc123aa5d97f867f53617fa0a330f418260c1b660b370b9b8783c195e163f05df87bfc3ffe091d78a685a943ceaf68d0fb7a07d41a22171104a782f741afdf14deb26a60341afe81f5443485f741622094ec0a6c2f757a19fe4d84aa9060b7c9b0c0b2d63779375c9a091d6b26ab8335c9b8e4d0bee87e3b1c9b81f50eee87c443e7dd64d84008216418b20a59452682f5c2dee15df0680822043f1e81f50bd08a783149b8c4d6926823dd2499d24dce26a493640260b4b0fa582fcc18160b5b042d8f38cc4499c4d86cb85add03ea0b1159a4631366b8e1f7106cb823dc181e1e0f058787edc2d6e09556c24a4d23b09b0bf50beb87bdc2bee1ddf06dfabe3414b2201305a587d2c19960bf306058782c16b6085b0f1d931d50ce1af8dc43485b75b71a0bf953c685f752f1bf36573c6c2775f489a78d85ee919ac109e17a152a06ee361622be28edc6fae342b928670f5c6c5f74109dab8dc0faace3417ee08bf41866ce363e22e38d4206b7433c71b840d0bcb68e3618020bfd0f6c8276414ae17b70417822bdfd1a55bf4c06878bc10ca840d0647825542eb20885064385a1c3d0e173b055d87aec2bf6177b04fdb4634187a36c0e8c6c2a741a5e5fa112dfae124a6f685b0ff46c5e851d1a1f4f422a968ac191e0b110f1763a37301a32b6fb46c300417fa08a5065282a942d4afc8d0f6c827642bb20a570bdb820bc115e16cf0fa78333d70c2c28d195b834456e1a0c8ee146c32143c46c00cfe46ed435ae1aac8d0beb8777d03e9ac8ddf86a07d415ee1e3f0b9f829bc2f1e1eef0f0fadc342fbed08d0f7ab00343c469e29041f87f742ba20a9d04468a483a11bc00d0f11a78a57912083f0fee9d033fe1b0bf741866fc362f2eb70d041b82675e06284850f1187f74a98db70da6bdaf433ae1b17a14e86bac35e61a) (ReplayFast.packedGroup 4 0x1ddf051f82cfc3e4653cecc8ee98741aaa17cf0aef828fc167e1f2330d3744774c3a0d550b6b823dc2f9e15df051f82cfc3e46fc6d44f67b8774c3a0d550b6b85f3c105e1ddf051f82cfc123ad64cd30ec300417faebed062087d643db20857052b836dc2f6e1fcf051787cbc115e09af06d7b09b5e75a1f99052c85ed418ea167510098323c1696174b0fa58232c19960bf30ff98302c14161e0b041585cac17560b5b069d8202c1356085b0595878ed2fdaa01d0588b36b3403bd06d263a87d3c10ca37e30f1199d243c5ed7ed2e1fbc6b50b62b709261375fb62dbae884cbf6c25543caa37110fa78273dd10a563f057e9d60c199debed8600b3bb43f02089106cb8315c3dae0bd7049b832dd84da09b162f685e856bda0b110b8885e5c3cae0a590bcaadeb36bdb0837058eb5934b45657274216717b773daef2d0466a67b373db0a596836a293333dbf1ed0ae485f74123ab92cc4f6ccc2daf59f1ed8bcba47b43c469eecc8f6f7bb43cae0865048ea21a42dbaf7a92a6377bb63e469eed848ea21a42dbae400e776edbb42bee0dbf48366dbb63bfa0c33527687c4c11260933069987cdc1a1e170f05ffb53b5b9da0a590b3a8804c16960bf30aeda07d417a60d4f229a82c4411460b7eee76c2474a3faf4ed05bfbe8b43e4608eefa76c23341146bfc8ea76c5a943cea0a755796693b7badae8ed0b52879d584dadc6d4136879fbd1db091d4616b71b516da09b14fb6858dc101e16bf0f3f8ef842c9e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17cf04178577c3bbe0a3f059f85cfdcd3a16a50f3a829d414decf2d0bc7825551e5ae72cf34ee98741aaa16d7047b85f3c105e15df0eef828fc167ebf1d044aae7b54c3a0d550b6b823dc2f9e15df051f82cfd2e5a08cd5a4e829bc12aa178f0bee82475ea59b49d85fc87c8d493a17dd688e692774c3a178f061ea98741aaa16d7047b85f3c2bbe0a3f059fbcd94123aa61d06aa85f3c2bbe0a3f059fb9e3492c5bf1dd30e85f3c2bbe0b3f770ea5cb41362a61d06aa85b5c13ae08f70be7820bc2bbe1ddf051f82cfc2e7e091d598e829bc2e22ad1d73966cc774c3a0d550b6b823dc2f9e15df051f82cfd323a178f0588b34755a3b16dd7a96734774c3a0d550b6b8275c11ee0af70be7820bc2bbe) (ReplayFast.packedGroup 1 0x14c3a0d550b6b823dc2f9e082f0aef828fc167ee69d045283294154a16a50f3aa2674123a17dd7e46626774c3a0d550b6b8275c11ee))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124)) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b50 : f 50 = false) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 79, 86, 97, 100, 106, 113, 121, 124, 128, 145, 193, 213, 215, 248] := by
    by_contra hno
    have : (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 100 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h100 : (2 ^ 100 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h79, h86, h97, h100, h106, h113, h121, h124, h128, h145, h193, h213, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 100/2=50 by decide, show 100%2=0 by decide] at ek; simp [b50] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L1Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b50 : CertH5.Sinz.extAssign p w 50 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (50 : Nat) = CertH5.slot 49 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, true, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b48 b50 b53 b56 b60 b62 b64 b72 b96 b106 b107 b124


namespace Packed34Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 32 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 32) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 32)) (b32 : f 32 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [64] := by
    by_contra hno
    have : (pos 32).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 64).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 64/2=32 by decide, show 64%2=0 by decide] at ek; simp [b32] at ek

end Packed34Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L2Proof : Packed34Bank.R0.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L2Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b32


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main Packed34Bank.L0Proof Packed34Bank.L1Proof) Packed34Bank.L2Proof)
