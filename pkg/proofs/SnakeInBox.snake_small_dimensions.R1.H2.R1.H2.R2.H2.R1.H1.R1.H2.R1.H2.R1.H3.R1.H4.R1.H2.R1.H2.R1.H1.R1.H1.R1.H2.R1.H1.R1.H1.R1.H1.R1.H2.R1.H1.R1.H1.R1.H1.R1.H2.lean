import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(59,false,true),(59,true,false),(7,true,true),(45,true,true),(31,true,true),(7,false,false),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,false,false),(59,true,false),(7,true,true),(45,true,true),(31,true,true),(7,false,false),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (∀ z ∈ ([(3,true,true),(59,false,true),(59,true,false),(7,true,true),(45,true,true),(31,true,true),(7,false,false),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(3,true,false),(59,false,true),(59,true,false),(7,true,true),(45,true,true),(31,true,true),(7,false,false),(55,true,true),(38,true,true),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (3 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 745539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210971) (leaf 4210947)))) (.fork (.fork (leaf 26) (leaf 2)) (.fork (leaf 4292891) (.fork (leaf 4301323) (leaf 4276483))))) (.fork (.fork (.fork (leaf 11275034664) (leaf 11274838056)) (.fork (leaf 11274772520) (.fork (leaf 15771992108) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 138004616012003) (leaf 250))) (.fork (leaf 226) (.fork (leaf 1925211) (leaf 1925187)))))) (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 4489627)) (.fork (leaf 4497955) (.fork (leaf 4473219) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1193447346517305449837751713954) (leaf 136904835899561))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 4555235) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4432411)) (.fork (leaf 4538755) (.fork (leaf 4407683) (leaf 4506025)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4522393) (leaf 136904835915945))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 62129453998121) (leaf 62128917192777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 62129722466349)) (.fork (leaf 62128917192781) (.fork (leaf 136904835915977) (leaf 136904835899593)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 29140078370853) (leaf 192))) (.fork (leaf 136902151184537) (.fork (leaf 4227401) (leaf 4235779))))) (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 128108474425509)) (.fork (leaf 13422362683) (.fork (leaf 13422518344) (leaf 8255332411)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 122) (leaf 97926681115943859833552900))) (.fork (leaf 53332287332425) (.fork (leaf 99135754527527676485877768) (leaf 88255274414894044026257412)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 89464347826477860678582280)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 61029808365607) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 98) (.fork (leaf 88859811120685952352403462) (leaf 62129856700463))) (.fork (leaf 35737953558569) (.fork (leaf 59930162520101) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 62126769446953)) (.fork (leaf 105181121517887267174711324) (.fork (leaf 67626206978075) (leaf 62129722662989)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 61029808365639) (leaf 99135754527527676485861384))) (.fork (leaf 62129856897103) (.fork (leaf 59930162520133) (leaf 117108525703317)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 123318403422882320981590152)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 4424089) (leaf 4473315)))) (.fork (.fork (leaf 4407779) (leaf 1990715)) (.fork (leaf 1794107) (.fork (leaf 1597499) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1531963)) (.fork (leaf 154) (.fork (leaf 128154696997159993552978056) (leaf 96218610196615)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 4227441) (leaf 128108608430249))) (.fork (leaf 128108474212521) (.fork (leaf 127004935774343) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 87421443301511)) (.fork (leaf 127005338443943) (.fork (leaf 11677425710) (leaf 1368103)))) (.fork (.fork (leaf 4210991) (.fork (leaf 62129856897071) (leaf 4456879))) (.fork (leaf 4465183) (.fork (leaf 62129722662957) (leaf 4210999))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 4260209)) (.fork (leaf 4268551) (.fork (leaf 4243757) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 130) (leaf 4211043))) (.fork (leaf 106115691307167) (.fork (leaf 125905692598437) (leaf 95119098552453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 99517145063557)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 131781917177864399489368212) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 141304358969537) (leaf 141304224751809))) (.fork (leaf 4325697) (.fork (leaf 4334095) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 4309361) (leaf 1109271653573455062324326301856)) (.fork (leaf 57731273482279) (.fork (leaf 61029942616163) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 152334099125939478508273848) (leaf 152334099125940578019901624))) (.fork (leaf 4489723) (.fork (leaf 4424185) (leaf 146289027247455171178430628)))))) (.fork (.fork (.fork (.fork (leaf 4440549) (leaf 11543207980)) (.fork (leaf 99517413531813) (.fork (leaf 4227425) (leaf 12214296630)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 100616656707719) (leaf 12080078900))) (.fork (leaf 125905424130181) (.fork (leaf 4489645) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4227369)) (.fork (leaf 119311441666201) (.fork (leaf 118209782161559) (leaf 4243811)))) (.fork (.fork (leaf 4260151) (.fork (leaf 86321931657349) (leaf 100615985504407))) (.fork (leaf 136905775308983) (.fork (leaf 117108257235077) (leaf 62129454227497))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028069) (leaf 140204444672183)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4358499)))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4538777) (.fork (leaf 131781917195880447467733140) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 152334099125940578825207992)) (.fork (leaf 4440501) (.fork (leaf 4456857) (leaf 17248559281)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 4325729) (leaf 132386453901671256282251414))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 106115557073053) (leaf 4292961)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 152333840858011647692439736)) (.fork (leaf 136905641074869) (.fork (leaf 121510330736797) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 17248559295) (leaf 17043571204103))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 140244250521373594172883088) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 4243789) (leaf 135804116164807)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 130572843752768134553338000) (leaf 129968307114531869905174670)))) (.fork (.fork (leaf 1974385) (.fork (leaf 137826103698205960868233352) (leaf 117111478853765))) (.fork (leaf 4227393) (.fork (leaf 91277957943850287122137102) (leaf 43433863553039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 106114751783081)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 43431850270727) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 4227345) (.fork (leaf 62129454243881) (leaf 90671650296583557193433100))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 4210987) (leaf 4260113))))) (.fork (.fork (.fork (leaf 1171471) (leaf 1433647)) (.fork (leaf 30239724216359) (.fork (leaf 35738356211759) (leaf 15772008494)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 15771959336) (leaf 35738221977645))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 112711552835717) (leaf 112710479093893)))))) (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 1155085)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 99740291233316286277107722) (leaf 4211023)))) (.fork (.fork (leaf 4211019) (.fork (leaf 24740957921293) (leaf 53332689936415))) (.fork (leaf 139035177109789777520525452) (.fork (leaf 1810525) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 53330676293649) (leaf 1843297)) (.fork (leaf 4325659) (.fork (leaf 4309291) (leaf 35738356211743)))) (.fork (.fork (leaf 4227373) (.fork (leaf 118211393167559) (leaf 1712209))) (.fork (leaf 15772057652) (.fork (leaf 15772074038) (leaf 39035280089091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 117111747289221)) (.fork (leaf 4342089) (.fork (leaf 4358441) (leaf 56629748359175)))) (.fork (.fork (leaf 56627600613383) (leaf 55528357437477)) (.fork (leaf 1613893) (.fork (leaf 129363770354696766184784012) (leaf 117273036364967636236304517))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 4292881)) (.fork (leaf 4243781) (.fork (leaf 4260137) (leaf 55528894308389)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4243749) (leaf 4342033))) (.fork (leaf 106115557138605) (.fork (leaf 53330676293661) (leaf 53330676293663)))))) (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 69827243663423)) (.fork (leaf 4292929) (.fork (leaf 4211067) (leaf 61027123585063)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 12953575613) (leaf 1548349))) (.fork (leaf 4276579) (.fork (leaf 4292987) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 69827243728959)) (.fork (leaf 2023543) (.fork (leaf 93089501971846011145191444) (leaf 15944730714125)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 35738356146207) (leaf 90673421238059478307602444))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 1564735) (leaf 4243765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4210995)) (.fork (leaf 4358523) (.fork (leaf 4342043) (leaf 61027123585067)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 4292907) (leaf 62129454227529))) (.fork (leaf 62129454243913) (.fork (leaf 108312969388163) (leaf 1351717))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 62129856946281)) (.fork (leaf 100617059377319) (.fork (leaf 4260143) (leaf 69826572574767)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 69826572574799) (leaf 31338833174565))) (.fork (leaf 99517413499013) (.fork (leaf 4362592313) (leaf 132386453901671256282153110)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 129363770408739961713229964)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 106114751766697) (leaf 106114751783085)))) (.fork (.fork (leaf 59926403915789) (.fork (leaf 4362543137) (leaf 12953559217))) (.fork (leaf 12953575601) (.fork (leaf 62126769446957) (leaf 1450033))))) (.fork (.fork (.fork (leaf 15772221512) (leaf 112713432342661)) (.fork (leaf 1089541) (.fork (leaf 4506057) (leaf 4489681)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4489649) (leaf 4440533))) (.fork (leaf 4440525) (.fork (leaf 4440509) (leaf 4440493)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4407735)) (.fork (leaf 4407731) (.fork (leaf 4407727) (leaf 4407719)))) (.fork (.fork (leaf 4407707) (leaf 4473241)) (.fork (leaf 1286173) (.fork (leaf 139035177055746581992079500) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 24741763391493)) (.fork (leaf 24740152582149) (.fork (leaf 69825498701855) (leaf 68725987057749)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 121506572230797) (leaf 119690002524450360552145028))) (.fork (leaf 4424141) (.fork (leaf 4424077) (leaf 110512261111941)))))) (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 1417261)) (.fork (leaf 17044242358287) (.fork (leaf 25840603766799) (leaf 1302559)))) (.fork (.fork (leaf 15944059559941) (.fork (leaf 4555181) (leaf 4538829))) (.fork (leaf 35737953443865) (.fork (leaf 123318403422882320981606548) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 1515577)) (.fork (leaf 106113677910169) (.fork (leaf 112711552966797) (leaf 110511187370119)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 15771828248) (leaf 126945623585573977877397636))) (.fork (leaf 90718904295555) (.fork (leaf 4473253) (leaf 4489677))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 89462576903014139050622984)) (.fork (leaf 34638307680279) (.fork (leaf 84626873552489231146975240) (leaf 4276505)))) (.fork (.fork (leaf 4309265) (.fork (leaf 15944596496389) (leaf 129968307114532419996565646))) (.fork (leaf 1105927) (.fork (leaf 35737953542169) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 106115288604825)) (.fork (leaf 33537051025421) (.fork (leaf 12953460897) (leaf 100615582834823)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 53332555767837) (leaf 52228882915351))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 1908841) (leaf 43432789811215)))))) (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4456873)) (.fork (leaf 17044108140551) (.fork (leaf 46730922074117) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 142056975131983386175389846) (leaf 118210990497927))) (.fork (leaf 46731190542357) (.fork (leaf 69827243663455) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 106113677893785)) (.fork (leaf 69825498701903) (.fork (leaf 4440461) (leaf 136904835670185)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4522489) (leaf 4538825))) (.fork (leaf 4424137) (.fork (leaf 9060786307) (leaf 59927477723173)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 88521223397517)) (.fork (leaf 81923079708803) (.fork (leaf 137825513366366805143617672) (leaf 136902151184565)))) (.fork (.fork (leaf 119311441764553) (leaf 51129237069845)) (.fork (leaf 4424109) (.fork (leaf 4424101) (leaf 4440451))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953575609)) (.fork (leaf 86322065875085) (.fork (leaf 100948774286038799349235726) (leaf 1630279)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 141453323896930263274913940) (leaf 4424149))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 30238247673863) (leaf 4210951)))))) (.fork (.fork (.fork (.fork (leaf 120295719893919480815894662) (leaf 125132013540254747425161358)) (.fork (leaf 17248559265) (.fork (leaf 118211661586583) (leaf 122609976631495)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 4407711) (leaf 4407695))) (.fork (leaf 59930430972003) (.fork (leaf 57731273482311) (leaf 129968307051481475121987726))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 98531217821732469624815622)) (.fork (leaf 4211015) (.fork (leaf 121510062301325) (leaf 114912724033677)))) (.fork (.fork (leaf 128107132035269) (.fork (leaf 51129237069837) (leaf 4309323))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 115457138711701987074490430) (leaf 69823350956063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4325759)) (.fork (leaf 4243835) (.fork (leaf 4243739) (leaf 4309327)))) (.fork (.fork (leaf 4260175) (.fork (leaf 68723839311917) (leaf 81000834017453136196747268))) (.fork (leaf 1679437) (.fork (leaf 100949364644900102929465358) (leaf 51132458688525))))) (.fork (.fork (.fork (leaf 59929625468941) (leaf 68725987057741)) (.fork (leaf 68727060930637) (.fork (leaf 42333143965709) (leaf 59929625469003)))) (.fork (.fork (leaf 1646665) (.fork (leaf 114912455598217) (leaf 90673421184014633310388236))) (.fork (leaf 57731139264549) (.fork (leaf 39034206347267) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 57730333745223)) (.fork (leaf 4210975) (.fork (leaf 65427989127267) (leaf 103972048106303450790821912)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 100949364644900102929465414) (leaf 110016824868412175078228012))) (.fork (leaf 4227437) (.fork (leaf 52228882915343) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 4362592317) (leaf 4362575929)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 4227433) (leaf 95669054717996)))) (.fork (.fork (leaf 4456953) (.fork (leaf 16308863020) (leaf 138005287166179))) (.fork (leaf 138005152948451) (.fork (leaf 140204444672215) (leaf 136905775440087))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 142057860602721072089546950)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 93091568025198314593222676) (leaf 4227381)))) (.fork (.fork (leaf 4362477601) (leaf 4227353)) (.fork (leaf 118209782210711) (.fork (leaf 65427854876743) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 13691740236) (leaf 14698512460)) (.fork (leaf 69823350956079) (.fork (leaf 117108525670533) (leaf 4440571)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456887) (leaf 4243805))) (.fork (leaf 4227421) (.fork (leaf 56631493189671) (leaf 91277957880799342247591950)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 139103053717709)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 140200686117039) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1876069) (.fork (leaf 2072701) (leaf 109962840309806))) (.fork (leaf 1957999) (.fork (leaf 109962437656616) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 4292939)) (.fork (leaf 4260167) (.fork (leaf 127008023060679) (leaf 136903762043081)))) (.fork (.fork (leaf 1892455) (.fork (leaf 109412615250051) (leaf 125907840344261))) (.fork (leaf 1384489) (.fork (leaf 4362592289) (leaf 142057860602721072089448598))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118208171532423) (leaf 4407767)) (.fork (leaf 95668786282536) (.fork (leaf 14698266670) (leaf 12550783022)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 125908377247941) (leaf 130307497500845))) (.fork (leaf 39033669476355) (.fork (leaf 152334099125940578825339064) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 149311710749391465442230478) (leaf 4407791)) (.fork (leaf 140203773452463) (.fork (leaf 131407143526567) (leaf 8523849851)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 1777753) (leaf 134705007206549))) (.fork (leaf 4440547) (.fork (leaf 135805190037703) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 61029271330831)) (.fork (leaf 125905692565637) (.fork (leaf 4424165) (leaf 4243821)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 138001260044443) (leaf 138001528610971))) (.fork (leaf 138001394393243) (.fork (leaf 14698217512) (leaf 14698479688))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 138003407855771)) (.fork (leaf 138003676356763) (.fork (leaf 138003542139035) (leaf 4260127)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 152334099125940578825339096) (leaf 4555259))) (.fork (leaf 4538779) (.fork (leaf 53332690051161) (leaf 129361999467265690067828876)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 154147487882384119948886206)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 88859811084653856798556166) (leaf 100066832859176)))) (.fork (.fork (leaf 136902151184567) (leaf 42334217674757)) (.fork (leaf 135805190037671) (.fork (leaf 35737953558553) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 123318403422878472489566344)) (.fork (leaf 85222285795459) (.fork (leaf 85222151577731) (leaf 43432789794823)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 55528357404677) (leaf 95509714816837451367415836))) (.fork (leaf 112434676557187077582258228) (.fork (leaf 78582687194285503361908741) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 64325524299827)) (.fork (leaf 64325524299797) (.fork (leaf 55528894275589) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 48932092846101) (leaf 88255274414894044227608610))) (.fork (leaf 20342374440963) (.fork (leaf 51132458688581) (leaf 113038991888536552793096246))))) (.fork (.fork (.fork (leaf 55530505150469) (leaf 65424767508503)) (.fork (leaf 43435743043599) (.fork (leaf 56630151028807) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 20341837570051) (leaf 112434676557187077582389332))) (.fork (leaf 69826975162423) (.fork (leaf 53332287234073) (leaf 4276569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4243829)) (.fork (leaf 4243813) (.fork (leaf 4243773) (leaf 4243717)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4211063) (leaf 4210983))) (.fork (leaf 53332555767885) (.fork (leaf 55528088969221) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 4243733)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 94300641405253634983526424) (leaf 4227445)))) (.fork (.fork (leaf 4227385) (.fork (leaf 4227349) (leaf 93696104730988573316399126))) (.fork (leaf 113039213253971786519593046) (.fork (leaf 4260215) (leaf 11543085091)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 117110136348821)) (.fork (leaf 12080021539) (.fork (leaf 12214255651) (leaf 11274616867)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 6913024035) (leaf 6778806307))) (.fork (leaf 2348851203) (.fork (leaf 1794083) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1138723)) (.fork (leaf 54429248413699) (.fork (leaf 54428443107331) (leaf 54428308889603)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 54428711542787) (leaf 92919001325703))) (.fork (leaf 92919001325701) (.fork (leaf 11677319203) (leaf 1237015))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 4227389)) (.fork (leaf 69823350956087) (.fork (leaf 4227417) (leaf 1744981)))) (.fork (.fork (leaf 136905775440055) (leaf 141453323896930263275028628)) (.fork (leaf 34636696870927) (.fork (leaf 10200834072) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 1990691) (leaf 1925155)) (.fork (leaf 1597475) (.fork (leaf 1335331) (leaf 118209782145159)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 96114251522628260181950494) (leaf 56628003282983))) (.fork (leaf 56628540153895) (.fork (leaf 146893563953245979992965286) (leaf 4407783)))))) (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 67624193450011)) (.fork (leaf 67624059232283) (.fork (leaf 84023517546404981246148614) (leaf 13422362643)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 135804116066455) (leaf 10201489432))) (.fork (leaf 42334217707533) (.fork (leaf 30239321546759) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1335315) (leaf 10201096216)) (.fork (leaf 10201292824) (.fork (leaf 10201030680) (leaf 10200743947)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 51132458639373) (leaf 55530505183301))) (.fork (leaf 2007157) (.fork (leaf 88253503491431971867082756) (leaf 12214255635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11543085075)) (.fork (leaf 11274616851) (.fork (leaf 136903762026649) (leaf 2089087)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 1275109379) (leaf 1597459))) (.fork (leaf 1138707) (.fork (leaf 28039358603267) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 1204243) (leaf 140200686117047)) (.fork (leaf 127005875314855) (.fork (leaf 1138747) (leaf 67623924883483)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1990675) (leaf 1794067))) (.fork (leaf 1531923) (.fork (leaf 3959644171) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 483363)) (.fork (leaf 286739) (.fork (leaf 286731) (leaf 21442020302851)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 12080537652) (leaf 12214755382))) (.fork (leaf 11677884462) (.fork (leaf 29139809902597) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 4210967)) (.fork (leaf 7718363235) (.fork (leaf 1925235) (leaf 1794163)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1532019) (leaf 1335411))) (.fork (leaf 1204339) (.fork (leaf 942099) (leaf 1138803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942091) (leaf 67627683438643)) (.fork (leaf 67627952005219) (.fork (leaf 1990771) (leaf 7718330403)))) (.fork (.fork (leaf 119311441764505) (leaf 1990723)) (.fork (leaf 942147) (.fork (leaf 1794115) (leaf 1531971))))) (.fork (.fork (.fork (leaf 548923) (leaf 1335363)) (.fork (leaf 1204291) (.fork (leaf 548883) (leaf 1138755)))) (.fork (.fork (leaf 548875) (.fork (leaf 54430859288579) (leaf 54430590853123))) (.fork (leaf 1597507) (.fork (leaf 1597451) (leaf 13422362691)))))) (.fork (.fork (.fork (.fork (leaf 42332338626565) (leaf 11274616843)) (.fork (leaf 110512261243017) (.fork (leaf 14844279480323) (leaf 4496384003)))) (.fork (.fork (leaf 2348900355) (.fork (leaf 1204235) (leaf 1138699))) (.fork (leaf 1335307) (.fork (leaf 1531915) (leaf 1794059))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 13422714952)) (.fork (leaf 1925131) (.fork (leaf 1990667) (leaf 4276585)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 4522419) (leaf 469803011))) (.fork (leaf 4456935) (.fork (leaf 127005875364007) (leaf 100617059360903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 1482805)) (.fork (leaf 11545744547843) (.fork (leaf 4292895) (leaf 4243755)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4276535) (leaf 4473337))) (.fork (leaf 81922811273347) (.fork (leaf 1499191) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 117110136283269)) (.fork (leaf 125906229436549) (.fork (leaf 139101174472885) (leaf 4407807)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 99135164195684672269221896) (leaf 61029271330887))) (.fork (leaf 4489647) (.fork (leaf 4473271) (leaf 78624276406403)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 136903762043093)) (.fork (leaf 8389615731) (.fork (leaf 7718346851) (leaf 67627817787491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 4358465) (leaf 4342113))) (.fork (leaf 745507) (.fork (leaf 4496580611) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 6107127819)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 57731139264581) (leaf 4227405)))) (.fork (.fork (leaf 4227397) (.fork (leaf 738238467) (leaf 99135754527527676485877828))) (.fork (leaf 8523833403) (.fork (leaf 483339) (leaf 67623924949019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 84023517546408279781031942)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 12080021523) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 6107127827) (leaf 3959644179)) (.fork (leaf 1812094987) (.fork (leaf 14844816416771) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 33538661720085)) (.fork (leaf 59929625468997) (.fork (leaf 51131384569883) (leaf 4260161)))) (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 4424117) (leaf 2080612379))) (.fork (leaf 1695823) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 125907571875973)) (.fork (leaf 35738221912093) (.fork (leaf 136905641205941) (leaf 135804653068487)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 117877573070759544562450567) (leaf 96217938911367))) (.fork (leaf 4407687) (.fork (leaf 52231030431771) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4440475)) (.fork (leaf 12953575585) (.fork (leaf 4309357) (leaf 4325725)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 68727731888189) (leaf 68723839311901))) (.fork (leaf 4243725) (.fork (leaf 142057860575698924233867414) (leaf 1946378259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 738254851) (leaf 55531981545509)) (.fork (leaf 1253401) (.fork (leaf 69827243532351) (leaf 8523833459)))) (.fork (.fork (leaf 34638307581975) (.fork (leaf 68727732084829) (leaf 2080595987))) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4260119))))) (.fork (.fork (.fork (leaf 942115) (leaf 114912858317001)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 16309330147) (leaf 109962706092076)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 128759233702948603344208010) (leaf 4260169))) (.fork (leaf 6778806339) (.fork (leaf 54430456635395) (leaf 8389615675)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 4260193)) (.fork (leaf 4292957) (.fork (leaf 4456847) (leaf 10939949187)))) (.fork (.fork (leaf 1318945) (.fork (leaf 1204315) (leaf 1335443))) (.fork (leaf 124806046703747) (.fork (leaf 124805644050563) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 127008828350631)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 119691183116071077963448452) (leaf 134705544192165)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 132384387839312852956790934) (leaf 12215017526))) (.fork (leaf 92919941079177) (.fork (leaf 131779851142528144019587220) (leaf 4407723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 4424133)) (.fork (leaf 11678146606) (.fork (leaf 1941613) (leaf 37934023614467)))) (.fork (.fork (leaf 131407143526599) (leaf 127008023109831)) (.fork (leaf 128104447385737) (.fork (leaf 128104447402121) (leaf 118482109776547054372307076))))) (.fork (.fork (.fork (leaf 4456841) (leaf 121509793800333)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 140202699579599) (leaf 136905775554793)))) (.fork (.fork (leaf 4489643) (.fork (leaf 13422977096) (leaf 11543928876))) (.fork (leaf 4424073) (.fork (leaf 46734143692805) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 135802505322663)) (.fork (leaf 125736550106432867944038544) (.fork (leaf 4456897) (leaf 4456865)))) (.fork (.fork (leaf 51132995510293) (.fork (leaf 136903762043033) (leaf 135805324288227))) (.fork (leaf 134705812644067) (.fork (leaf 1826911) (leaf 10671579283))))) (.fork (.fork (.fork (leaf 10537361555) (leaf 9866109059)) (.fork (leaf 9866092675) (.fork (leaf 1990803) (leaf 1925267)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627475) (leaf 10403078283))) (.fork (leaf 116008879808643) (.fork (leaf 98416693764227) (leaf 13087432835))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 109961363914776)) (.fork (leaf 92369177608216) (.fork (leaf 4456959) (leaf 4243787)))) (.fork (.fork (leaf 4260223) (.fork (leaf 134702322458773) (leaf 14698315828))) (.fork (leaf 99516339658901) (.fork (leaf 12550832180) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 15772475619) (leaf 15772459235)) (.fork (leaf 16846250171) (.fork (leaf 138004481728715) (leaf 138004750229731)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 12080734260) (leaf 11275427880))) (.fork (leaf 94018647187587) (.fork (leaf 85221614641283) (leaf 137826103698209809360273544)))))) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 62128917192721)) (.fork (leaf 16308830248) (.fork (leaf 16308699160) (leaf 16308928564)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 131781917195880447467733156) (leaf 62128917192783))) (.fork (leaf 1990747) (.fork (leaf 138005018599603) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 13423304776)) (.fork (leaf 13423108168) (.fork (leaf 4496351235) (leaf 4496334851)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 83022322917507) (leaf 109963377180726))) (.fork (leaf 59927477723149) (.fork (leaf 59926403964941) (leaf 112163608428616)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 64328477483107)) (.fork (leaf 69827243729007) (.fork (leaf 4260135) (leaf 48932092846103)))) (.fork (.fork (leaf 112161460944936) (leaf 108311090339971)) (.fork (leaf 98967321215016) (.fork (leaf 61027123585039) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 14698250284)) (.fork (leaf 4325657) (.fork (leaf 4309353) (leaf 57727112241189)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 11543666732) (leaf 97926681115943860034904130))) (.fork (leaf 13691150412) (.fork (leaf 4227365) (leaf 97318121824421)))))) (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 1597627)) (.fork (leaf 1532051) (.fork (leaf 1532043) (leaf 138001260109979)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 12080930868) (leaf 11275624488))) (.fork (leaf 1990819) (.fork (leaf 1925283) (leaf 1794211))))) (.fork (.fork (.fork (leaf 1532067) (leaf 124806583574659)) (.fork (leaf 124805778268291) (.fork (leaf 1925259) (leaf 15772442787)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 122108149311589196837830788) (leaf 139104127590605))) (.fork (leaf 4440573) (.fork (leaf 4440469) (leaf 13691347020))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112162266251316) (leaf 15504023779)) (.fork (leaf 100067235512366) (.fork (leaf 100067101294636) (leaf 12214951990)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 114912455614601) (leaf 139104127393965))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 111610833232003) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 1597587)) (.fork (leaf 1597579) (.fork (leaf 124808731320451) (leaf 124807926014083)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 14698332214) (leaf 16308944950))) (.fork (leaf 1990795) (.fork (leaf 16846315739) (leaf 13423370312)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 4538839)) (.fork (leaf 134704470319301) (.fork (leaf 4505987) (leaf 1925315)))) (.fork (.fork (leaf 131403384938639) (.fork (leaf 122609976598687) (leaf 16309125196))) (.fork (leaf 4424169) (.fork (leaf 4555191) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 88520954929289) (leaf 1335435)) (.fork (leaf 4506089) (.fork (leaf 16846315707) (leaf 122606352326811)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 94568200896536) (leaf 130307766132963))) (.fork (leaf 99517816152213) (.fork (leaf 4506027) (leaf 4456863)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522491) (leaf 113811198828687)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 4407751) (leaf 10201686040)))) (.fork (.fork (leaf 14698086424) (leaf 13087473688)) (.fork (leaf 12550602776) (.fork (leaf 10939990040) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 6107144219)) (.fork (leaf 127008023044231) (.fork (leaf 1597531) (leaf 1925307)))) (.fork (.fork (leaf 1531995) (.fork (leaf 132386453874649108426571926) (leaf 1990875))) (.fork (leaf 1925339) (.fork (leaf 1794187) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007331)) (.fork (leaf 15369789603) (.fork (leaf 13087563907) (leaf 1794243)))) (.fork (.fork (leaf 64327672078421) (.fork (leaf 51133264076821) (leaf 4276597))) (.fork (leaf 4276549) (.fork (leaf 4276533) (leaf 4276519))))) (.fork (.fork (.fork (leaf 4276517) (leaf 4276503)) (.fork (leaf 140204310323383) (.fork (leaf 127005875298439) (leaf 4555189)))) (.fork (.fork (leaf 4538837) (.fork (leaf 1794195) (leaf 98967589650476))) (.fork (leaf 4505993) (.fork (leaf 9329238147) (leaf 9329221763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100615985488007) (leaf 95667712540696)) (.fork (leaf 112160387203096) (.fork (leaf 88521357615255) (leaf 124807791796355)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 134705544192197) (leaf 4440477))) (.fork (leaf 4260185) (.fork (leaf 4473269) (leaf 4440499))))) (.fork (.fork (.fork (leaf 6107389979) (leaf 134702859460787)) (.fork (leaf 135802505322675) (.fork (leaf 4473257) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 139103053717661) (.fork (leaf 6913024067) (leaf 11677491246))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 12080144436) (leaf 1990843)))))) (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 61028197523471)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 61026049810447) (leaf 11543273516)))) (.fork (.fork (leaf 4424093) (.fork (leaf 112161863598126) (leaf 91819355463811))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 64328745918563) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4440485) (leaf 4456871)) (.fork (leaf 12953526449) (.fork (leaf 68727732019261) (leaf 483347)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 1990851) (leaf 15235309731))) (.fork (leaf 69827243728991) (.fork (leaf 65428391780451) (leaf 139101174472877))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 52232104501263)) (.fork (leaf 53332690051105) (.fork (leaf 45631544647683) (leaf 1275158531)))) (.fork (.fork (leaf 13690830907) (leaf 55530236715013)) (.fork (leaf 942139) (.fork (leaf 138430640403999518663131274) (leaf 4407755))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 119691183188128672001376388)) (.fork (leaf 117112149942421) (.fork (leaf 140203773452495) (leaf 148706731317236538923385004)))) (.fork (.fork (leaf 4440557) (.fork (leaf 1400875) (leaf 14698143899))) (.fork (leaf 130306960662733) (.fork (leaf 130306155323533) (leaf 12080021515)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 23641312026627)) (.fork (leaf 34637770711055) (.fork (leaf 10671595675) (leaf 13690830915)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4260121) (leaf 134705007206597))) (.fork (leaf 4424145) (.fork (leaf 131406606508239) (leaf 14698373275))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 14698111115)) (.fork (leaf 13087367299) (.fork (leaf 122712686017380005652349062) (leaf 140204578693311)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 4407703) (leaf 13087334531))) (.fork (leaf 4424189) (.fork (leaf 136905641238713) (leaf 17248559289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 4276531)) (.fork (leaf 17114833147) (.fork (leaf 33538661834773) (leaf 48929945346069)))) (.fork (.fork (leaf 10537361547) (.fork (leaf 34636696870935) (leaf 134702322573477))) (.fork (leaf 11678277678) (.fork (leaf 16846250203) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 16980599019) (leaf 16846315755)) (.fork (leaf 12550627467) (.fork (leaf 10939883651) (leaf 11544059948)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 4424085) (leaf 14698127515))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 130307497681061) (leaf 4424173)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 20341569134595)) (.fork (leaf 22541666164741) (.fork (leaf 22541666164743) (leaf 13745036271623)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541129293831))) (.fork (leaf 8246941245443) (.fork (leaf 39033266823171) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 4227337) (leaf 40133315338247)) (.fork (leaf 7147429601283) (.fork (leaf 40133315338245) (leaf 136351119769646)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 136352864600136) (leaf 125907840311429))) (.fork (leaf 140244250521373594172850320) (.fork (leaf 136350717116456) (leaf 16644792440)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 21441080778755)) (.fork (leaf 48933166964745) (.fork (leaf 48932092846089) (leaf 11545476112387)))) (.fork (.fork (leaf 4276537) (leaf 48929945329673)) (.fork (leaf 16643981347) (.fork (leaf 16643981331) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16643981379)) (.fork (leaf 16643981427) (.fork (leaf 136351656640566) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 34637770743823) (.fork (leaf 88255274378863047984037892) (leaf 68727732084845))) (.fork (leaf 4325683) (.fork (leaf 4309251) (leaf 22541666230281)))))) (.fork (.fork (.fork (.fork (leaf 135805189939383) (leaf 4489725)) (.fork (leaf 4473317) (.fork (leaf 4522421) (leaf 4506085)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 134705544077493) (leaf 139104664330421))) (.fork (leaf 136353133035596) (.fork (leaf 136351522422836) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 16644202616) (leaf 16644923512)) (.fork (leaf 16644595832) (.fork (leaf 16644333688) (leaf 16644989048)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))) (.fork (leaf 4456839) (.fork (leaf 40133852274697) (leaf 83417800140907063963435012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 4243797)) (.fork (leaf 4211027) (.fork (leaf 135801968418967) (leaf 77524764762243)))) (.fork (.fork (leaf 4522395) (.fork (leaf 140204310323415) (leaf 4489675))) (.fork (leaf 1122313) (.fork (leaf 139104664461525) (leaf 16643981403))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 40133852209157)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 128107132035271)))) (.fork (.fork (leaf 4473223) (.fork (leaf 106115288703129) (leaf 4358443))) (.fork (leaf 4342091) (.fork (leaf 12644987756547) (leaf 4325755)))))) (.fork (.fork (.fork (.fork (leaf 88858040197222780681601030) (leaf 9346855575561)) (.fork (leaf 64328209031205) (.fork (leaf 48933166948361) (leaf 40134926016521)))) (.fork (.fork (leaf 33538124898317) (.fork (leaf 48929945346057) (leaf 37933755179011))) (.fork (leaf 31338833158153) (.fork (leaf 31337759285257) (leaf 112434676557187077582389300))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 11677319179)) (.fork (leaf 113812943986823) (.fork (leaf 127007486189767) (leaf 40134926082057)))) (.fork (.fork (leaf 4309257) (.fork (leaf 4325721) (leaf 12550660251))) (.fork (leaf 57730333745161) (.fork (leaf 1138779) (leaf 9866141827)))))))))))) (leaf 698225385127853240133640929290))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 15 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 49 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.bitC 20 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩

set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog :=
  (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x201002d87cc41e620001011fc30040c020c710f208380418220b210358811c40475005b850080b041682005b0f208700418020e51043886e8400e20cb10200808ec1342016102d0839841b421fb10330879841f62023f006d83a843d621cc10058870c4116207b0806dc080401b61bb1032883544176203b10000876c41b61023f85a0816c413621b11005883f443d620d5103288036a047702c105a08010403820ea10f58808de398201b100584016e05820b4103c882c843cc2004100e0822c41d421eb1005883ac41c0206b100334089e34820f8101138088c1a0207110d5882ac400b61e4104f081e44164202b10f308070439421cb10eb08754200b702c105a086e84196202410f7083804096201e10f3080104038208b1005880f0400cd022381118790400ae0ea100208090403c20e010f704089e04021f31079880004044e0c008057c1a0416a20f8100578234403a21a410115834040026073103e8804c404a21e51049886cc43c8205a107008304437420b310f7080cc4048201c10e988016a0457022b05188015c04671e410117c094402610057850080b0438021ba102008730404621c310460834c43dc20c3102d0838041822053100f0810c4006e00568115c09043dc200838700824c4026100af8f18838c40c620d0100578020c044f1e410111c278404810083816086e8404821ee1061883804182201e10218801040382003307508020a015f0a010160828c4015e1e410e0086e8408021cc10118870c411820033061883044086100af8590800dc1062003080fbc7f44006501ef80f7871841fa201f703e880b8437220b91034886f4417a200ae810fc080407a207910ed0879840ca21dd106e8800041cc205d0810dc79040f2100af81c8827441d2201d10f68802bc042f0ed103684084e35a200008107c080418020e5100008194415a21a510e2883684041705a10f28407ee1aa21ac10fc8879840f221e4101688734419a204d08057c2e840a421a410468803443ea20f510e40834040ea21b5100ff82d4406a20a410057875440f4201fb0eb0402be1aa205510d60802ba03f71a4101c8874441b2201fb04a88054438a202510f28879040b420e5106d08194434a1019b81608294403350207850086e8438221e4106088094408221c510101c3144080101ff8d2081a0408a208510028402be3f221e6107c8802bc0f2101f78dc8807dc172101fb8d2080e4412c21d9106c8407de0922059104c88070a03cf05a100c8407be03de1e9100f3407ce1d22069080f3c1f8403cd01ef83f08076a03d700010d488100203cf1a410d8882a4436c1016786708059c162101e38d2080a44392101df86488720203b7049104484073e3482009100e74074e03a61a4080ebc38043e2101d3878881c42039f07e10d884072e1622031080e3c7444031d01c385d08690418420d110308826040d42018106c081444042202810488804443c220e1080dfc700408221e41060882c843822007e80ddc7004080101b78d808047c16c21b610008806ce1022026080d7c108403570c2103088260403020a110108804fa034f1c110608810420347048103b08047a033f070102c08067c03020e8105404067e36020d8106408050c13020481040883d840ec20261000882d8203371fe10e604065e1042019387f080a02031f07e10db04062e0a420421041086f8417c21c8080c3c0084390101838f2082c8202ff1ea101f0879040b420b210ef0801fa02f70de102f08108202ef0177003f86e843c8209e10460405de03c20e010f708230201af0841006b800da02e704810770405be174206e1003080a0435c20ae101708738202d71e4106704059e3c820e610dd08058400fd016380108108202bf006104308056e15020157879080a0202a7066100208398402c1014f8ed08138411c1014b807087d82028f028100a1c360419020981024083d840ec2013f808f86d820277011f05b0404de06c21d608099c0b0405421ba10e6083584025f05610f90404ae023e09608093c058402471e61073081982023f1a410d808698414c20260808dc718418c1011785908010201af00d702304044e10c2006100814043e11020a810085c12043841010785d081c043f420fa10081c0a0401ff0a81007dc160403020e80807bc2604044100f383d08720201df1cc10075c7904374100e78f408348201c709810f404037e1742022107408260403020c2102c08208407420280806dc7684008200d786d08034e0b4209a08067c0684084100cb8f2087a82018f004100e08030e1d420066805fc0884017709810610402de0d421aa08059c7304154201c10f9082c84015f1e410150402ae39421d21004d83282014f04a105404028e0842009f84508720200ff007f01604026e01421ac10f904025e1e420a808049c1c040e421b2105404021e010e01c08047c2c840381008b8d6080702010f02c10de083d040642008385e08730200ff01c1002081f043b821cc0803dc74841a41007781008370416810073829081c04124201210f10838840c420a210dc086a04150202210e108260409020c210440801be084208210010801ae3f821c808031c0b0403820041003183f0400cf07c10e604018e040202c105a086f040f02074105e08730407821dc106e08170200bf02c104e0807040082005b0f6083b04048204c1036086b041581005b816087304198204c10460803043e810057801983d040e821b408029c0804168203410ea080002009f020106a0815040001004b838082504028100478f2083902008706410d20400fe14820240801dc1c0438820c410540400de088208410020400ce3f020f8103c0400be35021b810540400ae1702002781c0876020047070106c081604130201810f4083a040d021a8105404007e0502001b8e4083204002f048104404002e14020201004087c041e02000a8009c1c0436020b010180874041a01000f8500808040a02090100808002e080200010f008001e1c0206008001c280404021c010600810041002) (ReplayFast.packedGroup 6 0xb106388304408e102b380e880aca000f0007035840c9e3f221c508191c7304078200b0818fc304436610273810082d0418020cb1013980002063707f1035080322062f009f014040c4e04020b410e00878043c820e010670818041d620b490188809de04ee00008187c162413921c808185c2e840842082100e48064a060f08b10f3040c0e3d920b50817fc38041d6200b0817dc742400af0ec9005840ace05660056817bc00040d921cc88179c2b44026102ef80d086b24159102eb83508344205cf0a010164873240e920cc902648100205c71ff1016fc1a84119102db87b08224205270ce10f2086e8403360292816bc1d2405a70e010e2440a0e14020ce10588879041cc21c01012480a0a058f0ce10588879041cc21ba1065880584047502b3838481fc4351209810350806041b02020906048344401920a89015940b3e04a21b310f208304437420cb10198808aa056702b306808098c059e02c70078804c40a120ad106288002a059f02c70165c7d2401e102c7812886cc43c820c11065880cc404760f49012b40b0e0e921b49018840afe040202510f2083004056f0b4900004095e3c120349034840a7e1742068106908218415c202808157c7f04104102b385d08690404461e71015982e2403a60b51015782624018206c103e883f440ee2073100c480a040e221d4906a481082055f02010d2080abc03360241014b827843dc200f10098879041c020151014f830040962000102a480a243cc2025707d88754439e21a4880e9c2e840a421a41067887e841292071100e980a0402921c81045087924084102b385d081484348202b305a8833c409c21fa103888074c0fa202810d5882ac439020e49032487224056e1e410128803c4057701510d2487e443aa102b785008080438020c0104388100400020a490144804c43ca209310124816841c020e610fd8871240cc20db1062487984089203b08159c1a24055e019b0120827843c821c01060080a8a055f0a01010086e840d621c110f20838041822025104f081804082200f1009882124053e00490147c000405120400813dc2e84348201d1013d83404051e1e410128803c4026208d1002b81c243f121a8904c08120403020d8107c482a240446078901408022437120731038887e4439e21d508111c088c348102ab85d080e243b1202808147c2e840a421a410e00830043742028f05a88066c05460b8901c48762405020d8106408260409020c2103848220400ae08d106c4804c43902029702c482624018206c103e883f4437c201890153c7a241d1102a38500808040d1202970078804c411a20057038486a2413020181010482a24053e000101448080a053f05210d208722419121c810ea8873c403a50293816087c4416220e01073087b8402c20292814dc1224000102978160824c436620e01060887b8406620293846080904008201c1066083b043981028f85d0802243e12028106c0826040e12028b8f0480a1e1da20308813dc2e8411120263013582d4401121f0901408360413020f090384809ec00ad02838078804c43522027f82848100204f705210d8482c243c120308813bc742404e70d090058409ae1402020100cd809ac3c821c010600832c4047603310608809be3662025e8135c0b0404a209e10590804c4008201c1075080bc439820cc102604099e04b61e4101288278416420131012080bc400810263850080804374206b10e08879041c020c110128818040822025f8078804c40a120ad100f54096e140202c10e0086e841962023b00f0838043dc202410460824241462040101188730204a70ce10588879041cc21ba10658805840457019b011d4063e021200b0802bc78241c1101ef83048000203b70ba10210830841a220a0905c081844130206a1024080e0403020d81010487024181204090404800243fe20ff103f886fc417e203f10ef8876041be202110140817c403b601ef0de8811043f02003100f8802be13e2069080f7c3f8403de00af00f84088e11e21af107184076e3de20ef104e08340416a202438fd081a02015f1a410057874440de21af101218340403b6022305788015c16a206c100c783f4200af0a01002b8690203b70a010d2080b041f0206710d3882d44398208510dd0870443aa21e4106088074404a2041100ed4088e03a20a010d208088c16a2005784288754400ae0b2101988790418221c010d988076a00af004100e083a843d62024e8111c088c146200570f2082c84008202f101154090e14021a410e78833c43aa204f105a8807441f020243012b82304048203710f388100411e21c010468808ca04af0a0104f087b843c820e010e00824c403b7040100b8803c2048706c107e881f843ee100af805783dc404860d0100ed87e840ee2025705a84076e34820681000982d440e620257806081f4204870b4101218095c3ce2068105a88030436e20a3103e88076c04a61ba10358879041c020b210758801043d62005b85b8802c204a700670160404de04a21b310f208304419620331011d4076e140202c100e082c843c821c010dd0801c408021cc10e1881ec40b6201da812bc280404ae0b2100f0879041c021c01015087b840802013705a88348404a61ca10ea886b0400b501378d2081b041fa204c10e5080dc4026e1d50812bc6904008201c1075087ac4049e1d51012982d440d820fd101b087584394204c104f08790437420cb1011d4094e1a42068102b8821841fa202e103e84093e05820b410550875c404971cc1005881ac4048f0e0107584090e140202c107c0819c434e20b510e60834840d021ba10ef087044394208610f2081684182207d10590835c4082202e1020083f440ae21d510113825c400b7017107c84089e358202708057c2e84058200af0f38803441ce2022705a8821843f420d2103e887a441a021ca10da88016c0ce21a710e6086e840d621e41070080f440f220b210300829c401b61e6101218768404e21c7103284090e1082021700184036e04021f3107988000200b7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45782f8878243d92044e8229c23440261044f85d081b440e12098106c080a04011203ae8225c080405821a710e6081ac41c02060107588111e067604438fa480002087f00690058410ee058202d10e6886e8419a21cc1075481342086f1e4100e3410ce05820b410d38873040d620e01075880fda085f02e90e74410ae07f60b408213c33a41f5104238d20815c406c20d2101bf8758203bf0b410600813a40b521cd1065880fdc06f70a01010080b040b92031103d4823a401d20ea9000087ea43ed20f6904d440f7e082601f101ef8714404a21e510d98879040b420c1107288734437420cb106d080cc4080e0ba1029080b040062041b013d80dec358207c105b8825c403be00890f84819443982028103b48071c19021b690e44812041a02088106c48720207bf08d101ef800c404f601df020fc0eec07b6041b81688734437420cd101b74077e1742052105b880dec01121f0905b4803c40502025106c0832043c820981024081c24110201c703688722403bd0417858883984049200f08209c0b040ce21a710207c730407b61ba081bdc0da40452037b001880f7c08171c51012886cc43c820c110e6886e84196203310203c101c04e21d6901b74101e1682040385b880fda07bf0b4106b480f7a07ff1e4101fdc32c407ef0969005840fce04020b4101f18172435a200010600831c43c820c110590811c407df027101f5c15a4016103e380b4879a407c503df81df80f7c07cf1ad104b4805a43cd200b105b880f8e04e20e6901a9c0d4c164103df81008000407b60c0081dfc0f6c1961037b8334809ec06f6039701df80f6e3c8203d78128803c207a7020105a08000434d205d106388398418220dd1023881944016203c3853487682078f020105a080f1c04d21c6902d08398418d20469043480f0c00d20ba9005880f3e000203cb8fd483ea2078702010d6880f0a078f0201026881ea419a21ad10dd4839840ba203c385d480002077f02d10e6883344076e036f01ddc0cc4063e00f081dbc2dc4073e031b869483b443a521e09036880c6c1721036f81b780b0207670ea90e6040ebe02a21f9101c1875443a421ea90604826040e12039a81d5c28041742020102908690438020c010200800040be20609007940e9e0402028b023883044175203a3863880002073f1ad100e340e6e0752021681cbc6e840d621c110f208380418220251030081044072701310147803c2071f0109000040d9e09c206808147c280404020c510fa480a3a01e702810f14832040d4204810d508220401e602ba819dc063c1681037b8468876a41b52037b019d8192406ee036680c7c2dc4031d03678d2080b0406ce038b87a48066c16a21ec901c18714404a21e4102d480b4439a20cd101c387544358204d10754826a2070f0ba10e90834843d0203c904c08060418121bc90f54806a41721038380a887e443aa21d210f548348406ff00e3060440dee06ee01cf01b340dde04661ba080e7c69040582019b05a8821443aa21f910d608714404a21b310f208304405a21cd101988334406df04d1013883aa40d521cc0819dc2e840676036f02f8810a43ea200d101038073c1712036701b9c3d2403360b51034087a043b02098101c0808241702028680e7c0d9c140205210d2083d2403360b51034087a0411921d8101e4826040d42038100c086aa404120aa906048102410121bf105e486f24390202a9059482e44395204910e94832a406ae1e910548812a4039e02bb045483f4438a200a90128875843c821ca10e0087ca408020f29039440dbe174205210140836043c520c8104c081a8409020f09071487a040f921b290d508220406b60d010d84814a41652026301b380dae1e92019b05a881a040922032881b3c04c406c702510d98879041822035f865880cc40515035787a482e4413221b6081adc148434820d890e408722406b61f9101ab80aea06b71c51012886cc43c820c1101688734437420cb101988334405160f4905c8874a41a5205c900e340a2e05820b4100e0801040f820b71019140a1e0a421a4101438058e3902058900b140a1e0a421a4104e4814a41041033b8d20824a40252033a8135c0b3c38a1033b8d2080cec0be20f510103809ac1a01033b85d08690405020d810f14826040d420e29031486a8405761c510128879043742026b0d2080cec0025034f8100828a4399101c7810082d0418020cb10159c063c0001027b813d80acc11a201c7002182e240052034f0d2087824050e0f5106808098c04d7026b018140a1e1742028106c0826040e12028681a7c08a4069e00c9035081fc40515033b8f64870a4371101c780e382e2403a2033a81abc1e843aa1033b85d081484348205e1019d8061e1a020f5106c48061c0b121c810104822041302048103e483204069e028081a9c790439a1018780518061c069f1ac901a74061e174205210140836041902098102408308411020187021040cee1112033a81a7c7824185100a385d0814840f920df104c080e041b02020905c08028c0501033b80988098c04a21b310f208304419620331011d83d24031200af019d80d2e174209f1021481a4410420df1009bc0e04170100af829086904105205890e408082413020f0903e4802bc361101c780148071a065f02c9019740cfe03021bc88151c0b2416921d0901a3c09cc062101c78f048071c1a02013101288790438020c010dd080d1c0546034305a84071e111201c7019f804c404c60136817fc0b0416820689012d8790413c207910590809041182004100e083b0419821eb10fe4873043cc206b1045880bfa038f0ba10d2083f2401a20131013180944366202cf0f208304416a20cb10198808ec1e92025701a481f241be21bc904c080e0403021c0905e480f2403fe01c7034040d0e3b92034281a3c3d2406870257006481a840fe20286819fc3d2406750313816480c4a067705210f048095c019206a1019bc37240fe21b09058480c2206671ac9014040cbe04020b4105a480c443a121ad102e480cae0002) (ReplayFast.packedGroup 6 0xe7020083e840be20681001180a043d021d810e9082604070203cb04ac82844179201590f2c8047c3d320e5882ddc0b04168205bb0dd04179e1682069905b881f040bc6055b8dd081ac43c820e0106f483ac40bd2055b00584178e040205210d2080b0416821cc1014c8039c09420d2101e587a0415320981005883024196204710e4c87904182207a101eb807be18e21c810fa4807ba01cf070105408038c01ce022082efc39a415d205db832c826a20b9f1e8102b3c26041421014b8d2c81a8414b21e9900a540dfe1a42037f012c4174e0ba6056702e7871620baf1a710338873020ba70c5902e7c6b04099e059b8fc88107a0acf059702b38166c012e04590097c066c374206b10e08879041c020c11012881804082200db01c94025e358203bb0f2083944054205a9016887344012d03bb816080eec168105c785d086c041b020859050880a0404c21ac9002c83fa43f3104cf816083e6401b60c0106348133c0ba1059b83cc8166c03a205c68267c79040b420e610590835c41ba204cf020c804ba0b97051b0f404170e06660b9082e3c280417420201062887d243b3205b70f208700418021ba10658810040002028f02f880cec0b8e05bf82df83e8437320681001180f24050201810d648170a0b8f02c101cc873040d520157813880cc418221b310098416de17420de9037482c840b6e027103e0817a4053205bf0ff48167c0286011f0508826043d02015682e1c6f24172105bf85d081c04150200e30110826043d0207c9069082e640b4d05b7816081c04360206a902f486ba407320a9902db416ee3c8203bb837482c8404e206a902c7416ce0b9205a282cdc166c0b660b210f208300401b603ba82dbc16bc15020fa103408162e3d021d8104c080e0414220bc902c5416be0b5e1b0082d9c0b04168201d101eb816ae3c820cb1020d82dc40f8200b10e6082a64053207010d80876640b560a8102d7c088438420981024083d840ec2058a82d5c36643fd2059f008f82844130207c902d3c7824172105a381cf80c420b3f0ba10db08050c179203810ec08055e0d020d210fd08055a0b371ba10358879041c02025103008036c01e105978160869c40ce21cc10dd081ac438221e4107008304404a2060102088036c0b27046f02094163e00d21ae882b3c159c3531058b808f8161e04c20fe90db04159e0ace05838ef081ac40b420e0106b88166404d20a7104cc8025e08320cd10fc8814ea0acf1f9102b34090e0e02020904408090c130204810f40870840d020d2107d08025a0aff01d10fa4815fc16421e410e008300408dd057f81d3804c20af7019901304039e13021d210073415de16c205738f4c82a020adf1fe90db0415ae358201c10590879041ca202a102d480b4439a204190668814ea0acf1a4107a48066c1d321ec900e880eec07b6055e82b1c14dc1501055f816082d041962041b034c86b0416e207c10d4c802c43982055b854c80a6407961d2102508038a07971a410d80834843d02098106048284439320c9901304121e05820b4101388121c0d521d690e6080dbc19d202690e34816841cc20469043480f2c0161055785a0825a401620b7101bd4154e097e04990f40826043551054f84c080e0414220bc9009f4152e06c601d100784151e11320098829dc28040a7602c082a1c0c440b921ad1028f414fe0582028b013881aa435d1053b8d6087c6409a20f190fe8826a20a6f0fa10340414ce168202d10e68832c419a200b105b8839a20a5f071902e0414ae134205a10d8c817020a4f0f690fb44148e1012012b858c826040d4203190e8c804aa0a3f043705904146e13020808828bc34643921051382e4802c20a1f00010285c6b44062105078eb8814643c31050382908246402321c808121c2e840412088104c0812043d020c810121413fe168203ff0590413ee01b60310827bc3b24062104eb8ee0813aa09e70e510150810643c3104ef82498082209d71a7100204139e058205c907d4838640f5104db810c8036c09b601c08271c1864362104df8f208286209b701830600405ae02d60310826bc0fbc09a703110d6880caa099f02c1010c8036c04e201c1030081aa41c0206b10e604038e0e020107054081a0401c602208265c7064183104c785a08394405420cb1020c802c43ae21f208261c75c4016104bf83408348409420106825dc12a436c104af864081604090201810257412de3c52081903508006209670d810640816041302048100c083d84095f0761074081c0436020143008f87fa41fd20b610255c2a04094f001101304128e174207010d8081fa437d20be9044883d841792098101c0836043b020243812180a02093f0981024087a0419021c2103408126e050206e105404125e04420a808249c26041ec1048f835080fa209171a410428833c43bd103ef85a08338416221e410730832c402c203ee8235c11ac3e92048702e480cae04020b4104b4803a406550487810080b0401d200010600831a43c8205a106f482c8404d202710354875a40bd20ea905744120e05821cd10dd080ecc15d1047f84f4807a43dd1047b8100803a43ad20001077482ba208d7020105a082dc412d200e90058811c418220c710221410ce058206710d388730437421de10358879040b420e01067082c8404d20eb1023b82dc40865047785a0809c40ad200b102e4875a408ed04538160800c408a6046b0338869c439821ba10358870443c820e010608809440c0204110237411de062208e90574411ae348201f1062887e443e921d51042880e5c348202c10f648115c07561e41012881ba4164202710354873041d52046b0758811c41c020c110239c780418e2046f8147804c208d7020105a08117c35d200b102e480bcc08cf00010634817440b420e61013486ea408c70cd105744117e00d20b408229c6904358207c105b88754410a20452822bc0224070504538500869041da2044b00f8809ec18a21f4900e38790404a20453022dc116c1d620e010f008115c0801045b8d2080cec0016))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e41053c809e40dc71eb907d441b7e0a421a4105a0825a4065600b10e44832c439021e410148823e4164200f9001b813843ef106d380748080400021ad104b4819e404020b41036981b6e0db600b10658811a43c8205a1012882c8407c20f79002081de402d21b790244871420db70b7100e082c843c8204e9013c83ea4137206d78fa487da20da70b41026081b3e0d861e41053c832c404f21eb90365c02c40d8f0b7107d441b0e16f21c1901bc875e402f20d790ddc815e20d7f1e890248824e40d770c2103088260403020a11010881ade023e0910834fc30040d3e066a8359c25a40d65066b85a08300418e21e41060882c8408e2066a8359c08040d66042f85b88172403820b2104d08078402c206790074879040b420e010730830043d420a79013c825e41b421fb1063c821e43f720661000086ee43f521e6107d4810bc1f721eb900bc87ce4397204890d9c80f8c10821b688217c7ae4085e1f388359c2d0401620cb10f2080944164201778020805a4026103eb85a0827843dc21e410700832c403c201c1002082dc407d506ab810080b0402fe01bf034b801fc164201e10f2083804180204e90e68809e43dc206ab0e6081f0402ee06af80748000202ef02c10d68825a40ce61fa907d4879e402ed06ab85008080401d200010d68825a40ce60b710fd48149c08020e79012041a9e0b9206928351c6e840cde069f8f20815a4022d0697834b81a4e12d20672834bc2804040202c105a08756416e205c9033780704164209a100f0805840cf200e90f20816841c020e610600813a434f20e510438816a439a20a79013c871e416620da10fd8831e403220479043c8712400f21fb90330800043f520fa90293810040d2e068f8ee0875a439820e19057441a5e040202c1034b83ee40cf61ec103dc8139c1c321bb901d8802e409120ae90328879a41d72068e833dc0b0439821eb904d4806e41c7202e903d48798401720677061c832e43e7208b9019c41a5e1402069705dc80ee43b721ce9016081e041b7205b90e6087ae43ed209b9033d41a5e05820697034980b04398201b9033d87ae20d2f02c1034b81a6e398201b9019c81ce405c21eb8834bc0b040d270e190574873a41d7207808347c28040d0e068b835c8312413d20e49023086ae20d0f0647034182ae41e7106838f3086ce405721cb8833dc08043cc20677065c80ce4097208b9033d819fe01720489061c87ce20cf703f3079c419de0e721b39059c80ce20a4f0a010e9c8149c0f5104d381888172409a5067385a0819bc0162007f00c1832c20cdf0b410dd081ac43c820e01059083ac40cd7005b00e04199e1682043303318179e033606b1070083ac40bcd0663830d8176a0cbf0ba10290834e40a720939009c4196e0e020c2105c082604070202210ec082a0409420d20832bc15c41a410653829086c0415b204230f1c418fe14021dd1071c818fa0c9f07010f408153c13021fe9024b4192e0c720a808323c28e436d10597838080824110207d904c08120403020f610e1086f640b2d0643850086904131202390e1c877440c7f02e90f7487da400920c38831dc0b04398205e90dd0879041bd1063785c88690413a21e9905b08224434c20991021c818ba0c6708390130418be3d3200388315c06640c4f0f6105b040b8e0d0202e30fec40ece03320b608243c26040dc21e810340411ae044205af04c0869841ec21b6082edc0b041682096902ed811ac09ae00b107ec832c408d204710243879040b420c110590809a418e20271035480ecc08f5046b82e4811ac090d06238d80808240fb2098100c083d8437b2057b05ec4153e3d02054f0ec04077e014e02588013c7524084104a3838086c040fd204a301ec822443a420bc9001383482090f048705908790403bd061f8e448720207df02c1067082c4407de1e4107308172402c202710354875a40905061b85b8810ac3c82032b030bc7d2407ad05e782018176a0b2f0a8102b7c047c0add05db8dd0877840d621e4102d08380416421dd902cc809a40c020eb101388280405820b4102b4802c406f6047b07548176a0ba7066902e98165c03a205e681c7c6b44071d05e7829086c0406fe05e706ec8176413b201d90f6c817cc06670ed90ecc8008e1742061300738696437320fa103408008c119203c90350806040fe21bc9036882e441ea203328309c12843fd20d990690820643d02053f84c08216206ff05210d8081b6435b20ad902f9817fe05b205ff00738128406fd05ff8d2c83e840d0202e30e804179e0bce05fe820fc7fa4150105ff82ff8107c07761e410e008300437420cb1014782d0402621e510d988168418221cd90198809c400d2053e8239c2e840f920cd907b082e443ec204af0d6481364050105f381cb8066a0bff069905b881f040bfe05f300cd417fe05820b41074c817cc3982029902ff802c419620eb10238879041c020c110128811cc07ad05ff854c817fc3c82060b020b8183e3e9201c68305c1c040b460b590303816bc15020d9902d34181e0e021b0103e4837c413020381011082844179205fb05404180e088e020082ffc1c0436020ce101eb8003e3e9208d9062880c4402120b590007817c43c1205f705408051c172207c906f88260407020a1105e4817ee04c2011f006c86d82028f0ba1038087d641eb2014682fbc2e8434821b01011081d6438420e8104c081a840902018103e486a840ec2058105c88098405020c9905cc872620be702010dd081ac43c820e010128818041d62044700784179e0f3205e682f1c3d443c621b5903684179e040205210d2080b040e020b4102f3816ec07761e410e008300405a21cd10658833440bc605ef80588172409060e69014c81aa43e9200e7013880004094201610304834841cc21c810f4087604162207a104c080e040a860c09050882f2416b21c99008f80d6436c105e3816081c0416821b010eac82a640bd61ec1014c8178c0b9f00e706ac815641a4205cf0130417ae14020ba1016086c0407221cc1021d80e6418a2) (ReplayFast.packedGroup 6 0xcb100b081c8a0f070a01010081e0c0e7700c50fa283d140ede043303bdc2c840ce61e4105b88172439a20e6883c1c1e0c0ef6073b03ab824840c42078a83abc1d5c0e8a1b4503c541cee168a0a2103ab41dee068a008103ab41e2e040205210d2082d040f16074f8442875141a8a01210710831140e9e050103bd805841cc20661038d803040d821ae10e70812443d1207e106f081aec1d1204a902c4827240e76091083a7c69040582070103c981a5c0e9e0f490d38819c439821ba10ef0879040b4207910590835c40e3602710d608328410a2079703cd834840d0200ab0250805bc01be0a8083a7c0104164209a100b0879040b420e610dd0811e40cc2071b0d2081c0400e6079703cd8033c3d32049100cc8158c35c205af07f48298405c20a810db0873841ec20de102a2825140e9d079b8290869041a92058904e4834840d021c8100b78165a0f2f1e810ec08193c130203810f4c828441792013a83c9c1c041b020c8102c0826040902018107b081d841d02011f001781b8e36c203b305b0803640ae5078b850082d040ede0b2104d08078402c203310f20816841c020e610608869e43d421ba1053c832c404f20b31063c811e410f21ee1003c819843662078b03ab802c408660145032286914048a0b7102e4831140dc60445034b81604096601810740800ba0f1f06bb074441e2e140202010d2082d040eae00b10219805143c8a0e45032286914148a02450e2282dc40b920c450371811140ac6078b0098803c4170a06850fc881e04108a048b0022836e40f0e0c3901b3869841f6204050fc281f841bc20571048887dc40a360f6081b3c0d9c1f51078b87b883ea40582013105c281a140f020db90e6087ae405c2073907c280ce20ac71a41016081c04360207850f4c8066404c20a1103b08260409021e8107b087084005e0a8101cc87fa439821b610dc280ce43a221e71034041b8e058201310342803c43f220b8503c0836e4398206e304608090415821d31020286ce43cc106e387b881b040dc5075b8d4283814070a1d8506c281614130a07568039c14843482002f0039870840b1209c9024082204390100cf839b8033c0eb50787838086c040ebe002f03c3826041422011f013083fa40a9e059f02b141e1e0e021e8107b081a0411220fa1020f400be005e070083afc6c0404421c2104c0812041ec20761008f81d7c04c104978380830840e6e09810d4086e04092d078380c2878843d0a075683bfc020414420501038d8047c018206c10d7087384092207e1048841dee0082076f07c0814020eef0a01059080cc43c820c110e0086cc40ee704010628803c20edf0041003b810ca0ed708d90e2841d9e0966069683b1c3a1406e20b0483afc3fa41221075b85d0812cc0e6e019683abc1d5c0e3e06c283abc69c40ea701670361401ee00f604be83a7c146c3ee1074b834286da20e8f1a41032086a120e871dd10f3041cfe16c2073b8277872020e6f0c2103088260403020a110108804ea0e6707c907b086f641722011f054286d820ccf02850e428199a0e5f00cb059041cae000a0c8480f3c079c134107278383873a20e3f02c1067082c443c820e610dd0805840e3d0723802d809c20e3f1cc103e0809c20e37020105a081214110a1e60838bc26041fd20a11013041c4e010a1f410381829a43cc1070f824c872620e170701011087c1415020d99078241c1e1c021fb88381c1c14360a0b04837fc1244122106ab8182836c20dcf1d050fcc41b0e140202c1026982d640da60f490333834143bf20df905fc817e413f201f90f7c814141df20905008281be43c0a1af9057c81bec1f7206c30365c2d041ee20689071c817a41bd21e41053c832c404f21eb904b483f640d9506c38100825a401d20fd9036182dc40dee00010fd481b9c06f71e41027487a840b521cd1053c809e406f506c385a0802c419621e410373c27841bd2084902f441bee0df60e04837bc300418d21e4102d082c840b3202690138826a43ad20ae8804dc181401e106fb8d20819040df50477850282d840807048f0df840ece36020d8106408260409020f6103b080984023e03b2823dc0814033d06fb85a0812cc0df60f810e02873a4180a1fb90f2083804180204e902d487344196201e104d4825a40162055705b8811ec04e106fb8e7c81a5c0cf20b41037d8100c08ee1d5905b88172401d2009b0202814640ded009b81008798401361e410600813a43d4205a90e68829e404f2000101bdc0dec1f52048901b3c7ce43d71009b85bc87064100a0b210ebc805e404e21bb90e5c8210436710477823b807a434820b4104b4803a401620cb10234879040b420b790e0c875e41ae203e107bc805e43772009b03bc872e41ff20005027c8214419f2029f03f08153a08ef1e61019587744176206f68201c2d040f2204b10330879041c020e610e68832c43f7201610e748100c08ed06fb87b8827a412d200e907ec81bec16e20367027c80b840dce06c281b3c69043d12049101b3821043ef20cf10398813840d0200f903558232206cf02710590826843c8205a10150809e41b42009b07d4876840b621f7902458153c06cd06fb8d2082d0401620cb10234879040b4206c306b880f841ef202e1004d81de409f20ff90dbc87a2410a21ff9049c82e040cb603810030876040d0106f7867c83fe40ddf07e102a78195e34820851032b41a5e174207f90dfc80a020d6703e90355c1a840a2106d3850080b040d4603eb034f81b4c0d561df906fc82fe40bf206f90d7c82be40d6506d385a0826241ee209e90369805fc037e0697003f81b040d120b2100f0879041c0204e90e68829e419620279003c87ee40dde03f68379c00cc39d106ef85008080416e205c907d4819e401d2000102938100439d21eb90375c0fe41b7200328369c280405821df906fc817e413f201f90f7c83be40df21af9057c81b4c0dbf0fb90344838e41c9202f90e7c833e409f204910ee481f8411220f6101f4826040d420209028881b7c16e205c900e082c840dcf)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ac90278420ae0a421a41054882514012207df831187202101f0ba10290869040e021b01040783d8407d20981035080824081208090110828443aca05110e408047c10720619013087dc43622019907d287e943d220a810140835940aca01f384b2803e20fff02090e4041fde14020ba10100876640fee06c503ff807140d12067900f986b140fbe004107a4812cc104600010600831a40c021e4102d08380404a203e10f00820bc080205f1041580a021017080b024981c2a105f0e850794879921057082b050041dce14020ba103b980a0410570649040bc1f0c080107738500817c40ee50777850082e84394201650f3280a041e5205f102004202e0e0208910db0806643d32011f02d787464150206a106cc8202a10471ad10ee880ba4058a1ea10f208286407a21c19040281e44104507df85908268403c201610f20816841c020e610600836843f620c790e248198400a61ad10411407ce34820e6503f080d8403e60f49002082c843c821a7903ef407ce174204b300f98722435a20ed1040981a6404e20b210f20816a439a2077701408192413521f4903d4407ce1742020103808000418021e4105bc8286416420271034c8203c1ec203e900f9826040d420221040b86fc41f4a1fa5054080a043d3201a5033283b44165101f3838080e4413a21c05040783d8434ca0bc904c08120407020221040b877c41be20fa505408069403e5082781b08204a10470a010ee880ba43cc202c501f0829940b420e0101328719418ca06510fb4831243a72040103cd8119436d20682840fc7744103702e901624205e17420809040187dc410ca1ff90e8283124050205f1003241dde0be207768409c2e840a420701040783d8407d2098103508082404421bf10e408204c1f4a1fa5054080a043d3201a5068c82ca2102708030385823e4092201a505944203e0e0208910db0806643d32011f02d787464150206a106cc83e94101707a5078241f7e1402004100f0838043dc208c1056086e940eed06ef835080e0416320ba503774200e081208090377c7a44074907ff83cc877240ffe04b30d6281d6c0ddd07f78d60809c416421e410600813a40b521cd1002986b440f7d075b85d087c240112028083ffc1ffc0bd20041059087904180204e90d3c87a840b521cd1002986b440f7e063e83ffc37a43b4a1e4107008300409d21a790f508078400a602710d6886b040c7d07fb810082d041b820969033c803a40ff607ff061286a140e8e075b03fb41ffe348207ff0401819040fbd080783e580c420fbf075b03ef4200e070a1d8506c2826140f7507ff86d282d1414420a2503dd41fee0b4a0345004087c041b8a07ba83fbc1f7c00d700250fe283f140f8a1bc505e280f143b8a09a50f2481f5c00d507f385d0830841702065b04c080e04034a0d810ec0837c4172206810d6481b84050107eb8f408760413020381010482e040fc602af0e4041efe35820bb1005c8149c135207a88035c14840e7e0f49001d8010404421c2105908260409021e41061082204180207e30029820843912006a83efc1f7c0f7e07eb03f7c79240a8107eb83c1879240fcf02850f92872140d850353813880d4c15d106e386c0832041302048106108220402f607e3829080c3c3481072385a086e840d621e41070082c841d62072283edc7e443c3107bf83df824841c42062103ed815020f7f07bf03f181b8c3d4a1b45071281eea0fc70ea503a2878940f7507df8352806143c42092503dd41f6e0dc6077f86a2804840efe07d78155816040f5e057683bfc1cfc1e92003b0ee48010404421c2100b08260409020e6107b081d840cc2077e83e9c124435c106e38371806ac0f9e07d30322874940f7507d383c181cfc028a0525036141f3e1e92004105908078402c21e4107008398419621fb9058881f2c39d203108369c7c94390a06d283e5c144c168101ab850080804054a1ca50d52803143e8a0aa5039f83d240ef7077b0020417ee360202110dec817ea0aef1a4102bb81c020dc70a01010081b8c035602a50e5283294050a04a50452804c40f8f02510f2086e84033603628371c1c04028a06450e4280aac1b020c8102c0826040902018107b081d841d02011f001d81b8a0f8700a50098406ae14021a41016081c040f0606c30d9282c943a4a05250f92806ac05560f4902bbc36040b0203b300a18260403020a61006c83d841d02057683dfc1c941e4a1a4503ddc1e0c0d8507b780a281914390a07b3815581604096607af80c083a040075078383ab82d020eb70a01016081d6c0f0600cf839286c94164a03250e92834940a4a09250092878941c4a1f01031282894044a01ab07a483e04019e090080d5c080416820041034f82c8400021e410d68805be39a20cb1002d82ba20f0702c105a081e0c384a0c250212820943a8200250fe283f140f8a1bc505e280f143b8a0dc502e28311402de056f87a483e04038a00cf83c981a5c0e7f1a41038081cfc0b1200210067810843d3201990610818440b5e098100c082a041422021102b741cfe0a421a41038081cfc3d32019902cb816bc39020a8104e487f043fd201ab041041cfe0a421a410067812a41392073e80b7c080400820b2104d08078402c203310f20816841c020e61060887004138a0c010274869e41ca202a10f508734418f21ee1003c81984366200010d68805bc0f4601c503d5c1e4c0d2d07a3850081e8c080207a707b881b04190a06d680b7c280402de01c503d1810040f4e06c1006086b14158a0de103f081afa0f4f0241046081e6c3cc21dd105d882b020f471ec50e9c800cc1d720d2883cdc24241d8a1b3880b7c1e6402de1ac105d8802e40a4e079b03cfc7da43c320ac506428106401bf02e10da88798202df0a01036281e2c358a1dd103cd802ae158a02e1000280b14398a0c3883cdc7a2409220497049c87fe408de1f6883c5c69041bc207e101b0815c43ee20809058c826040d421e8103ac800bc0cad078385a081e0c198a04c5046281b0c0eaf0ce10588879041cc2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce100ab82c420e67020903ec8165c13020181044a81cca11c700950f4483c54158908df8e4080824110207d904c08120403020f610e1086f6411b7011f05b087a64033208d2846bc1c0418420611039b8260403021e9900cc8088411a705fb05404233e009204008465c7c541e2a06b900bc4231e3c821c008461c1c043f820821061081844092e098100c087a64033202210540800bc0bf508b3864080a020e570a0101dc87d021007071503918200c0e5608b2845fc300411771e41045bc0944164200f1046c80702116700e900b4822be00a60233060041cae35a2072a8445c220409020c810e1081a5c005e02428395c05a43ad20a010fa4804c404a21e4104e2813a434f21ea10e6887da41a520e6907b486b041872072a8401c200c38021e010f208380404a206010074805a400a61f490e284200e14020201040186c5435a2089b0fa4809443ca209310124879040b420e010730813a418f21ee1033087da4048208c10f3087314111508ab805f800ea114f1e710451c7a24092200f9058a81444130206a106c08344405560820844fc7da43c8204e88401c03a400a60c010f20809441135012b8d2087dc402560802844dc280401e207c301014225e358a078f8f44812440f1d0893800280b141d0a031483c7c37840fc2078e8447c7a2409220793024b81a5c1041088b83cd81002110f08430e40421ee040208830f308345400a60c010f2081ba41642087a8441c74540cc2087f82d08398439b20161043dc6ba400810877868a87982029f0ed103f0812cc1025087387208145437c908238f2082c8403821ac103cb818ac107e06c481f1c2454367102278e62810020ccf081506244055e3c820e6106008092400a60d69009841efe14021ad10fa4803c404a209310f208380409d21a7902d4873443dc21f69046080ba4398a07bf056040bae0a2202eb074441c8e03a207f68403c7904180107e783af800ea0da708210210804440f9701a1014041f6e1ef2077882ebc175c058107f78500808040ff607f70397804543c2a0145070a879140c2a0a15010a81914030a07450d2286d14068a0b4503ed81f2c1e92004100b382c8403c21e4107008239419621c49036981a241c920445060a87724005e049103f381d7c1f720a99040341b4e382a0fb90369877240e4507db8d20826243d9207238222825a40e46019b03ed41f2e168207cb0344838e41c9204450fc28305402ae096903c180c4411ca062b03cb815dc0b9206730058810cc0cce0cb103ad87904107e0b2101138011202af1a4105ac83ee4390a062b03cb815dc0eb6029f041f833c4008a08450d6081a1402ad07cb83ed810cc0f961c8480ebc075c389107cb84b481c8c033608e5031581e5c088a057703ad820fc008a1ac1013882c8406621e410608832c4366207cb01f141f6e008201e1070087124189103e38fc880f8c38a1072f807481cba10d704150e64838e41029063781048165c130201a503e486ca4002a0f61031b41cbe140202c105a081cbc10d603538d9282c94064a012504008211c09a6096907ec80d4c16e2032b0058811a40b4202690425c7d241a51086b803b821ac198a08c504254215e1c7208568435c08041682086b049081214110a1fe50ea283f941a8a01210f10838840c420081051081f940fb6050103448054c01d6082283edc1e640fa60e390f308208c10df06610f208398434f21ea1053c8058404e21ac103e081de4058a00050794830e20fa71a410e7081f4c10de1ba10f2082c8404e206990d6082394194204b304288213a0fa70f4900178010404421c2100b08260409020e6107b081d840cc208e503f08047c0e360911072481f4a10df086f065086b0404e20b210f2080a840fb5086f8d20821440ae2086f02a083ee410e6027104d0805840b420e6106d0819840e360e490d70823940f2e00e50f388053a10e702c103e08730434e204eb0dc28059c03c20311070086d9400f21be48437c23940f2e04b303ad8195a10d7084b0433c2804040202c10652803143e8a0be5033c825a410c61e4101f28779416421db9002081dbc1bca05e48431c2d0439a20cb1005882dc40b920e688397c280404021a4104c481cbc0ef702a50e52803143e8a0f4504f281dec3d9208a483bdc25a40e46019b03bd41cbe3482072f042d8208c3c821ba1003b8212c10bf08c50e708054c03ca05008321c7b240c85085b8d20808e43dc9085785008080405820df902fc823140dca00010ee880ba43e71072f85008080434821ec90e1481cbc1dca08c50372813e4104606c303a1c790435ca0783060083044060a0001057281d0a0e5f072f036bc280405820b410d9282c94024a080104238134c12d20fd901a982dc4065600b10ee880ba408d205a10eec81b5a10a71e41000141cbe10461e410dd081cbc020205010425c1b0c108f096903c141cbe0e5e0153838d8066c02a5072f814981cba10470791067081c6c0e5f0077036141fde140202010d2080b04168202e50e128309439ca0425041280d043a8200250fe283f140f8a1bc505e280f143b8a0dc506728171409ca07f704c487b243852023900e282b14358a072f00748208c00020c010634818043c8205a107008706407c21e0104178100405720ec50e5c41fde348207f707dc8211c0082027107a483e040d321ac100e281b1410a208e502598213c358a0e3900748212a109f1a4101b0815c41742079703f08195c01ca07890140874143eca1f710e4c83d94090207648425c212c06220ce10f208300409d21a790f50818fc00a5084b85008080435a21b650000830040c021e410700828641c821e0103a48732416ca0f2901b281002108f0b2100b0879041cc200e9060082c440a16005283fbc269401d207f68421c69040fc20091030c87dc2107f0ba10d2081c0410a206810690812843a42049a8315c6904044205af04c0869840c55072f8d60815441aa202710397800121077082f0200420de372202808419c148404121c09040482164390206190fb887e641b32) (ReplayFast.packedGroup 6 0x9e70eac801a4172a01c7002083a54024d09e7810082d04016202730764831541a2a012700e04274e058209d305a04278e00d2004084efc280405820b4107aa86c940eaa1be50daa801e40b420e010e6c8078413b7058f00204275e058200db026d830040c021e41070082784164206b10120801041d821cc106608230213a709e1037482c84008200690d7483b04048109c783808271c360109cf85aa8764213970ee900004271e0fd2035502c84270e34821a990e7887552137f05c10f2081c62052f0251007580a5a137706e90d74426de0216003a84d9c1c043602039103f486fa41aaa09af82aa82242045f0ba10210819941d1103d7801083a2207b709550348426ae38120c0901a887262032f0ba103eb8237c0076022107408260403020c2102c08065a013702c1076080f04048209430f2082782134f0a01016082d0400d209a70efc80554048200b1049f82782134f09a70460827843dc21e4107008300412620201004d824ee132e0000804dc026c040109a785008080405820b410660872c4134e024104f0834c43c8205a10600869e41ca202d10e68832c41b421cd9005883394127600530ee883a540c0a0ac10fe8826aa12770201007482ea412761ae884d3c2804040202c107608269c07b603d70000803a41752022f0f2087004080209090d74873640b421e5104cd40f5e180206010f208380404a21e01046740f6e04021dd1030282b0407b61a7884d3c280404021fd100248269c1d2a03d70f2080b4439a209ab8694875a419a109a783b180f6c0ca909a3850081004380202650f208168414321e5504bf4263e14020c010634818043c8205a10700828643caa0e550f0081d8c080206b904bf4092e0582024b05a041c0e1c0206b080ebc1d2403ae031084cfc094413271e410e68834a212d70a01016082c84134201e100b080cc43c8205a107008398418221c0104e28300434f20e5104388195405a21cd10dd0832c40f2a0b310fd8814c4363208790e2487b8400f21fb9058886cc4048208c1003b877e412d6098784c38264c12f608ce84c9c280404020b41022a8264c133e072b052287e5434aa00b103818263c12b5072b87ec82804040202c105a0802c404b601c700848295412d21d0905d8877440c0a0cd101d88232c0e561ec1056087f441a51072b8160873040e560f1903c0873a2119f08cf05004267e14020fc50467c04c401e20bb904674266e132e020084c9c080406220e9503818264c1f8a005304cbc2ea402610993850080804168201c7052287e5412b600b104c7c28c412d2098b8d34804c2130f0a0101008329402610983850880fa40d6d097f8624809541029096b85008080416821c550eac8315411621fa9028c810140622096b04bbc25ec12de097381608194412e61cc1078c808c401ae097684bdc280404020e150f22831240709097781008000412ce0a290333425ce14020201016087b0410aa0ac1012287f44398a0001001982d2414520c490e74425ae1402020101608115412d609638e6082b0410aa0055012287f440066096284b5c2804040202c10f6083c640462096b04b7c03143e8a086280c5c108403161d490140425ae04020651006b8259c3f2a0957033481c5412d60ae8806bc28040402074103c086ee4077204010da0838541c8a0b85006b83c543e81096b8eb481c8a12cf020104b1c000416921ce884afc2804040202c10efc8730437421de103588704401d21e4102d083804182209e1040281e443bb206010208823043cc2000103cd8100400921cc50fb44256e140202c10590807843c820e010dd087b8439821df901204255e380a05c084a9c7fa41f29094f84d080584066205a10730830440f2a06610d988798402620a690dca869a2129702c105a0873040782004100b0839840cc2094785ca87982128702c105a086e84196200b1038d8054c09620ec1070087b84048100ef8160803bc121d093f8f20832c2127702410d2887b840ca20e010e38807840381093786f0824aa1267039503884232e140209790fd88232a125f0a410da887c52007f05c10d8c876540a5605a10730801041a620d95001f86ba212571a410254816540fc6020904ca82204130206a1024083d84163201950493c1f8436220911024887a4212471e95054041e9e04020ce104878046e1d2a03108457c22bc0e7e0f490489800ec005e09a500e2870140235090f84f081e440dd20b2101208798400821fc90d744046e122e0c210688826040d420d81034a808241552040905088144402361e410e008271418021a790f5080b4439a20cd101008243c362a1ad1029580704358206c5048f86b140f4e091a848fc690406c208ea848dc7744058907a785008080409120d290f628100401e21e510498809240b420e010730831e43dc2066103d34243e14020521002981824390200210487823ac358a089306a881b1412361e65046080c541a620c310dd287b140b420c110298810c436820032848dc280417421b010e5083a14080205f1014086a5411520a95014a8725404c20199035d4046e13c21c19037482c84048200410f3886ba414821fc905628238c0f1e0491008d4245e174205210410810841fc21fc1001080684003d091385d08148404421c21074082604090201810610822040b02082102108008403420903848187202121f1a4107d881e84012206c50d6281544000908df85d0814840e020577046b8208408420fe10fe080a04114208de8485c1c041842061104c08060404420a1101088047c36c201b70483c081415010733841081084034207330481c2f84050101af86f081f84035d08ff864a82a020e670ba102908008403421c81039980a0211f708d90138413ce35821f910078809443c8204f2847bc125400a608f38600818043c820e0101288780404fd08ef80e086d941e81027f8500804c401e20c51013f422be0cd207150391803a402d2073f07a48200c1f6208af0ee886b1411d70de103f081e3c08420c2104c081024101208e78f4886c4202af))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e41012881c6402620ba90207c01a40b810ab3816082d0437420cb10e6083f0407821bc10058801e411620e010525400ae0cbe002b03404093e049e03d48439c0b041682004100e0813ac0ad2016b00d882f040162093f043942ade1e12062906ea81754186a01eb0020405ae05820b410e608092c37420ec900b54093e05820701046b8197c03d6004100e0813ac186a0569034c8093c086a0ab703ea83e841566098106048088439320a8100a880e64081d0ab384e8820d43652001507b0800d416c202a900cc810e2156f0ab7035082b1c044209810784818a4156501eb850080804164203310f208304438020c010d98807aa154f0aa700ea82b3c11ae065f055d82b0c13021fd5040480884158e06a106e487fc40a220dd507ea87f643daa0395017086f540ae20bd48569c0e543fb10acf83808235c0cbe0abb05618260410120221056381a840a2200e107ea87b5405c21bd505ea86c440c720a810565c696414b21e990fb042b1e0e0208c901f48039416c21b61031c815ca158707010d8087a04162a0f61007283f5416c21b61031c87b5403321e99054080b8438421bd50240820440ec20260855dc1c0409c207d507d087b5405c21bd505ea8202416320981035083d840eb209070db042aae155603d50f0482aec158601d505538275a1587070102528197c18420d1105c0826040d420381011086fc43b020df102c881a041a420b910eea8275415010abb855d8275c03aa00930252808840176065e855dc00ec3b92022100ea8260401821b29055fc7b54092205908555c2aac157e003b0ee48088403aa0981006082c543daa0491070842afe157e065f025282aea157f0c2104c08088401260abb855180752156f0dc90ff882ace1baa05d48557c1c04094a065f061082e0413020381042c808843b020681069083e841502063904ea83e52155708d7032f8129403aa0aa30553c03043daa0491070881acc16c10aa3814b828cc02ed0a9f816082d040ea6057f806d8136c180206010638879041c020c11059081ac408e20041011bc77040ad2023680fbc280405820b2100f0879041c021c010dd087b8400f208c100fb8730404620f19020080fe4006501e780208079c3b710a9b85008080403d700f1009881f0c1ad201ea84ebc2e84348202c10380819a4044a09d707a483e043fc20a51009782a6c1daa06d50d6a8249439821ba102bf8790405aa014906a481f8c04a2020904c0804c40c5208d10fec42a6e15360121029282b54153e0a8e84d5c18e413550a9f816a817ca153708db03f1815fa11b70209044081f641302048100c083d8438421bd9046d404be01021f010780804ba0aff0a8f02bf42a5e37420a938f2080942151f0ba102908690439aa0d39029c8190411ae0e8882bfc074414fe057f0545c69040c8207b3039f429fe040202c105a087884124a1e850e6086e840d621e41070081e44180a07190670818041d621ce90188829fc0b820a87800082e541d2a1e608541c290c14ed0007816087c94009e00070e604236e3482070103208236a14ff03bb053dc0424147d0a778d208190411bd057f82a087c941a8205f2805bc7264016e1d188521c29ac348109d7850080b0413ae00770521815fc13b71b25059281d5413b50a6b832081f5a13b709db0f208734414d6084b8d688212a14e70701001d82e4416c21b610f4c83d641501009f8fe08027a14b71a41078887f0414b50a6f8f20829aa13b70b41037482c8413b50a6b8e688299e1fb201c705b882ba214c7060300e04297e168200b10d74832c43c8206e8852dc32443921070f866a86a840e1d057f82bf8294e01b60a0f86008180418e21e4107008304416420a0e84ddc010403820201016082d0400d20ba902a5817041d821b1904dd8090214670b2100f0879041c021c010519415fe0afe1e4104f082c8414a60040852bc6c0414221d6503194294e0582072b01208252c1d82095a82bfc6e84052e057f00784293e03c2028a843bc080402c2052b07308198410ed0a4b8100812c409aa1e610523c34540b810a4385a0804943eaa07e500e881c6c0f2208830f208250a147f0b41005880804168208b10f30834540a5d0a3b8f2086e8419620236851bc3ac43822028a80fbc2c8403c21e410700870043dc2007900fb428ce3dc208cf81208233c1181072b81608278416420a2f84608330403810a2b84a58256c03a20b41051582c8403c21e4107008700405a209430f70833440fca024105178230212970b410eac87d5408be004105908268403c21e4102d08380418021a79043880b4439a21ba1065882cc43dc200790fdc8036c048208c104a5807a40e550a2f8500839e4080200490431428ae008201c102a582dc40135054b85a08220c12b61ae9038d806c40dd2093f0058426ee0b420d3080fbc090403ee08c084adc0b043982095b0dd0801043c8209ba80fbc280405820e79042a807dc080109d7810082d041b8209d702a58289e0a4a09250f8087c94144e1a40843fc235410fe0b10808dc2d043ab2011a8513c1904144707d7039f8287e00760a1b8e108244c0902088103f14152e1682054b0509c75643eaa0a13008dc08041682006905ca8010402c2051f0730819841622011b0f304285e37420cb101454284e3e6200db028f8180418e20e0106088283e0d62047101454152e13d6054b0505c3cc401b609bf06004152e168209f70f20833841642031100e083b2401620eb1070081ac411b2054a8503c2604365109f7810082d04196200b104f380c4411aa0b110d72816841cc20c110d8c8058415ca05c100e083454060d09eb810082d04090a0885006a8074413d61e6084ebc2d0413be029304e983cc413ae1f5504fb8170214071e41072081ba41642004100e086ba41f8209ff8db286f9213f71bc107a087f440772040084fbc0b0436321d9502d0839841a6209a106ca8090413e70041076086ba213a7020105a080c4413a609ef806a87d540e3609eb82e0874540b421b1884e9c0804168209d30093c79041962) (ReplayFast.packedGroup 6 0x41507b48205208ef0b4100e083b2401620cb10477c79041c8208ee80d9c6c0410120a1100d986c420057010b03b04196e174205210e6a87ed41a72053907da81ed4376a0bb501da876d41b6a05b504da806d43d6a065b018883b441d6a08e5001542b9e37820fc10020400ae00560e49034487b5403aa0ae700178088413021b2902488281215cf0ae70248811dc1c22011f02b382c5215cf1a410f08811de092204768015c00ac02710953838081cdc159f00b5064a8234a00570aa70744800ac151d0aa78d20805241a920aa68015c1c0418420d1104c081a8410b202210df8828140d6a0a810d5a814d20cb702c1067087c44162202c70f20838041cc21b350d3c86e8419621ee1003c8092402c2004100e08196c07820ac38561873020cb71a41016082d0401621d7100d8810d402d61cf1076083f0437820b35032d82ad402720e49034487b5403aa07310ee482b8a0cb70a01032d804e401e2002b0ee480754098206c1002482b0200571a410571800ac0e6201d5006087b520cb71a41072481a243daa01d50398877240cb509e786588279a12b70bc107a04148e0a461a40855bc021c05461e41050c839043992029b815a86f0215c71a4103808274404be1b35057180a6c188a0139071c839240d121bd50f6a8075419e204e107ea82c540a22098103508088414221cb50464832d407d2011f025a8039412c20545045a82a04192a0e58814dc69040cb60139014d8352419e20e8900ea81b0412161bd48015c12940cbe002b048581384156d065b8d208274408aa0e39072481a2437aa1ed500ea8138419e20fd5058a81444130206a10508872d411920cb501f48047c096a00e50db0822d412c10ae385718196c12b60acf07dc82cd412660ed1051d80bde05521e0901ea424ce36521bf104c081a84142203e904d5c047c15571b6105b087a6415750a3b816082d0403d609690020807043b8201690098828ec04a10acf8d20804e4159e0cf1014dc2a3c154f1a41025481654154d0aaf867082c443c820e610dd0832c402c2028a8207c080416820ba900b48103a12b702010d2080b9c166a095b067087c44162202930f20838041cc201d506008712404920cf10078804c4155e1cc903a4876c405350aaf8557804e212b71a4101888046c12b601390547812a41a920aaa84adc256c13561e4104f3426ae14021f35012882864164201310e6480d3c008201690232869a212b702010658811c4077e1e41060883ba414320c7101a78000212970ee900784196e16b202e7011482cd20c9f0465020040b9e156601eb043942b8e0e1e0b35057182d6411760ce10f88879041c021c0106008712405ce0189009c42b8e34820ae30164804e40c9e01d5055180a5c1466013100208070411a20c35032d873c4086a0aa10eb88252c0136095a832dc69040cb60e890254816541355065b8380830841a220611039b826040d4201810110828443fe20211008f8175436c21dd5020f4193e348207010678812940cbe002b0610818440e6e1dd504c0806040c9e02210508808441a420a81008f818e436c10ae38d2081c0415c601d50678822ec19c21f110588879041c020e610e00830043892024900b0804c4008208d1061a80b9c027204a5032f800ac18420d11039b87754130206a1032d87f543fe209328173c080405ce02f6845dc0c443a120b49045d809ca15c70293014b828cc01e20ad700e0426ae0e0209ab012f86cd40e1e0b35025280754154602970519804c4008201c10468830d415c60981042c808843a12054b014c82a041b3209528571c1c041c52062907b08175436c20b610eea87fa437120adf854082b6e016a05ae856bc23640621070f83a08021c062206790e8482d2404e61e410f9a809441c8201310de083cd434d10087867087c4416221e410700839843742007900b08021a13570701032f830841a220b8103088242c0e6e0981035080e0403021fd50604808843fe21d81010886d841356002b06908192e3baa064a84d5c26ac03a90a378e008780408221e4107008304416420a36817dc2d0405f6031084d5c1c0404be02970d9a828cc01e2013100208070402a208d1061a81a640e22039504d587262008f0b2100b0879041cc21d0905a480d1e162203468563c2b1c03aa00c1036087b5437aa0047032f81c3c3c6a003b011081d64130206a1058a82c6415ad070f839a81c3c026900478610834440e1f09810350820240a220ad78d88874d41c210aa78e0282a9c04be1b348127c1514150103db8f0480f6a04bf0a0101008098c04de023b065883ac408e21e4107008304404a21e0106388097a04df0a01010082c8406621e410608870041802026e8553c222415560b3505538093c07aa0ad704eb80754005e022103ac87084130206a10240830840c521b29000c80cd40ec2065f071a818d40e1e0b2101988790418221c01060086cc40725070f8d808010403820c35034c817543a02039503878011c03321d350130834d40a69004782c8824d414090ad785638075401821ed50248838440a2206a1009a834443c6a065e8563c00bc0442075904c081a8418420b15058c8197c1c6a063505ea83f54156f1bd5017087b52049f0669012782adc03aa00c1036087b5437aa049103f0838443622051b058a4093e154601d5055bc00bc04420981061082adc0c6a065e8553c2a9c049e0acf80ea8275c154603d48127c1c04049e08d7032f82b3c0f2e062b007282b1c0d4200e1056582aec15021b6104ea83d840a7e0f948559c0b0415661ec1056b8070415860bc106588011c1e810ad785008268403c2033102d08380418220531003c86cc4378201310e1a86d0215870b410020807040362043e8567c3e840faa0acf04c083d8436c20abb8380818ac083d0acf838086aa418120809042c8088417aa0a810dea87fa41f2a0a35011a812643932043506a8813ca15670a01055982c8403c203310f208380418221c01003c86cc437820f410078804c4386a0659020042ace04020b410020807041566)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a1070082714137508fb86008790404a20719067082c8401e20131047d80c420e1f02010d8a821ac06220ba90098809443ca209310f20816841c0209c50600826ea10d70201067087c4416221e41070083984138a1c490124804c43b62086a8209c280404020413046287814065e0ce10f8882c443c820e0107308271418021c490124803c40e1e1b150364821aa0e1f044301004104e0bae04130dd0870443c820c1101288338408220311033c809fc0e1d0a2b84a580c42156702c105a080b94384a03410ea083f14380a03928387c236407750afb8d2081c0411220adb005a832543a2205af05408151401c9039385518338416221e410730870041802024901c942a8e04020311055187904138a0c01013382ea402621e510498816841c0209bb82988712400f209ba8551c09440e320b210078804c411f7040f047d4274e3cc20b9502e042ade34821ec903c9409de0bae1ba10ef081ac409f61e4102d083804143203e50720879540c020eb1013b826ee14020201013386c5401d20a2901a7810541c7208150dd283da405cf1b4105b24099e04260200813bc080416820b49013b411ee08f60e9900e281404020208a50222873e412021f8102c9411ee3482047b0de282f141b8a1a8504a481d9a08f70a010100823d408f60a33815287294194a028501bbc0ddc0bad047b8257836140b0a0e0504c280e140b2608748257c6904129204af00c281d14068a07668257c12bc1a0a1ef9048281d9a095f00770257824843c4201250040815040d2e05d7064086e84090201a300a1879040ec21ae103c88047c0e3602e1023d87382095f04af04928164c0be904af834b8360413020f610257807c413ea04b28257c164c3c4a1f0102574164e0bae1ba10358870443c820e010608809440c02041102c94001e3fc20a5107c082694050a02f90e428001a167f07010d80807d43dea0c2503f486fa41dea0da505a2836d4020a0a21051281bd4167e0a33047a87b4403a20201013380bd41f0205d7027a86e840d621c110448879041c020c1107b080944143206010208826041b020697067a83ee409f602e702094099e0be602668173c04c415e609ca8519c074435ea0a33067a87b4405ce09bb03448099e04ce04f484ddc26ec04cf026703ad426ee09ea02ff0149826ea05cf02f507dc80b9c09ea02ff034482adc052609d28173c0b9c1c720e490e7a8224407d206a1028882a8c17d202c7018882bac3a120afa8173c2adc05cd0aa38d2081cc409c20af48519c11543da20a33013380aaa146702f50519813d40d2e026786c08260405b50a338d20828cc01821cf5044880fa40d420511012f82fa40e621e890708428ce052e0a33013382a8c0382070f055981f0414550b3f84c482cfa16a7074901a786d2400010b3f8d20819043d920cf5027a800a4138208f50149817cc05fe09bb814b826ea13a709d300fb821ca13770131051982a8c065e09ba8469c325401ea1a590fb040c5e0fc603168097c1694025d095384aa82f443ee9012f81a2804ba169f1a4105a781c02169701a303ad42cde17421a41038082d0c15b6011f0d30828440b5e09810f4082cda16870ba1038083d8416860bc88171c2e840a421a4107ba81dd436ea0b7501ba833c409c207310171409ee03a2027a8567c69040e0204a906a481f8c0412088104c0812043d020f610e1081a041a421b61032582d82169f0b4f025481f8c0412088103ec826040902018107b087084159d0b4f85a78047c169609530380830841ec2031705b0822040fb20c95005a8120403021c2104694068e190201a305a540f7e023e03de859dc7b64094a0ed88313c0754094a0b34856dc2d8415b608fe813dc1c0436020b010eba835d40602057504ba805d40062027b05a842d1e1742070105a38189c05b20b3b04c083604044208ff05e480e04167d0b3b85d087a041ec2068105b0823fc10c20a750740824e4030201a102c080a020c4f07e302cb80824192a09810313423fe11fe070081efc6c0436c20b6107f4802d404c1045384c082844023d027b80f8809ec12aa045301ef41b4e0e021b01036982cec3cea0e750255c244c096607330610818440e6e098100c0828440422011f0db083fa43fd204aa8399c1ccc17410b4f850881d8437b2098102408060418420c8103ec80c5a12a7098101048088412a6031785d081484084208210088819d4062d0b4b8380836040b02098100c083d841d020acf856782d820da71a75059dc69040e020b3b0e8882d1c0da60d8102c08260403020f610740823fa168f07010610818441302018101108084411ff1b6105b087fa411fd0b3b85d081c04167606d3061082e041687098101c080884167f1d81059b41b4e0da60ba0859dc1c041b02058104c08060418421e8107b083a04104206810030829d415021fe9044842cde0d02015f06904254e0c22018104a94118e05820b410f5883a840162063b07548109c04ea086902d08398438ea1c690231413ee374206b10f208380419c20601027d4109e05820d61021342cce058206a903b487682165f049505688694209bf04df0dd042cae15a201310498838043892034e8319c26540fb206a100c0831d437b206328593c260407020d810ec080a7a07871eb101e142c8e03120474858fc06243b090b1b81608730435d20d61013842c5e031203848589c0b0416820b13013887ac40d5200b10e6081464084d0b1385a0875c43a1200b08587c0804091200f08585c2ee4026104ff85a0875640ad204ff00204194e0ca61c588583c2c8402c20b038f2083984162202a2857dc0b0416820087018882bec05450aff862280d2410e90afb8f208390416421bc107a08070406420bc107648092a15ef0ab50ecc821d215e70a01010080a243b620401003a8105215df013102078010215d70a01010082d040ace1d59003480424008209a100f08147c0b420e010da4825e438920079020a86f0406ca006482b3c2804040204770590807843c820e0104e2809cc389200790d8a828a41e82) (ReplayFast.packedGroup 6 0x19b0dd08790404a208f5015f803140be5063f81c281a2412f5080b83438111213870afb067082c443c820e610e0083004049208f50237c11bc057d0687825981d6a15f70201057d811fc0d0e00010600831c43c820c110f9a8094407a20791038c82c8408e208f5015f804c4096609c28327c28040e921cc9003a8193a1387075b04e14016e012a0c4884e1c2e840582070105a080cbc081e062b013881a641ac2063b014c81da415020abb04e18016c3cc208b1070680cac07a605f10140805941015005b85a082e5400b509c387b8838e41c921c3903068124411220f6104c081c2c11e604f307d2811620d0f1c89076881a1c1385047f825981d6c055604748343c38e41c9208f505d08148405820701025981d6c3872060d03f0812441266062b044883d84130202090e40823e416521e09050680694041a02810540807ac02ca03990385818ec0d320b5b8354809c213870201025981d6c05560475047a8270c36920ee907ec80b4e057e07490169824c21387020105a080c44059209c3040b83ec43ba206050fd482ec4387202bf01df802c408b207e10d98801a410260c11034c82d6a102f0a010100879840f2206610f208398438020249015f804c409121a9104a38100213870a0105a0807a4172a09c3065883ac4077e1e41070086a4404a2052f0f008205a13870a01010086904168200b104e18122435220c89022c81a1c0262094702008700404ca1e4102d081c6416420c0d01f0809d4081e04270138818ec18720699020680a6408fe0abb0413870e20d0f0a01012887944126202490f20816841c020e610e008394410e21c7906d087ec418f21b19043c871240cc20401032881704189206b9005281a1a138702bf0128879443c8205a10600813a40b521cd10d8c8270a135707c906f88260407020a1105e4826aa15e701d1023d83e04134a028502a087c941a8202f90e4282bea016f1a410548802dc023d0afb847a817ca057f08f5007842b4e3e8208488587c26040d420a1101f480f7a16c708910fcc814fe0a7e0f60823dc69041682047b047a82d8c134a028502a087c9403e205f506a0827d405f21c85074c82c3c05920ab70f64818ac0f2e0ad3015f803c4077e02510f28809243c8205a107308300409d205a90e6886c640cc20b11002782bec15e61e6105ca8270e0aae05c08579c774417621bf50d4c81f8415e50afb87b8870341fb21f68815fc280404021a4105a080afc11a20afb04e18013c1dd204890d48832240c0a1a9904288251c08021c010132878043c8205a1070082de414320791038c82c843bb20c0d01f0809d41d620c490f3080194060a040f0058809c4084e040d034c818fc109e1bf484a3c28041682046500528312438920e0102588251c149509c38500830040c020c710f208380418220a190e0c81e4416421e0102388270c08ca020284e1c280417421a41016081c04189200750200817c40a1200a505dc80a043aaa016506788039409c20fa10f3a82a040732063b03548203404e20c190182828fa15f70a010d20838e437ea07e1057986a64191201710027818041c021e010200814243aaa0cf1057d42bce3482085102b880d8415e502bf850082e8404021a410098809443ca209310124879040b420e0107308700418020e510438871e41b421fb1063c86c6410f21c4903308013c09121a9106448181408021a990328817c410a2028100b2803943ce2068704f48392434a21e750270875520d0f0a0105a0831243cc202b901b282e54001a073902e081a0c108206868569c0804362a060904cd809443ca209310124879040b420e0107308271414f2027906d0871240cc20ad3015f83f64040202c10380828a41a2a01c7058183dc41c7204270dfa818ec3d7207e1014c81aa40ed20fa9041582a0437621d7102a28270c15e50b038500831243cc20075020282052057f0fd90084803a40a650ad385d48080215f71a410724838e43cea1bf50398813840fc20afb0072815c415a50b0f81008690405820b0f01cc835840ac21ec9015f86c5417420201038082d241da20ba90514803a411f601310ffa81e4c1266062b05b5824c415021e410700829643d3209c50e2482ca4069e04150332838e405020649040a40afe168202bf01288092436621e41073083044162203310188809c416cf0069013940afe01e20131015f83384118e0b66815fc080434820b41018883ba4009e0c010634831c43c8205a1060881e4416420d710238809c400d20169005880eec18aa0ff503fa812cc3cc21f21071c86a6437ea085101b0815c40fc20af28587c2c3c062602bf0581803c40262032f05b3c280404020ce10f88879041c020c010e2482d9a16070251058180922057f02010d8a80afc13350b0f810080b04168208fb05b58790438021ba10e6081aa4161e1b1504cd8092436620e61060882c4406620311013883b24038d0b0f85008013c35a203110f8882c441c020e610e248092401e20131058780dda16d7020101288338401e20131018883ba41752004e8229c7a0408a60b6085b3c013c09bf048901bbc6a440c9e041485b1c280404021a7107dc82d8c054a1ca506528009406ed0b638500808041566007705b1804543c2a0e150f228105409be05d685b1c099c16ad0af385d08153c01ca0789014082fd43ee20809058c804fe130206a107b087464027d0ad387b080fa4130206a10fea87fc415a5026785008080405820f550d9280fd4024a1df506fa82d941c8200790f208380412621f110078804c406220ee905d48000a16af0413047d82d5c0e1f0ce1046a87c4416221e4102d0838041cc21c010dd0825e4389202490078804c40e1e026704628175a04cf0a0101008000404ce048900eb810541c920465003241c3e14020201006a81c3c3c0a0af285abc28040402031105ab82d7e01aa070f0f028164a16b70331013842d5e168209bb046287d540bae1ba10f20809440e32013102e08103c0cd20723838a81c8a13770201000083ba401e202510f28824c43c82))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5210d2081c0436020aa30249c1fa437d20ef507a681d341b6a02f50da68766411220f6104c08082410121c8100488138a154705210d8082a8c16b200e902498376413b21ed90d3a82d3412321e09024881f840072040304484124e09261a41038086c0417ae1d8d058080c041b1a1db5048282d440fa20fd1013d812440fc2025f04488340407d207310678813840d421ff10e8042f5e0a421a41038086c04179e0bd70ffa80d34166a1bf50f3a83a64092207e10315822441ec203e904c081a8404120809050881e343902011f01308210c1aca054505ed82a02179f0ba10d2081c041daa058d04c686a34151a028d024881f84179d049385d0814840e021d4d06a681534129a014d0f26812440fc2089107b082604041208590e40818641f290bd785d08148409660bd70249834e40f6a1ed5010780f520927049303f082f7c174205210d2081c043602062b04998782417ce0f750726827e436ea0b750248822441ec203e904c081a843e0a0a1103f881e34023e026106b28226417b60099032682a04186a1a4d0526815141e0a0375034c82eca17cf0ba1029086c040eb6060d0248822441ec2098101048202414221c8101308210c11320165059482f8e12ca028085efc08343f1a075a85edc6e340a8d04938e1c871340eb50bd78d2082f5c19f2024d0dea870e4389a0b3702e482dc419e2085106268113404de025f0fc8809c4077e046285ebc1c040fc20bd70426836640b2e09ab05c887824009a020d0fc680f540a06049102a2818641122049305e342f5e174205210d2081c043602039104e8818ac126609ab054087a64034a089105c881a441ec203e90d3282f44130206a10240828441f1a00e103c6877c4023e0261074882264371a0099059487d841aca0d3901d082e3215470ba3004142ebe0e02038d0ec683634175d0adf83808325415bd0b9f85d0869040e020b9f076a81634131a018d0f4683a340d1a1a8d054680a34092208e503f082a8c17a705f50ee482f3e0d660bc30d7880392173f0b9f0551c3ee415450bcb829080824155208a90e4042f1e0a421a41010482024390200910fb842f0e3d021d8104c080e0414220bc9008f839621547020105a48265c058202510124879041cc20b1100e38339415450b9f85d08148436020b9f05dfc1b6435b21c8d064681234111a09f5016c839d43c721dc905ddc76640fc20491044881acc1ec2086104c08360410120281057080e920d670af50359822420b9700e502e580e92176f1eb105d9c09bc04e10baf8eda809ea17570b51076c802340c1a049103f342e9e0582027106b08010217470b1107308092413350b9f85d0814843482070105cf82b6e184a1fc503e280f143b8a0dc504d280714158a1ac50ecc877240fc204b302a781d6c053e1d110d7882b6c1ec203e904c081a8404120809011081444390208430570815143e1a028105408325403e50b9f810081dde1752023300e342dde16ee020085c5c2804040202c105c5834143bf20df905fc827e403f21ef9028283be4120a0155008286be415f20b73042487b841c02093104cb4234e19b20f61046982aec11210b738e7c82dcc0ec6051f03bb81dac086f0437067041dae0402031105d48071c3c82025103b541dde0402027105d483454021200e900e38297c3c8203d10d2841d8e34820b5907dc80be43d921dc9031581e5c0f26075b041f83fe4358209a30f2080a843f221f1881d9c33c4166d0b738d2082d04388a1d5905b982d641f7202f90f64877240766062b03cb81d6c107e0ff9028c82e3e3ae21f2101508790413470de905908268a16e70b7305c78020e0b92031085c7c235416221ae502d08398418220da10e6c8058415ca0b2f05c742dce1a2a020084d1c17a403810b978e248092439921db1009842e3e16821e610458809c401d21ae885c5c2e2c16920b8f05cb82dea16df1f91015f42e0e1706019b00d382dba172f02c105a08309439ca0425041287f140f8a1bc505e280f143b8a0dc506728171409ca1c5504d280d24172e034f04d1879040b5202d10e6882dcc01d20cd107ec8177e0bbe0a0085b9c1a6416e509a385008080404a20a1907868278438320791009880afc05120ad10ed8815241e2a0c490f3087d0400ea09a3042442dce380209c5072887a840caa05a901688734416e600830f28824c404921b3102d0838041cc20c110e3c82cc41b421fb10298873643dc20661019881d8c1e920971007481c3419a21b0d0f048280404021a410d60819440d8a0b9b0586873c40eee01e902a480c343c1a0c4905cf810043e821cc5042442e7e14021ba5079c820543a1a000483bbc280417421a410f3083ec4160a082f0200826a40be20a49078a82b141fb21c290694815dc0c5609ab00a880a0435920b9103bb87264016e0c090249823fa17370ad1024a811820ec70a01002080904118200e90d748125412121e6103b181002172f01c50d2082e3c134a05e90ee487b240692057703ad8208c16e6062b03cb8020c107e1b31036282e4e1822033100454208e10461c0085c7c3ee4069d0b8b86f4876941a1a1e410700839843802093102868020a170f0b41005886ee4080a03b1078a4015e1682031100848015a16f7020105a482e0c16f60b6e8239c260408e50b1b84868008e00460c5881bfc0464021a037f0e2c4083e09221e0904998164216df0b730041809443ca202490d98879040b420e6106088271410e21ba1059887ec439b20879033080cc403360a01010080b0416820a29068a8042401d201c7062482dbc3cc20b0302028146411620815013886e940d520085010782c6a17070a3705b98020c06bf02510d988790418221ba101af42dfe1a2a030700e34020e040201310041876c418910b7b8e008790416ef025104cb42dce14321c490f208380418020931023742dbe05820b410f0687984021201c70202822c407620271078a80dde0d521bb88041c2804026202bf0144801d40801034f810080d3c175200830e244080e1c0209308427c28040402) (ReplayFast.packedGroup 6 0x5c08467c094413c208ce8141c70043c82025101f1c7d24057d009f804f8065a11ef08f701f1826240d1200c1036086a14158a1ac5014182ad40402090b00bb83384162201570f208398410fe0c01012480bcc000101778188805dc117e005280bbc14840c1208db0f448226e0fc61c810df083a220507050b067082c4405061e410730821fc3802089a81f1c0f8c350a017704d341e9e3dc2007904fdc090413f608c080bbc05dc3c821c010d6880c44162202830730821fc11370249044d405de04a20b2100bb81e9a134f0747055a8269c3c820ce1045b80c42134f02010e0083004000209a7070087b8400f202410460827ec134a0a430625427ee13f60a0081f1c0f8c053702c30f2087004053602278500871243dc21cc903a480904118206b9011340b0e04020a19067080b0a07c700cb002983004131e1e41050c82784100a079105908243c399202410f30800dc07c500cb85008269c1c021e010e2487b8439920749046082924044d09a78100812c403c201c1002083454134e1e60847bc280434820b59047b826240e8e1c29011c81904158a1ac5006582e2c00a60c010634818043c8205a107008278407c21e0104178090410f70ec502004032e3ba202e9040d87a843c820a1904f081e443cc20241048a83122131f0c010f20827840482098f04604312e350a0455045781dce11b607e28253c2d8436c20fe902538165a029f0c010300879041c0202510f008226c0a5d08f7847b86a141f7202c90344826940aee014f05c58014c180206010f208380404a21e0103b9814ba1107088306254053e391207bf07d8807a43ba2096b05d886b14038206c5034c8053a11ef0455046b8236c0fc60897038a823dc100600ca847bc23dc100608830625807a410f50c4b8f3081fde12d601c104d380102100706690401807ac0fee01e904d380702112f00c103608225c158908f78290823cc11ee0053030482b44390201310010879441d1205a10fd88238a019705210e44872043f820e890ffc83784358a1dd103608246c0196090e85c9c6904038a0b930617c6a1412920c2f0623c1a5c0b0201810740800bc156a04b2861bc244c005d0c2f8617830ce18660c36807bc308401ee064a8621c244c0966064b0399430fe04021e01070081804056d064b83808308417020611039b82604070201810508876040422011f0340834840c961b6080afc2e8402be0700861dc2d3c115e0ac50170806bc35890c37855a829da18670ab50567430be005e1c210240822040fc60ab5048940a6e1c020c2b8f888142a184f1c810210820841142019280c5c062c17410b93822a82e4c13120e39072486b14158a0c2706154022e3b3201a3059b430ae185607e1004582d2c053609a485a5c77243b320b4a8045c6904053609a50ee4876640346054f059b8195c19e206c50586809bc0115029b81c9819e4053603110141821fa053702010da483ba4057e093107008712400f2029b020a430ae04020c2b05c5822fc00010c2b8188833843c820c0105c58014a184f1a4105ac83ee4134a1dc903cb818ac0f26049103f081d6c1122082b059b83d8407d20291047c833c4130206a105868144404de00f900e087c3400c20699038542e4e04021a41060f87b2418460b5907dc826943b920797031581e4c0eb6083f036282e4c00020c010f2086b0413450b93864480afc17261b308611c080403ae00010600818043c820e010128828643c02064f80988193c057d01d7810080b4c062201d70588812241cc20249015f40b4e04021b49077480b4a183f0201060dc6c541717060905c54305e0e021b0101c881ad4033205550f4a87b3410860b19076681a8403021d19046680984182702950fcc4303e348207010d8080e4404120995044081f64130206a10240806040d9a0f61058c8065437b2011f0488812440d6a01990f488155404c21e9504a280e92124f1a41011c8249a18171dc90dba4249e0122061904934221e110e05208603c782435990c038d2087b2439f10bff8d2087b241db10b63802c86b2416c60b9100d282aea0c6f0fa10fd08056a135704b30315826ac1742052101ed82e440c6e01a50dc8872041576028105668016416c6019905d1415ee0af61b0085fdc1c04360207e90df482242157f0ba10290834e40f6a0abe82bdc1f241be2098101c0828441792011f0db082d841fd2057a85fbc124415e902f785d0814841a7207b5017b42fce12d6087685f7c259416510beb86908151415c2049a8235c11ac348108338344839240c190b2787b082c9c17910887810482024110d0b438f4c806940b21082b8d2081c040fc2082b05a18224436c21e990e8882a040a8a0d2085a1c2e840a421a41038083d8407d20981035080824081208090288872040c3208430d8882b840a8a1e91014082a0409220b4304b28159435e200f88407c203c106602cd05e542f9e17320280804dc2d0401620cb10758879041c020b2103588066c0e560041004d8092a027f0ba10380875341a9a1ccd0f2681f8410320859009f8006209c705210d20836043c520c810666826040d42048101c083d841632088105d286d8439021e9105488138a174707010f4c82aec15020d9902fd82e44030204cd046682062101f0521038081f84101e083304c083d8411221b610f4c8047c0b2e0a810e8c872041b3206a1030c800643f310aa38066878341e2a0c4905cfc11243cc10b8b85a082e2c13120f710344838e41c920b9f0e2a871143ab20aa307dc82e8c34e20b5685efc6ba4041f0b71013842e8e1746056782b380c4215470aa305d5c2f5c17561dc9027a80b64041d0bab84fa80bd411ca0baa8107c08a417550bd78f6c877241db10bab8d2082eac0bea1f4d00f886fd43cea0e9903f0800bc0442049104c082f5c0ebd0bab8d208772416a2008d0d46818343872003b03f08088417560981024882f5e34c20f61048842f8e17c600f88551c2e840a421b01055182eee0db21ad90e4683234091a018d0446827d405b20e7505dd878e21547)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8090ff887dc43fb21ca10f3881302124f1a4103808363412ea017507e881f4409221e8903f083784124e04ef014883a2411460c210308879c41302018102608202404221ca10179c244415221f7085b3c2d0413c21ee10f20838043e2201e1018882d9c008108cf814d82d0403820041046781ac409f60e01076483ac4087d08cf8561807c4119d0ac38561811de08ee03108561c3384127e0ac28467c0d34119d07a786a2802040f4d070b83d780aac169e003b01108708413020481061082204145f07e300c541ebe0b0207af00d14250e0582071b03c8812c40cc21e41070083984374209430f7080584145e1cc083d3c288c0a82080f038d81e4409621e410700870040f4d080f806081b0435c2098f0e7041e8e00ee07a306c281a240e3607910258879041c021c01011341e8e01360689006082e24385a1e2d024881e8a01370293004d80c420f471a4103d1833843e220b1101498094c3c820e010730803040d820bcd0dd0832c43dc201610f16804b40e6201c103f081a641586087503f38203c1ec203e9047c826040d4202210288800ec01f21e71007a813043942070a8561c0b0415ce0ac283d1c0c441da20eb5004d81e8c10ea02f3023bc2d0400820069023b40bce04020b2101988790418220c010d98800041dd202be804dc2d040236009b0047809ca0f470ba10290803040d821e2d009681f840fce0f6101f482f24130206a101c08360404120859011086fc41be2003b05b1c1b9c165208f904b287204110e028100b282d8a0dcf0ba103808069437220a810140814b40dcd08a7810086c5401aa092d0304823dc13120689006081b040cb608e501058229c025a1e2d071682e240c5a0cf50516808b4385a07a2809dc08841422003b009d41e8e174205210d2081c040fc20491040781e8c05e608bf04c08082415521c090616821641422088700ab8720439420fc9004881864098201770fcc822a413aa042d0416813c2117f05210d2082c541ec20911044882a443c221d1106078148c01f21c810f388210c394204c08179c2e840a421a4103808259402ae0981031483d84122208910548878443a221a61008f8303c0a46075f0e8c81d84005a1c8103508120407020619042187f3419020fcd0d8887a54050207cd054087e94079a1bcd01ca822a43a020eb505e680b1c0621015785d08148434820d81010482aa4142208870140872043942005901e68024409820177045441e8e174205210d20812a40292091107b080fa4130206a106c08082410b20887028887204394206190ee6813043f321e7105cc82f8a101f0ba10290869040fce0f6101f4826040d420d8101048216404420a110443814443902003b0e50802440c3204c10f38805dc3f32080f0d648052417c50177816086c041d6a029501888098404a60a9900b381e0c1d82087e83f3c6904122208910d3081f9a114f05210d808229c1bb205d904ec82d3434ea07e106f0814d409221e89042c8281c140908a7838086c04114e01f50f7a81fa437d20355077a837340e9a1cf50da6813bc02ed028386888225e0d421bf080bbc05dc1bc202f500e1c7a241d120c2100e1826043592085907ca413be348204a903f1813bc1221017780bb80b02185707b3050f82d3a114f05210d808032c114e06d90d6c872343c7207bf873a812443d120e11058a826041012093783f083784362108a781608229c121e017705d081484348208cf03cd83dd40eea1c4d05ba8711410220a61012f812440f1e051f048880dd402920d49002080fa4186a06a10ff881c4202ef0177067082c4415ce1e41073086e84196201610561405de06220109023b8147c02ee09368453c1c04071a0d8d04ba805d41fa207d1024887a24124f05210d2080e440fc20de1049583a2418420b810308826040702018101048102410120bc702e68084439021ca104488249c098205550f088229a041709e10f70879041c020cb10f88807840fef005700e041e6e04be0ba10290869043602090f046783dd40eea1c4d05ba80dd40fc2049103c781cc409520d49048883d8407d209810350828443fe202610388830d4349a004100f587e32119f0a230f3a8263c37e9090f82a687934029a098f86f0824ac0f1d00cb85d0814840e020ed504c682734031a028d0546812443d120c61058a81444113709810350808241a22089a849bc05ac036201c1014dc05841cc20b1102a1405de01060ae7816087c4416220e010730801e402c20ae680b5c0b0402d61cc100e08060c374108f785a080a4c0622010904f38026c011f1e4107648023a172702c105a080b94384a0c250e7281094104a03410ea087f141f8a07c50de282f14078a1dc506e2833940b8a04e50e2a82e4c0f3208f700bb82d6405360937055a8032c3509029b814d824de0d120936814dc0a6c156a098f0d4240a6e05360937855a86a1202ef0177049b8262434820641048781d1a126f0937046786a14121f0b8b04c7c280404020001060081804131e1e4107008243c143209e1040281e4416421e01001b8090411821e6103cd86ce4080209150e6283122119f04550e028233c0fc60881024087084007608030d6281fdc112508cf810081c54119e092f80008300411071e4104494200e0fc20c0e8467c224c3c821c01046786b140f1e0ac50401878341106092f013f8082c3f610893812881c6416420aee8467c233c0fef1e4104e287a840fee089280bbc0804362a017703df830ac126f06890360824dc350908af864882ca21857029b0d42830ac1c021e0103d38269400761c210740812040302088102c081f8c055608ae83dfc26240536074680bbc05dc350a068907dc81efc0fef01e903fb405de08aa1a410320805dc0f6609a503a08225c35a20283046787904138a04e90d3c873440f45089783608225c358a01cd0495405de143e09a503a0805dc0d820937844b824dc3589017781418233c3c8209c50274869e439a20fd903d1c7d24057e1e510498809240b420e010730831e436321ee1003c819840f46) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba1029081c04110e1c6d02a680534145a04910f448257c3652089b0df84032e01960e2c8443c6904110e0cf505c4870b4179a1e2d024881cc40fc206b68117c69340a8d06b785d08148434820701035b8260c045e04a906a4824441ec203e904c081a841b02020901108144439020c6d000d82f1c01f20965007480a0408da1fa506d680e5415021a590e80408be174205210d2081c04045e04f304c082c541ec20911044882a443a221a61008f8303c0a46075f03b087204108604810f4a83204150200f50de6803e43a02096501ca87e94050104f382908690404120a110e408047c012209110d328120407e204f28117c14843482002b07b0869941302048101048284407e21c81008f8024409e709610e78813cc10d9001b85d081c0401ea0771054080a0400da0dad05e34221e348207010d808221c0fd21be9077a81d341aaa00ad0e7a82fa409de07310f44838440036051104c081a841a22022e8443c221c07d6049100cc81f44125503eb824882dd2110f0ba1029086904110e0f7503ba836343f5a0fad05ba80dd43d12073103f081aec130603eb05e480e040f5a09b701b481e3c34820d490388830d4008201e1070087b84124d09b786f0878d4127103eb8d20824440952078e8443c1f84110d0a83858a83842110f1a41044386eb40fa206bb0277808bc1506098101f583d843a2209108443c1484348207010d808221c3aea030104ba805d41a0204ef0f4481cc4003609810104808bc39020d1103088024437c206a100c082f1c0a2202110e50803e412221e7103b887444098209b704f0875443c82010902634006e07220c21036683d84003609ae8443c690409de06bb0117826041ec209110f0883784110d022f85d08148434820d8101048202403161c81004886f843ee2022f045540bce174205210d2081c0436020dd904ec83cb4175a1e8d0e5681cb4365a022d0d3a82d34121a0491039887a24140a1b290df880eb4130206a100c0836041012022101f4876b401f200f503b882a04050202050ea4836b405e5001b829083a2410421be1000d80aaa116707010d808088414220a8102d680982110f0ba10d2081aec09de042101178221c13020f61048882a443a22011f029181d843ee2048100b2822ca110f0ba106c08221c115701650140426de17420d81060480a043f4a1d608495c24ac150607e30440826dc11b50a838541822ac004d092b8290869040fc20de10495804ac3902009104758305c130204090f48806ca182f1a41061081b341ec2022f060b8138c3c221b608095c303c11b504e385d086904182e0091027186d8405021d1100b2804aa05d705210d2083134049a07310f4480bac13020c21058a8384438c20195024082204390207e301eb40bae0a4202090204872040fc61c61001080bac1c21002785218009c032d095f85d081c041a9a014d0f448164207d705210d2081aec09de03eb07b0869941302048101048102410120a1101f887204023e00910df082584362207310f4840fae0a421a41044882444181e0a910f088047c3902052303b086f8409020e890d88806543d121e9082a3c6c04023e05470130400ae12220891008f800ac007506b78fea83f341302038107b0800b40d6d0983831487fc4130206a104c14070e05821ae90e60803ac0dd10bf38e0280c1c1c021e0104d687124035a1ead0f7083ab40d5a00790fdc81ac4355a02410460825cc00820201068a8042401d20bf284b9c080405820b410760873040e561b0503828790418020e5100348345412e503078258807841d6201c1002080c1c03861e4101f54070e05820b4104f081cac04820ec100e18756411620ec904af8152a0387043f05a040fae3742028a85bfc080416fe0b408615c2804040202c10682877e41bf205f904fc807e43df20505037283be4120a01050260834c43dc205a1070087ec43632093100f08010418560e0501648306c1682006901f58170218571a4103208196c0e8202f90615813e401820aad0156872e2060f0b410f5881254060e00b0832dc103c026108a7850080b04114e0b678efc837e4118a06e502608082e04160b66852dc362414b508a78d208229c0cb609890320801dc1366009a832dc196c11ca01c284d9c2d043eaa07e506c281a24128501c380e1826cc3e5a1e850196834b40dea07a284d9c26cc12421e21071081884144207a684d9c1484348207010d808026c018206c104d98176413b21e8d0e5681cb4365a1a7505a681f841bc20535042c80064119a098103508060418420f6103ac83b34054e04a902ca8244411fe1f71064a8248a13670ba1038080e4413660cad02c682634031a0e8d0346812b4115a0a8d01468233c0fc20de105968202416320981035081b341ec21d1902aa80f7a136705210d2086c041366090f0d6c872341cea1e39049b81f841bc2080904c0830841ec202a7025481bfa136707010d80807d40fd21be906e681d34015a1cf50da68233c09de0de1015382e040c22038100c081734042209b280e1c01dc0386079b03f38243c144204bb067a41f9e3c4204bb071641e6e124204bb03164070e0c42022d025dc1a24013508cf829086904360208cf0f968176413b20f2d0f46818840e5a1b2d004d81b04169a07e106f0814d410b204bb000c4233e0e021b01046787bd40fd21be901aa83bd41b9a074d051081bd409de009b006081b0439ea1b4d06f08070a119f0ba103808233c0b1a098d04e687884031a1e8507468026c018206c1054680a340fc20de1059682c640d42099503f181e3a119f05210d2086c040f4609210d6c87234191a032d0e968026c0d821e3903f083784126e0809058c812ee130206a1061083d843c5207590155800ec09760420832dc048415aa065b004d4243e0f460e2106968733401360689006081b04121e0a2c83d1c1e8c00ee07a7004d803040d8208cf01b482d9c124f0ba1029086904124e0a2307ba81dd4389a0b7503f0837840f36078f02488097c128a014906a481f9c06ea0f6101f4826040d42) (ReplayFast.packedGroup 6 0x1a4101608319c06d200ff039280fd41c4a0a2506fa81d5416da1ee507b68268c3c820c010d3c80a840eda022904078068c1696079703158214410561b6d03048272c1f2100ff860f831aa18df054b03ad431ae04021ad1000083004117e1e410583809c404a20719009887014081d0c6786318243c05f21f4d017a87b643cea1bf5063380804348207e10635831bc01fe0cf10eaa82edc16d61e41060d809ca16d70b6b0197822fa18df08e502a7431ae11ca0af28633c070411760b2100f080cc411f60aeb8f208380418221c010e2486cc409bd090f8487822ec15d5090f8d388243a18c702670f924315e05820ce10f8882c443c820e0107308300405a21cd10dd0809e400f21da500b08070404e206a9062b8248e16da092302f44315e05820c57057c8317e121e05e8862bc0b0439820ea9062b4137e1402020104cd80afc026204df00004316e06da0098862bc080409ae1ad10629c2e2c000104d785748109c09ae0cd08627c312c105f02010f688075c171608b78000830043c820ce1045b4312e140202c101fa877d41bea1ed100eb8080410a6034f0000822de065e08fa8429c338410d6085284d3c2e843eea06910d64820da02ef0a010160877e41bf21cf904e08212202b701a500ad4055e1082027085a9c228c09f608a30dd081ac43c820e01050c8180416a50c178f688305a117f1ed1047d4228e0f3209c1025dc066c185507e78de083d0406ca0f69020041e6e362a06ff8f6882e2a121f1ed105ab4233e3da201c08491c280405820f550d9282d9204ef1a71013b41e9e1102024302408708401250a1b850d800ba0f4702010078824ee1dd2093a82a5c0d240aed01978fc083e04128501b786908057c0d0103d786008790414321cc88621c2b3c188500bf84c080884005d06e385d081b8c017e017a854bc2804040202c10e5283294018a1cc1054b871420d6f1eb10138402fe1bc20b8101c0876041a420681057081514017e02808271c3984049202ca8095c080404a20ce105154193e04021ba10358879041c02025103c881804057e1e61030280002182f034f06114067e35ea019e84fdc27841c8209fa80cfc0744185506ef8f1481bbc199900fb8049803ec0eb50bc3838082fac11d605410fc082f0c093f1ca10570815140ae20ca100508127c033e0d8500148305c3d021d8104c080e0404420bc9054080a6401661e4103c881c6c1c92064f0d704067e0fc6019e824fc2e840e020a11024f81d82033f011f06228067a017f0ba1038081b8407420a81005f875b2033f019f00954193e023e0c9503f08396217871a41038086c041a421e810464835b43b02098103508120407020d8102048202404420a11028880fc417020bc300e887b440c9e011f027182044040a0261054081adc07ad064f8d708193c05af0d8506228062a0c9f0fb9072481c6c0f2204b10330879041c020e610e00871240492064e85e1c690405aa059503f1836143da20fb905e186b843d220e4905ea81c6c3ff202d7025842f0e0fc2049105e1423ae11d60d85001486bd4182e1e810ec08260407020a1105e48047c069201b705b08153c033208b281ebc359400c20af502b68258209c71a410d8082f0c016a026104a28258412da03a480d9c2e840e021ca10570815140ae20281054083284053206e1044a802cc3c820791059081c6c1c921ae1064a87d84186a004105d3818ea182f0681032b8348401fe1e7106508728415c205450d7080284020e0e49038d823840f221d150f208168401660da107508768211d707e3047542fae17420701010482204130204810f408320438420beb0340423ae0e0208eb06c0832040b0209810240806043d020f6103b083a041a420545054080624036d00b3816086e84026600b28475c06240257090b00c5403fe0e020681069080a7c00c20545007f4009e14021a410428833c4194208e1009880afc0a1201710200422ae1c7202e106c286b84094a018905a742fce348202c10428833c4194208e1055083a843981080f83d781d6c053e0b270f408153c13020811010281adc02750b5385a980802128707990615c0804168208a705ac830ac02da092106a280484118a1e2103108020414421f5503f2826cc128609890407430ae1856007705f98283a135f1a4106f081f840a6a0859000c82334130206a100c0830843c521e6d076680aac3d22093702ca81082124f1f710e8280a0202e701730736426de0fc20937040482c64130206a107b081d6400761b608495c1a843c510a0f81008210c141e00008577c73a40cda1fb902d0838043632093100f082bba07d71d050fd287dc211370809058c826040d420f61044d4123e091e1a6c8421c7d2406be02be8291c14ac0a5e066f049f80a2a181f1ec50200413ce036201c0800dc2dc403810ae38d20819040f65014b85d081c040966057b031580a0414e60a81026c8052c07d100ef82bd82e42083f07010489800ec09660733061082e040c22073704c080e0403020a1106f880844023e0b910db0829b4083d072b847c83842003f0ba1000f8148204b7048f03f842e8e37220d1905c882ca4055201990e5482e8a12bf0b4104af8096c04821e41051882c840e5601c10020800dc3d6200ee8527c79041c021ba106588293a01df024b0458803ba110f0a4104af8090217e702010d8a8182417e6098907b881a24018206c1044342b1e3482059500a482b1c15c506b7838086c0404420a110540809b404c103df8104822040fb209810240806041ec21c210dec80f7a113707590e8c80f7e007603de8473c69040b2a07e304ca822040d420481058c8065411cd0887812f8221a05d70c05017587ee212bf09e10f7080bae3c820e010dd0832c403c2023a8443c0bcc0f7e00cb0443804b43c721b4d0e2680934092202ea83dfc2e840a421a410e6a87ed41a720fb505da876d41b6a05b504da87b54366a0731024883844162a051104c081a84026a0d1101f48197c02761e348443c1484360200cb044381b6435b21c8d03df818b2110f)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xccf8520836c20cd700410f58819aa19970ba1011083a0413020181061081604198f0821021083f840f95050f802083a84008201c10f5882dc40f82024a8175c0804047e02eb0e748030e0186050e8177c2e841b020859017780a02198700c1036080bca01a700d300e04030e0582029b0084801040382066f00614129e094e1b0082e1c2e8418420b8104c080e041b020df102e1432ee197e07e304898245c18420d1105c0826040d42038106c0807b43b020df1031b832ea197f020904408090c13020481071487a040f920c810e10832ee0d020d2105c88057c034a1b910194432de08aa0cab01648307c125d0cb3811080f240c6f0ba10380834840c6e06808657c32bc3601092f81008210c125d0caf813080664045d02378020808dc03810cab85158329e12060679027f803a418fd0a83860580d32100f0ce1040382a0a193f0b2105a08010403820069064f42b7e19c208d50f8882c443c8205a107008398419620da10fd8801e43b4a024900b082b7a1947088b064d4327e14be0b410eac83b2410fe0310864dc2ad4186d0ad780c481c2a05070821014180aa214571c050100828ac0fef1b1505d481fdc38a2029b00e082dc4038e1e41067082b5a1457020105a08318c3ab200690020805840662051f07308304416221b31051541fde04a202490d98879041cc20c11065882c44066207f68517c7a043b02098101c08360404120b8105174325e1742070106c0808843e0a028105408024c3eb20f2107824324e05c203b08647c119402610c8b816087bb40dd20b21002086ba41dda0fc10376408de0582023705a04021e0e82067900438280a0ad71f9102b54240e05820b41067082c443c820e610dd0832c402c20041011b80702186f0c37007b8108410420ba1029080084034204b304814280e058203110e8482d24140602728399c12cc0e650af387a482bca0e07070300cd4181e3d3206068643c338411aa1e4102d0839441b42065104874064e174207c906f88260407020d8105c08108410421aed00c94320e3582027105908790405a21cd100e38334435a200b90734412ee374204ba863fc134c18c5027787dc809da18c70c6302e080c44363205a1046a4318e137e02728091c08e43d921c388493c2184124d0633850080b040c661b250592838943bea0df503aa82db436da1ced0f92829a43d62054b031581e5c0eb6048f0f208734402460003064483f641a51048f86f482c840bd200408091c182415a2082b009887b9404920e3906a88048a0c670201060f80e4c00021c8902bd8078e19120bb10095c2d041fb20b9503ffc205c057e1c0d044fc227c04a1057b8d4c831640a96057b0315824cc0eb60ba1029083b4412d20aed0f04803bc14e61ac907b080a0413020ba303ff40e4e180206010f208380404a21e010575c0afc3f22027f0ef44295e0a421b01052b8376413b20e250ee283164182e0e490d3a8272c15d602770201c7b6412d2091902488782406920b610201800e2139709cb05a0831c4182204710058875c4189d0a5781608099c05ca0ce502e282c340d8a0b93047982a0c06220ed1075a8295c3c820251050c837a40bd203930095830fc09bd0a578e0080a84182e0f7104f4839241c720ac50d628295c0bd21da50686838041cc2093102868137a14af0a010100814843602039305a48000439120c890da481f84057e1e510498816841c020b3106d08712400f20415004a83324056a0401004282d943fa20f91034c825c4376208d1052b8260405da0f6100f183964390200b503194295e0a420209052b87204016a01e302478396204cf026706318122c39da0aeb04e580c9e01fe0b408575c2d0415d60c010f2082c8413c50aeb85a0801a400820b2100f082bac06610c63812f8280405820b410efa81d5416da1b6d063180da418f60327007fc300418e21e41060882c8408e200fe863dc7ac4053600408193c31cc06220c570724838e41eda1ee50193831de3c820273047281824156e062b03cb82d2c105503278100809441e1a03d104d180214064e0c1b85d482cbc19da1c508193c080402560000862bc080418ae1e41012882c84064e0c1b0020431ce16820ce10588879041cc20cb100b0803fe01fe00b08133c0b04119e075505b68099c0b6705b30f88838043b4a05e8860dc1fd4092a1c510644800020b67031102f4816cc1bd102d3810080d3c05a600008193c080404a207910f3083a5400020ba901934233e119e0c010f208094419c20311062782dae11b200f08467c233c1397020105a082a0c06220c5f005880efc1dd20c528467c0e3c15070ce10f8882c443c820e0107308700438920249026f40e3e0402038f01884317e04020d09062942a1e04020b41008482a1a15bf0a01016083b943bf20bf902fc827e4020a1af9057c82b7c18be0a8285b1c2ec4191204ec837fc08040dfe00008541c2a0c16c608ce807fc02843ae201c08467c2d0405f208cf05b8802c41532090f0fbc8300c3b3204b303ad803fc01160785027c83924060a1f14807fc300c3b320786856fc3d2415bd0a838d2082d043de2085106788070400820ff90fbc87ac409850adf856f82d8e3da202bf00e0823b41e81090f877880f0a0b671e4102d94319e140202c107aa86c9437c90c57808d8279a189f0c4f04c4803b41ee206890724838e418ae0311076883ad418ce0f4902a18070215bf1dc9017c4319e18ce1f01056f4319e18ce02d90d46813d4011a01d50dba824041db2060d0e1c82e840a42090f074c81f843b32046b00a180f7c0922057b0499822441ec20981042c82d8a18cf0c67049282b7a18cf0c670e9282b7e183e1c050100823ec04250c67829086c0418ce06d90d6c87234091a1e25044687db43c720e750487827d40fc21d99024881ace0d66089107b0826041b02080901108057c07490c6785d08148434820c670fda834e40a720fb503da80ed40a4a0db50dea87b54121e0b350ecc81f8411360535059686c4410b2054505588260415be0a828633c28040402) (ReplayFast.packedGroup 6 0x1e4107308046c13ce01ca869fc21cc14550d23816082d043e6200db026d8180418e2040d07f6838041822051f0358811c4064600408697c70141a5d08638590879043a120862854fc2e840e021d4d06a681534395a1ccd05f682a7c145904f3816082d041c8200790f208380437420cb100f08730409e600b08697c280404020d2f0069805141c2a0e45030a81914030a07450d2286d14068a0b4505228293c1a76004104d08078402c205a10700839843f621c490f7082c441a460d43069f8351e03a2031086a1c2e5416810d3f8d2080b0416820ed1052a810741e2a0d1b060a81904188a1e89024886f040c6208550594809043652044504c08223c041207e28691c25a41a45052386dc83d021a7703c102b48348e05820b4100e88348c06220069002082c8413421e4102d080b4439a21ba102988334439821b41069d8148a1a470ce1046a82c443c8205a1073086e840a6201610691807021a77081d0df24034e03a200d28527c3904149e00788363c0b0416421e410e6886e840a461cc08069c046c16820069002080cc418221b310683434be04020b410697834de164209a100b0879040b420e610600832c404f21b190588802c41a6e00d3036380c440b82001d04f341b1e1402020104b78036a01a702010fca817021a6f0d3707cc8034c0d8d0d37806980c421a5f01c102758074410e60d2f0699c6e840d621e41070081e441d620a3e8697c0a2c1a5702010658879040e3205c10fca828aa09d70a01010082d04018a1f45000e82dc401620cb10234879040b4207190134813ac0a46024a8275c13ac0b810caf813087fb4195d0d27820683fb4049507e783f3828021a4702c10e6086d0417821be4868fc2d0406220a5503f6802c21a370a010100838543c8a1c1501c24345e1da200388023c28bc0cad09fb8dd0870443c820c110208827ea079f0ba1038081c9438da1d4d06a686fb41e4a1a4502828733417da1ed1054f4344e13020381010482e04003707e3003742a7e34820641055a82a7c05aa07e30104823d4130207c9000d8344a010f1dc905c84006e1e920b91000d4344e1a261f4d00438132e146e08930f20830043742036302374344e17221dc906894021e04be0086854fc6bd4153e0f4900e8803bc003705930fa642a7e153e0a53000d828dc03860b2101988790418220c010d98811ba0a4707c106dc813420387004100e08143c16e21ac101f68247c3c9a0201016082d041da2006901418070c01620523004a87a241d820eed065883454029a1e4101708132a00370aaf0e8482d04140600b10658811c43c820c110128831c404020b4901658000214070a030f2082c8400350a03810080b04180205a901688734437420cb1013c83344140605c905b88177c15d20b49070c80f3a1407074105018011c04750d1386158023200df006f02904333e182a1b5106674343e0d8200c10fc281e3c18290d0b850c871243c820e010dd0832c403c202368069c17240ce50a5f82b481fea06bf035f06834252e0402094b00004070e35d201c3052f87364036200d285f9c010417e601c08683c280404020ca50062871421787020105a0875143bda0bc28681c08040002000306388790418220ce1023880bea17870bc3028041d2e1082074a8089c2e84022607008229c08043cc21e0d01828000404e61f688593c39241c721e750dfa81244053e0b27022942d4e0d120b528045c03b40d12090102808071439f20101074c87e04196e1f8107c081404038a1cf90080809da0c0f060705b04220e348207010e88817b40ae71b6105b087fa40ae5026783f080e920b0f0a01016086c94164a03f50e92878941c4a06250efa837d40eaa0b6d011482ade156e1af502c38099c13270201074a818140622099306704099e04ce088304c481a241c920901004583db211071ad105a080c4419c20b110d72879041cc20c1100b082b9400821e6106f6805ba04cf1a4102f68152c19d6062b00eb869040d120901041f833c404cd0ab78d2086bd40766098907b881a241c920e390e068152c19d6062b048083db43dca0ab7041f80a7c19e21d11031987d24113e088301394209e157601a503178264401dd016f80b782d0207671a4101d9877443dca0239041340ece104e1a41011c87b9405d20fd90fa48227e113e02be8413c08040a961f49015f8094404921e410730813a439a20a790658809e40cc20827074a834a2104f1e610d2082d041da20fd905ca87da4016202e90f7287ae40fc20fa9034c875c4104e1b6c855bc69040f321ec9055b817a419d6062b06f487694107e1e41070086db439a204b101d9833fe000600b903f9c6b441a5103b38d208182410561ee5071c835443cc21e0d024a83db407661cec8677c33bc08aa0029011481fcc3da21a410e02833dc131206890724838e412020f6d0f728203c19f70cf104288099a19ef034f066fc0804117e00008303c06640c0d07f38f688161e0a161f1107008769403ae068902f441cde19c21e4105a48000a19df09850021833ba083f07010d8081ccc083e0c21030881cdc1b32098100c082a041422021100088161a0dc706e3065d8245c35920d99061082e040fe6098101c0870243b0200510690433be348201890255c12ac095207e3010481f641302018107b086f64094d04ab8380812ac36010ce38d2080da41f0209010f648338c19de0cde8679c33ac11ca062b0259818da19df1ef1005083bc436da1ced003d833ae11ca07968671c7b4419c50ce785ac83ee4130a0c37055b81a5a186f0c45061b4337e19be0ce3847282bca19bf0c3304c2800a41f7208e5025981e5c0c56083f0db686b04189d0c378567829da0c970ba103808192c186e0821021080824132a059700d0826040d42084d014087a0413da0cdb81d0807fa19af05c905b88101401be07910f20816a405a21cd1013c83344084e05de8669c2d0418020c710f20830440f220471006f810140161066b810082d04008e004100e0819ac3d620b710058832c43c820ce1018882d240425)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80b8500808041c2a1e4505228202c13ce1d9900398152c101e0311076883ad402b61a4101c8827441a921af10678824cc0c5609a704138220c1ec203e90d32826040d420481042c8372434da1df1074882f44135600ef040c82e8c0a3a091d0e484203e348202c1046a87c440b420e0105988368438921c1504f4838e41c921f85060a8203c19e20845042081a143762076900424279e13ce03848431c30dc07090a57852b8126e023a080b01a482e840e021e0900398152c17220ceb0499818ac35920d99024d820fc11060281054083d840dc20ed104c08114417461c0904158014214570331018f80afa10171d9904054295e14ae0cb7038a828ac16b2047f012f827ee0fce09fb023682f3419661e0900fbc178c172107db8f408760413020381011082f2414e505e385d086b241b320107007181a0434b21e810464826040d420d810f0e800240fe200e10140838740bc61f6084fdc32fc0dc507e782b58122a197f0ba10d2081c041a9207e301048265411020beb065f826040d4204810f40827b419021c21041f83484173209d500284019e159e06d284adc1f243792098100c083604044203c9041f4295e14ae04f382528279e031209e68243c0b041642052f0f588087c174e0769031d4107e16821f91020f813dc3ab21eb106414107e15a201090e2882a4c0a6509e78d208279c083e0cbb8d2081b8c197607e302c4827243592020902438007a13cf09e70087c1c040dc60cbb03f183664021d09e78d208107e1a921d1104898107a16ff02010d8a8125415a21bb101e8836843c8205a10e8a8268416fe02708585c18143cc10c8f850082684066205a10608825e43f621b3100788323c35220c93058581002191f0a010647805e209ef052b022142b9e05a20cd102414324e0af20c93060c4109e3f5204268257c0b843dd10a578e028295a19f70cfb0d2040a8e0f220ae50f208304435ca02a28013c201c065d0a5786378295a016702010188822fc04250a5781148295c164201e100b080cc43c820e0107308304418021fb9058886cc40a861ce90493c0804183e01b381f180002196707c90de48260403020d8106594233e34821d1106788233c0c660732852bc690416ae0d490e8881bc410a20cf103038307c14ae0633022141cce040207330000830043c82025105b741cce16820c8905d880efc121700b1068481ffa088702010297824fc3c820b7106008110c083506078160811b410da1e0903038021c3a521ac10fc8809c4083606a90f20818ec04a20ce901e3871420c0f0df101c082f240c0d04178100833843c820c01000087d24082d0b5782a58056a00e707c906f88260407020a1105e48047c0c0d015b85d081c0419d6062b024d834843722015a824dc2e840e020ceb031581a041a4200ef06cc82e6409350a478523808021787020105a082484090a08850ea2835143bda08c50f10804940102061d051086bd402660bc307a4877240a820d2f03d5c2d641f720d8503d5801ca17870bc302a082d5c11570b5907dc812cc1b0a0697061b42d5e1a5e1a7102eb86e8438221e4106088094408220b5683b3c2ad40ecd0bc38d2080da417860bf386a4874440de2085106788328411c201d105f98798411561ce105d087664096607e1048581d6c0a9e1b61023581ccc1ec203e906c2826040d420e4904048038435c201b304938114217871d99025981d6c17860c438e70822ac18860d850014879840f221d150f20816841b420ceb0315833cc0d020d21041f823843ce21ca10650876841d4200b28099c7b2434810bf383c8874540cc21e4102d08398437420da100b082fcc1666013285abc074416ae002706c282ad4095e04b305e182b3c1226064a8173c0744062202e70291c74240a4502e7821982a5c05ce016b80848148e0b92024a8173c2d040b820069013886b4414020201000086d94148a02e68697c08041a5e00ed05788148c06bf0f4504f280d7a127f0b4102e0802c4127e07188291c08040a460a15010a805ac03c201610198838041cc20c11003c82c4436620f4101888207401e106a7848181a9c0621016b816082d04008201c1022f805ac3d820ae7027b8279a02d702c100b5813cc12b505238607823be058208ef05908148c03c108ef81608070411de0311067087c443c820e010dd0801e412b61cc08477c23bc00ce02c08607c2b9c062202c106078010403820fc10de0801e41c020931046c80afa181f0a010590807843c820e010e00801e4181d0a9f85d081c0438da1bed04a683884153d0d2f810082d041b820d2e8607c3d0437820a1d0607434be040202c105a0834bc12420485044283f941a8a1ded0090878841c4206210040828840fce00c78778807443cc207910330879041cc21ba100b08031a0fcf1a41047087b440fce0d85032082ad41946050104fd81f6c03ee007e83edc0874380a09d68651c690419e2088b03f18328a0fcf00290f3081e4409621e41070087004389200790e6481f9c0e910d2f8f68834ba00cf1ba10033434fe3d021d8104c080e0404120b8100374328e0f560ca28291c79041c021ba1003c8148c39810d2f85008080405820d2f02d8834fc383a0ca5006287d14003a096b0363813cc1a4e01c105908790437421cc1070c83d020d8f02c105a0875640d8e01c107f6873040fb61de084b5c0b043d82096b006982d0410c601c10206802c408d207db82d081f6a10c709a102d086c6410c605c084b5c7704370a01e6869fc280404020d3f00a2838541c8a0c1d0322806140e8a1a450da280d14168a01d104b54349e05820d2705a0425ae05820b4104b58010403820873020683fb41a560c9f81e087ac4398200eb064f434ae168200b10125832c41d421e410645834aa13cf02c105a08117c0162024b065883f043c820e410de0425ae34820b4105908268403c201610f20816841c020e61065887ec43892066105888347c1a360311032081fb401620d430f3083c54188a0c150248813bc111e096b0222434fe1a460d3f008dc2c8402c2) (ReplayFast.packedGroup 6 0x251009881a14393a1e09007786b2405020ed105f741c0e36a20a4103818790418020e510e68832c40a261eb101e140ece0a420c9d030480ecc000503c381e1836840b421e5104d0803c40c06027081e1c0f0c376206510568833fa0e07020101288278407a207910098803c410921e61056887d24093a00010634817440b420e610606837441582065104878334a056f02b700584087e043e070304c280dde031204ab850f812ac348108df846d81f8c11bd0703838180ddc16fe05a301c282c5c062e0cce82d1c168c15ee095f0ec280c5c3e39095f806d8107c12bd05a38da8829040b4600db020f8221a0b470a01010083294113a1a5085bfc0f4416fe0da08667c280404020e1507228333a062f0b4f03d7800ec04421c2104c08120418420881018b40dde38321fb105bfc79040b421ba106588268404550703830081c0c047d021f87f2877b4024a01d100cfc1c6c0f221e410dd08066c033d0b33857881a240d8200c102e98121c163e0b330385c73841b0a0ad70d7042c7e163e1d85004e81c2c3e39048781c2830543f0a0b17038542cce1286041f81318066a0ba7098507b682b5c3dc9022783c8812c43c820e010dd08066c044d062f80758066a056f020102388304418e202b6828bc32540aca1f608415c69040f321ec90ee481d4c101f015b0d208203c1a921d110d78821443b32054b00398297c3c12025705c882e840e02062b06cc86b2414e60a81014083d8407d21e990370826040d4204510e04869b401c200510fb0820ac1e3a071d028b4056e3b32015a8407c766416ad0a5f8d8087a043b02054f052f82604070200d9040741d4e0a421b010f96837640bb209d900ec87a94368a0ef90310838943b8a1b1d0ecc81d4c045a00290d7a818ba004f1ed10013418be0e2a062f02e98198e3da2066282e9c690412320b1b060f8105c065e1e0902e98256e0d6e0c5904288256a0d6f1ac1035b8150c1fb2041e835bc1adc0885095b84a88256c17221d2906438790407a20b21022187ac414d2027105d381a640c760b33058e8108c169a0e3902434321e04020c0101688734400020cd1042542c6e3de200a1077882c6a0c5f0cb70309c7bc401420ef1062c8243400f608c9035086fc40c2600e700d2818ba0ea7045500e887b44380a08f503a981f2c35920d990e9482f44190e0663830d8198a190f02010d2080b0412321e09046780a0c0ba609af8254835240fb606810f388044c34ea09af0da882d3419ae02e100fdc07ec190e1e410e0c830143af21ce9010f8318c14520b7f01bb83062043f1eb100848087a190f0b410728832c40ca200b101e18321c1b4205a302d0819b439d10183816087b041ac20ba700c182b9a0ba70ba10d208243419e207a706598174c172201a902a98166a0ea70aaf03a9815ae05d609190486815ac0fce002282cdc31643582059a8177c1b0c0c36075283e5c1f2c130202ef0dc88233c172107cb8d2081c0418421e8103e482e44034a1b9103e582a04096e072f069087a241a92082083e5c2e840eb20e810350806040032058103e582b22096f0ba1038083c840c7204b7014040a0e0e020ccb014182a041fc202ef02e18260402f61e810d94807fc3baa00388467c1f2401920981035080bbc37e20fe1015442a6e374206b10e08879041c020c1101288180408220a9a867dc79040a25073385908790401d2000281dfc080402a204890e4c87284095d016f86448141a0a270b4106588144c02dd0a4b85a0802c411620a4a8113c7804044d006784c080bb2184f098103508082434da0a5b0e4040bde1da202f6842bc30043d42085683b3c09dc1a5d06ff838a83a4216c70c01015082d8c0dfd0ba3813d8295a079f03cf0516433be1e920cee823dc7744102d0427810082d0418020cb1013c809cc00020427005842f0e1c420bc28431c218c08f61f8105d180b9c16b207410579807440ece002f0740806040b020697061341d9e0ece0c2781c28132a15970fa10565432be34820caf0d80411ee390a01d10d7a8311c10ea0cb707a48239408f5086380e8823d410c61c85061383d2400ce0c37043a8307c34820b410472833ac0c5604b3041f86a64077e07330e8886bc419e20cfb0467818cc11061d550da8826ac01620f6101f4879d4388a09810350812441422078d05d98151e186a084102a387fd20e670cf300db82c9c3aaa1e75060b86d440e66039300f18013a00cf0067043a8009e059200268033c115400ce0c5b05674019e34820af70033812cc035e0913032586fd410a20cf10d4c875541aa200df03c8819843c820e610dd0832c404f2016105a48742404e60b128613c32dc15ff0aff043a4042e0fc60acf04408042c005d08c38489800bc0966064a857fc2e840a420aff03c9830dc005e02210e108260409020c21044081f8c11860c268431c2e8c05ce0b5903a08072c14370385050d8218a039705930265434ae14360c3685d1c3ee405cd03a3842081c8a18b70b59057b80b9e1a5e06710d388175c374206b10f208380407ca0e41038c83384164206010173424ae06d21af5052b407fe174201ff0140824ac13d9072f8d20838a43d020d210228833c406510a578ee48074414ae066903978325e16b2068700ad426ae168203bf02614056e0a9600730d2081c043602039104e88056c0c56088304d38744435e20cf107b080fa434ca09810350812041422031d03c6877c41d220bd104d58021c034a1b91055d82a043a3a0c97068e8098403320c5a81dfc080408e203bf06088322407450a5f838087a043b02098101c08088417920a810f4c804ea0c37061b01f741cbe0d4e080b03978297c18bf0b4102698338416221e410730832c402c200b1057f8317a101f0a1105e4809840332013a862fc317c094a0c36862fc690408fe04b300ad8214419e2086d05e68055e3ae201568397c11540cf2072f063fc03a412d20c7e8397c33843c820c010dd0832c404f20201016082d040e5e00b1062f8307c13cf00010213873040d5207828397c15a40e5d))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1705a9c3d243d920b528671c338c069f034f0d464338e0f3202e702fa812941c5a0cb7060b83d2413120b538724838e406920bce83a9c2cd403e202f50f6c810fa17af072d05eb81d4c1db10d2f87c0834ba0f4707a30451410fe1402043f05a9877d41bea090104e08338c3e4a022703d982614189e068900eb80b4c04021f11058881cdc1c020e6105cb8337a0f671a410320806240f650ce3867182d0216a70b530f6880b9a16a71ed10427c6904109e0227074c82d4c10ea0641045382bde1e920af7046f4089e3482014b04c4870a40c82023901134213e109e0e990591832dc11ca0ae3023a42c8e1e920b23022a8307c100e0c1704c480d2415f50b238d20811d416460a6a8427c213c1855034f86158066c0f471ba10358813ec3c820e010128818040f45043f83cc87b44087d02d3818880b4c069e0d03045f410fe34821ec9021f877241806017783ad876640965043f85a08218c3e4a0ce386718319e18ce0e41003c879041c020cb10f88807840622004100e083b24087d0ce387a48338a18070369041540b0e140202c10772834143bf20df905fc827e4098a01f90f7c814141df20905008286be43da2097b84bd82d6405861cf90601830ac1e920af305718080434820e05016481a24183e017704f0834c43dc21e4102d083804180208570d8c824c403c20001067c87224047207e102bb82d8c0cb6021f07fc4300e34820c03070283ee40d1202f900a5808e4183e0cf9042b8790413c201768601c69040c820197059980be205871a4103cc820ec3d9202c30695c3ee41a560e04841dc20ec1c0a0fb9060180be40f26075a841dc690412920c4684bdc25ec39f2083b0d2087b243da2079a85efc2d0417be00b083cdc0804188e0e0503cd83814105e0e49027c82d2c15be02f8841dc69043d9202c30f68820ec19370e05064d83524156a09130017830da19370ab500858326c156a09130461800bc17d5083b822a8307c15bf0adf018880cbc11f609ba8161c20ac05f1097b83cc8270435ea097b070280b0c131206c10060833e409f20ad700cb80be20587020b002183e0405f2018901ebc2b8c0295097b822a81a24105d022781138161408ea074706c280e14130a1d8504e086bd40be50227810082d04044e0dc104bd4089e1fca1ded0092818740a0209c1011381c6a12f70201016082d0412f602e5021282094004a0fc500e286b14158a09c10d7a8307c07ae00010ee88206c3d421e41016140f5e14020c69030080f5c0b420e01015c80f843c02083a84bdc280412f607c78e528229413821af503e3425ee3da20a010160823d412f60d250efa837d40eaa0b6d06778075c10a608bb067b425ee14020201060b829143f2a0445068d808ae0456097b050c818bc1a15014b803b81d2c12021cf90452811140a0201c50ecc829cc0a2f00290373429ce35ea0a730f6881c0416820517033481b9c08aa0cb707a48305c05920c1f0391c18ac00e61e0905c8874a41b320c8705408790405320b21031d8110c033f006905d34145e0a2e06e78255811d20a2f0cb702a5c3d24072209d102a5429ce1742070101c88274401da04ab023a820cc1c720cb70235c1ebc38720f4903f0811ac126604910039800ac134e0a7307b080fa4130206a1042c87c1401c20517074882f4401de01a50dc881b9c15020281074e836b41e09051785d081c043c120b910d648366405020a8104b28145c0e3a0b2883a5c0b04168209c1059980b943a82002507e28139435ea1d9903a581c3403a20b9307a48701408e600730f0486a1417221d29060f826fe137e0c8683a5c0e4413a20669048782e4c0dff0f4902a5c01cc0a96062b04d3824cc0dfe0a73834e877c413020481050886994023e013b053986d84353a082682efc75a40bbd090f8014812ac35090b338d7a82ccc121e01d10500808040e96019f0391878540c2a0a450fca87664029604ab04bdc18fc153a1c4902d0838040f2a093104c54052e02960d0b04bd811ce013e052080a5c3d2403361ba10f208286411be097a8391c28040e4605138e5281f1e0f8e0d068391c2804058205f30d9282c9439da1d99039187274380a1e0903808144c0c5600ef0d648366402960a81008f87a6434b2047305084144e16820f4904498790439a205130eac8212c038d09d7822a8275a0e47066903914027e11be009f001d41c8e0e46056900b4808ce046605128107c0cac02d2020e802dc380439221c49002d4161e04021c890d8a8161a15370c2b054d8066a033f0fe50ef680494033d074b834481b04018205d3058f8121c0be6031786c280c5c35c105f382f98250a121f0a01016083b941bf20bf9066281314118a01d1048781a2401820e05027c80c5e031203168487c080434820377022a8250c1e92082f060f805dc16b202c904f0834c43dc21e4102d08380409660c01042b82d8c3632093100f08000419f20ff90e448196c0fc2021f81b0809c40d320ed104094027e04421c2104c0812041842088103f182084013e04208599c280405820889059983b943bf20bf9066281314118a01d1010f80dde06ee0e04810fc11540d12021f00bb827841a621ee10f20816841c020cb106d086c64126201e1048781d2c0cb60a4b01384087e0592082e8105c082c05610b3385998087c08aa0029038183f943bda0125038d8086c097507038ecc828040e061e1504bd808ae14321c490f208380437420cb100f0808aa0e070a01010081c0c394a0ca50062809aa0e070703020f832da0e070a01016086c94164a1df506fa81d5416da070307b681ebc17de003b011080a7413020381071482c541ec20ba50248800ac00970ba10d2081d7c0fc20d650e3082bd41c2203a1002542fbe17de0a69024a819ac165603df01d98790404a201310342814ba0767052101d98187c0005066b8164833bc0cd50bef85a082fbc19de0b2b015182c1c3cc2004100e08264c11621eb1015b42cae03ae0b2b066f42fbe0a42093301ef8124417de1e410e6880ecc39021c89053342fbe1742) (ReplayFast.packedGroup 6 0xab78d20832dc0c2e0ab7054d8013407aa1c2901ef8140a156f061b052bc6904041a03d50f648295a0c2f061b0fc641ebe0f5e1d250fc68186c196d0a9b83cc82a6a0f5f0a01016081ebc1616064f0f20832c40c2e1b250592814943bea0df503aa82db4156e0c47067d824020c2f020105a0832dc11460617040b87ea40c0a00b1015f8165c366202990608818ec0662019e830bc69043d920239023d870e20f5f05210d2080b04168201e9018286d440f5e0cb7030b8790409d21a79072880a843d421ba10658809cc084e04190451873040162016f014c871140b2e1f9d0f648190c03aa05b103ef4165e0a4205970e408186c07a906438321869020f5f05210d2081494188e1c81048080824132a088103ec826040d42048100c083d8435421c210dec8220c023e04a70494808e43dca02e903d78114c3c820251050c827840e320b2100788196c189201510644809c4122a1b6d034c8212439421c988229c2d04180204e90f50832c404f202730229802c419121c450db68188c0b620fa9034c80efa0f5f0b4103c887454096206610f20816841c020e610f50832c436321c4901248058401620c49032d8317404e2040d040d433ee133e0cfa8585c080404a207910585803c2133f1ad10fa48267c057d0cfb8d2086c0419f60f6d0e14812440f5e03df04bf872743c120b0f001d808843842029d03af8260409020381022e835941c520b1507b081e740ec20ba50015808bc00950b0f829086904161e062b04578720411a60b03053781e8401e21f910db6422be11f208ae8581c2e8404020b410e76829bc01e2013100a887e4415a21b6d00008000c18d20c710f208168418220b79050c81e4416421e55023880194160600b10f58809c41da206990594819940502016504e7826041ec208ff0441802da139f1fd506048273a14df0a6f01284234e17421a410d808234c0e6209810508804ec07d206a1028881e34195e045d014a8171c0f1201f284bfc03a4040200010001831a43c8205a1012882de414320f0d04f081e443caa01310032879840d0a097f0569433ee04020cfb0f3081e440cc21e4107308265c00050cfb867d81ccc39390cfb8100819a419f600cd06698000400060c690f20816843e6a025104f083034026200f10d34829041092049d0560433ee19f6010901008334c000200030634879040b420a190f2a8199a19f70201067d80004000606010638879041c020c110e0c875e410ba047105c3433ee19f60b7680f3c69041682074b002e87e7402521c29011c83db43dca01e704c5878340b0e1e6102028042401620cb10f208286438321d790ddc82a8a0b0f0201033083984132f024904cb4262e1682098b06698161c3ba2003f07a48253c13c50cd381008000400061e410f9a8094407a2079100988798434d20d5102028290419a61eb101e94262e060a1b51001f8000c3c821f3501288262a007f058707a4800fa03cf052105a086c040e661c8902c380ba41e92003b07ce825a4112602210e108790413020481065880bb40f3a088103b0802c439021c4507688098401320c3500208079c03c208d1002d41cce0e6600e900018790404a2020f00984300e188e1af500e8810fa188f1a4105ac8311c130a0fb90f9287b240f26075b06014311e34820949067387c94094a0c028673c339c005e0c470085c042c1225015b80ad8052a079f01f1043183a62109f0ba1038081c9438da1d4d06a681534348a094d0446872b4399a0bed0dce807440d6706b305ac817cc011a084f022a80f3c0e8201ca81e7c0f3c3e990a9f82c9828ea079f04a501e74213e34820a2d065b809dc05920f49060f87b24109e061b830d81b0a109f0b41027b8756415320d1703c281244029a0e4901828260c13021b2903d18060e1fb202c105a083b4400d202a900c1802540c760769060c41e8e38321fb103b3c79040b420c010f288249a1307052105a086c04173a040904048216414221e91013083fa410320f9501ce876741b3a02670034815c4190603ec868bc345c13020982868bc6ca41a2d098385088047c16c203e9035086fc41a2d07178d80818a40e2e09828587c6ca4161e1bf08359c1acc0ece0a2d03d180b9c109e0807825287d320ecf0cb703b38305c100e013f87a487d3413120e39018880d241d6a013e8359c1acc05ce1f4d0ee482a7c182e0897872480d24029a0ed105c88124401920897001c432ae1742052102ce83dd41c9a099d06c681d34069a0a83065581154196e0027060b8307c100e0e49071c80d2414be02e30e268195c033a09cb035b432ae385a018906558198c104f1f8d0380878241266062b00778366405360a81014c87a640c760ba7061a83b44104e06d1012d800aa0a6f1a410678814da0d6707a30427c0b9c36ea04f5004682d4403aa0ed904274044e0a421b010f4e81b6435b21c8d064681234111a1d2d0fb68332c0f4602d884a5c066c374206b1027d8098c3c820e0101dd8094419c2060107588015c12950ccb8d2081e643d9202e704fa877241996075b0252802241b02062d04c08305c17ef0b150724838e406920e750f1c8124417ee0113010281aca19970ccb0ecc8305c136f0e49071c839d43c72049103f081aca1397096904e54332e0c5a01890655870140cc6033f810086904058201190f0480cfc3ce20ccb025483524168e09b7073a878e405c2057304a982e440bc61d29008686d4419ae01fa82b9c1c040f920df104c080e0404420bc902b94332e199602db0043837c43792019301c080604179203c904418348205b70ba1038086b241b320a81037087a64050205c306c08108413020a85016d40cfe0e02033f066581f6c1722029b06cc82a0405321e99031d82e9c186a1f61066c80384130206a106c083444061507db8de48064c030203c9022840cfe348204a906a481a040792033f03ed4338e17421a41038083b540b1a09cd0d6a806343d1a0e8d03468338c069e07990173817d4044e0d138716825243b920189022887a041a261d808113c6904196e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfb503da80ed43b6a05b504da806d4158e01d5045181a240182026303df42b1e0f3208d70563804e4196e0e49071c83d240b261ed50dea82cd40e02089b0315824cc0fc20abf059680694049d0ac7822a824e41d12062702c982b1a11af0c21005f8235a138705210d808270c1bb209d903968330c1db20bd701168210c16750bd78380832dc1c920e3907a48164c34ea0b4d0f6c82f5c0922075b06c081604130201810d9483d841d020039044880694120d0cc3845181a2404c60cc284e1c1c04360209c30580875d41aea030100ba8057400260b5100978250a00270799000982e24196e0f4902c982ebe0c360bae8009c004c06d21dc90252809ec0cd2017301d18340202e71a410444833c402e607d1017083f440fc20de105178239c03b60ae106904004e108601f080b9c69040e6204910f448138401f2017300094270e1386008b03cc8218a0117008b042181bce1d32087503798250a13870369049581e64128609c303a5424ae1256014b0521811d4196e09c387a48270a179f0ba1038083b540b1a1ad500c687a341d1a0ce305ac8193c13120bcf02fa8210e0b26084285e7c032c351a1dc903f5838b41c920e3905e74032e348206890360803041c5a00cb014682a341392078e813dc210c0be60f49013d4011e3d920a2b84958218a0c9f1c0503dd82d64188a01d70316828b4045a0e050d42833d4385a0139071682e24087d07bb838086c040f761e5d01c6876341cba057506c6876d4120a1f0106e2869040c9e0b510f64828ac03ae0fb9065b83d240c36027a8515c2e24145601f10ee481294008e04e301654011e3ba20bb107e88011c3aa10a2b8100828ac168107bb85d0808043482070105a08047c1a0a0ed502c682634139a1ad500c6824943d1a1bc5032786a343d9207bb071681fac145605f483f5c14843b9204a503f5811420f771a41065b83d240f760fb10ee882ec4051a065d03f0821440b9507bb827181eea023f05210d808047c35b21c8d0f7c87894178a01130100869041682064f07ec80b643d9206b3031682c2c13ea0a2b82c980b2c09c600690302828ac00810b0b8ee481294059602010d2082d04172a04e304b482c2c3ba2060505d88790438b202d10e688214419a20653034c839a20d6702010d2082d04196e0f4903dd82e5409c60069052a82c2c08f6060505d8879043c7202bf0e2c8394410e207e102b88794410a2065101d88172c0b421e7106d087ec43e2a1da1073a813840219011f85d081c04023e07250e36875341a9a054d04a681414395a03c505f686e740d65011f829086c04023e0dd904ec83cb4175a0ef9071287714365a0c8f00eb83ee4196e1ed907a48193c1db20bff05eb81d6c1b021e2902c0826040d4201810f4086ca41ec20b1907408220c04ce07bb830d81eea04cf0b4105ca8138c12d2047b07d882ec412320b4d062c878240fc205710133800e401ca1a5d03774323e3482022d032082d040c9e0b3b02c98097c112602cb0f2082e5409c60069052a8700410e21dd100208323c05e50b3b859d87b620c9f0b41045182a6c3742064f0f2082e540a5d0b3b859d82f5a0f770a01010081eec0a5e093f0078804c43c821fa9024486a44128e01ba808fc1c043602011f061281fa437d20355077a81d341b6a010505128280404021a4107688232c196e027707a480bd4167e0c0703dd803c402620489030283224352209470200870043c82052f054d81a1409ea048b0f648128a0f7702c10128879443c8205a10dd08109c36321cc102e081aa40f750c0785a0825a4172a04e306038193c3ba20bb1001c8228c369a012301ec86fc409ea02df032b4232e04021a4105a0833d40c8204ef016582e5414aa04e3058583ec43ba206050f2086d34057e0871049b837843ca203b1040481684119609810e7a83084054d02cb8165809443ca209310124879040b420e01073086c643f720b1104e94047e023e02c30fe281f140e8e1a8505c98288c0de70f49057981cfa05870b41016180b2c04a21e5104988092436621e4102d0838041cc20c11060086c6400f21fb9033082c44066206f304e9801a4150e0041052b80c4213a7027302e080c44153e1ce88379c280405820f550d92874940a4a0c03021f81bcc12010a5782c9873a209c70b4105ca8138c3cc1011f850080b0408aa01d707dc8047c1e920b930161807ac196d011f8500808041682011f03348295c13a601e9030282974161602bf0f208794412621b3102d480b440b420e010608825e436321c4901988170418920069003282e9c374a1df504d483344133d09d3816582d043ca2024902d0839843632066104e94295e14ae0a01010080b0416820a4705858193c3c8208710271879843ba20605015f87944366205a1060887ec43632033102e08139400d20a55016180ec4174e00410f8a81da403d61cc08271c138c0cc10a47816080c14148e093f029786c6405ca0766852bc2d043ab205c10d8c816843ca202ca808fc28040a4202c1008f806d404ba0a5700f5c6c94164a099e852bc280405820a570efc837e417f2015504bdc6be412f50a578d2080b0416820a570e7281094104a05c50272826940e1a01eb04938207c358a023902bb81e8c038a075b00ad41e8e0aee093303d182b140922089b047c8205c3e9203a3015f86ce43ca205a1063c4205e1742081707d88774417620ed10d6281b14165207e101f5820da0f47020103d182c2c102e1e4107d8877441d2a0bb10768816a439a21ac5036281f841026069902ef809c20f4701e90d6887d240f46089f015f821ec118e0250843dc280438ba04c9043d872e214af0cb7030d87fd40be60a568091c048c348103cf81e786902023f1a41008f80b0c0f5e1f25059a80d343fea0a9b01e7c3a643d9203ce808fc1484348202c105a080b94084a08250fe281f143902020903ec8260403020f610dec8047c094e02390d6280ba4123609278f5080f843c8205a10128831a4124d07af829086904058607af055b874940a4a0f6d0e40870a407bd) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df906fc82fe413f204c500fc823143df20505077c82414020a097a80f5c07ac12420d450ef6804843c42012507108188401020a2100cb82f0c0a01019780cb8228c0a821ba10f2081e440e360989034481b040182070a80f5c2804040201eb0f0a805140c8a018503a286914368a034505a2829143f2a1a55011580e14145607990d20819040fae0b5900c4834bc390907d783eb8001c390a07b700a54001e0e820d2e83ebc1f5c000e0d0f014b804c411261e41032a86e84142e09a100f0805840b420e01073081e5416621ee10330809041182088703fd869a2110f02c105a08221c0d0a0a310295873043ab207128687c343c0d8207e30fc28200c11b507fb80b481fea14571a410222825241455022b8d2081154045600470222408ae0456063e80f5c07ac18060ba304c4869043d921a410320870a40472002702f9811d2004f0027010082a6c08ea1c390306832dc183e00010600818043c820e010f9a8094414321c1903c8833843c0201310361809fc14021a6905dc81194189204f7018282e7c0d550a9b81008065c11460a9b04a186e840d62094b0f2083804180a0601000082e2c39d10ba385d08148417460d5d02ce83dd40eea055d04ce836340e9a1c0501f182bbc0be61b7504e38072c0402036902528297c385a0cb7060f80004180206010f20838043e6a02510e0c8780410ba00f100988185c140207010334813dc04fe1f91054c80dd434d2019d024582ee408ca062b064982a041f421a590f4c81c5c04450c93816080e640942063b00728203409c20b7501828324a15df0aef0500808043482070103cc832ac08aa0cb7060f83d240b260001003980d3418020601052f879041c0202510f00818ac01e20131017787e340f860685020080dd402e20cf1029b82cea05df07010f048021c04fe0d9901ba814dc15010cab84e3801cc195601cb80e580d3216770a8106908128403390cab81b48297c19560b3b017787e3216771a41038087824010e0b3b01ba833c40a6e0d2104ea818ac15010ba385d182d6419c6084f008981d4a174707010d8082e8c03ea1ef503f486fa41e9a0dcd06da870140be604f501738271c167d02e781738271e1e9204ca8173c22441ec203e905e480844130206a101c0806041b021bf10ec0837c40c2202e7017a80bbc138e1acc8173c0b9c1f720cf502778245a138f02010d2087824010e09c705f38352419e2030b05f4833d411e60c5285f3c2e840d020d2101d082f9a174705210d8082e8c3d3a06d90d6c8723415b2048d00c6822343a5a00dd02f980b64380a0ccb00e5808040e02039104fa877240bc604a503ad818b41b021e2902c08307c130206a100c0800040c520cd90fae83d8435420e8106008180411061e410700809443c0200f100988054411a20acb008c81a14021a07110fec83d740eb90acb8380809fc3f22010d0e2c82b2c03bd05e381008178c0c5a0cb7060f80004180206010f208380404a21e010078805440cc6027f0fc882a4c06fd05e3822a80bbc02321e09026581c5415260b3b0086832cc0bc60086859dc080411e600010568804c40e4e09308549c690419e2085100868716404de1f910d6080afc1526041a85d1c148436021c0505d18376413b20bad0f46872b40e5a1b5d02f983b6405de091902658164c3db20b3b0415878240eb61f0906c08260416ba1b290154800e409220b8c85d1c2e840e020ba3065683b540b1a1ad507468098c351a02ef010086904360207eb022a832dc183e0f490000830040c021e410700809443c0204f7013f82a643aba0cf102c5803920fd70e2d03f58072c0be907eb8d2087724094a07eb0228816241a7d026381008228c153606b1013180d741c021d5d03008032c00020b8304eb838b21747084f02f982e840a420ba3069c814e41f6a07b50eda816d4136a01b50f5a8075411ae0597022a83a2412720aa702c98189a0b2f0139065b83d240b260b3502cb824cc05ed05978334824cc1686059685d1c2e8c08aa0cb705c583d240b2603cf05d7824aa17470ba30515811d4039606f30521829ca17470b5105d18072c079d0ba381b48772405de0ba302654300e140202c1039283d54364a0b250e9281494124a1e25071287c04144a1df506fa81d5416da0c03021f8240416b203d705ef800cc3e4a01e703eb8261200670f8100198390400f21e410700830041962093100f08298c01e107d781b481f5c166501e78100811540d120fb90f928079c19f6000302a486e540465000381008000400060c710f20830443e6a025103c882c8408e201310399869a414d207f5051f809c217bf02010d20826240c821c2904c283db41f721f2500f3833ec36a203050f068000400060c710f20830440dd20b21023881ccc17bd01eb85008080405821c890d8a807ac179d03d78d2081d0405921f2504c28190407ad0bcf85d081484179e0d5d02ce81574133a0d8d03a680f8c0c9e011e81f1c2d6405ce034901a64047e380a011f07b880f8c1086034d057781294385a0cb7030d87d2409ee04170095802ca07c7084301a680f8c15df05f30dba40f8e0f321dc90655801cc07c6061b065b82bba07c71f8d0f0482e4407c61d29012887904190d0bcf838086c04179e01f50f7a81fa437d20ef504ae83d341b9a0db5054f8193c0d2d0a9f85ac80b9c069202f4834bc1a5c0be604f4834bc148434821c05008f81a5c153e02f50ee482fec1ec203e90108826040d4201810104814440c221c810157833d41c921cf5014881caa055f04ef015742a7e0a4202e702c982a7c1f72025f0d66833d417d204ef048b83084184e0d10834bc2cfc1e921dc9012f832dc05ea0be9067a82a7c37f207f9034b813bc359a001f003383602179f05210d8082f3c109e09c3036c86b64391a048d0e968044c16b2064f0101817cc05b102038421827d43b921c05008f826dc3e921ce9015f8080c3f7109c384e182d640ea702e70ecc81d4a138709c30327c26240c9d09c384e18193a00cf0067052d4270e1742052104e1834e40a72) (ReplayFast.packedGroup 6 0x21b0e00414ae0eb21c210350812043542033505aa87582042f01d1034342b3e39020acf013041fee140202c105a080d4c00ee07fb066282314042d07fb809e8343e10ce021783458211a0d0f020105a08370412d2053d009e81e0c127a0686825fc12fc1721014b834581e0a0dd70167034541a1e027a1e3d071e81a2a05ff097b00784053e19e208448345c134c0d16063d00a741a2e140202c1035181a7c0d1602ff0efc837e417f205f9037c86be415f206868345c2d041ee2063d00bf806fc0d16007f036081a24164201e10f208380409d21cd1053c832c404f200790fdc80fdc1402020105b8817241f5206790074800040a4e04010e7487ae4007a06ea8343c25a40402042f05a0802c419621e41012882de43832080503c882c843af200370020819e401d2032b00b486ee4059e1b390e5c805e4147a01308167c08043cc206050e2840bfe040202c100bf806fc0d16007f05908268403c201610f20816841c020e610600813a439a20279063c87b843f720661017f873040f8206af016086b4412d206730fd48149c1f521e79016740bfe1402020100748000435a20969033c819cc16e21fa90f308149c05fe0401073c81a1c39d1068b834982804040202c105a08756416e205c9033780704164209a100f0805840cf200e90f20816841c020e610600813a434f20e510438816a439a20a79013c871e416620da10fd8831e403220479043c87124047a00790fdc8198400021fa907d48149c0802068f010080b040d160fb9033d87b040f7204e7070c86ee4076200b9024482ba40ca21e69075c8052a0d170a01034582374177203b90edc873a40582078106dc816e439821eb90fb4826e4042d068b850080b040d161e61068787b040f7204e7070c86ee4076200b90574873a40ca20eb903c08221e0c8e1c3d014bc72e436710d0f81608730403721ce9010b87ae20d1702c104f481a6c140202c10f6081ee41c321bb901d8835e415d21ce902bc83ae4387a078080a5c2804029608dd03454052e0c8e0683055c830f41e7102178100879840cee0cb9019c812e41172067f03d480fcc087a0f388343c28040482058f8158820f40faf003d020040bfe10560241017f874c43671014f85a0810cc0bce014f02ed4038e0e021e8101e482604030202210de482a04034a0b908567c6f64030207d880a7c2dc41682042b0f208094412d200e90195802c43e921c51061180294029d0d2f8334834bc159e01d10071428ae03360fdc8071c038c3fba0a2a8071c1484360206d90d6c82b64072e05fe8515c28ac01c504bf86cc82a0201c70fdd01cbc066c0f6e0396861dc30ec38a10a2b85d082d04072209d103cc828ac0d620e010758816ec0d320b7100588038c153203cb02508748401ce04bf0d2c87a0411920d6d04c081a8409020d810f0e81fc43be20281070e81f741ea21bdd0704428ae05820b41051582f740fae1cc101cc8039c1f4206810f40826041b02069502c782804174202010290870041802043b0fa483144000204010304817c4390202810e90801640d0d07d7850082e84040205210d2080b04053206a90073809c409420b2100b080cc41a421e410730830443d021c01060082c443662098103eb8150c1b021f49062880a3c16b200010200804c40c1205f105c987204050203dd0fac8162400bd0a2b85a081a6416e207c102ad808040a421a41016082d04398202990073812841a4203cb0f4082a64130200b10604832c408e21c990f20830440f420a2b00f74038e17420b410358838041d6200b1054c80f2c09421d21025f8038c3d0208c90d2c86e64130206a106c0878740fe20281070e83d44042d058f8f2081ba41642058e83dbc066c000f01a704bd434be1a5e1f910eee4017e1142005e8697c34bc16421e4106008036c0fad0d2f80e8828ac3c82041b0d6087772159f02c10d38819c439821ba10358870443c820e010608809440c020411006d8065e032e0ace82c7c09c40b1d0a2b8500808043e6a0251051541f5e1402020104d080cc40b420c1103ca86cc4145700f10115c71440bba070b85d4869a211470b210f2081d2a1787036f00e04065e14020c510147810041bba0130861dc280419c20b110f2083984380202d10e6886e84049201610668803c4073f036f02ee82dc408020edd01cf834a2159f0a010160819c434e21cc10dd0870443c820c1101288104438a200f10579c1774156709dd02004053e14020b4100ee8094401e207bb8f6e83b740f7609690f34802c41a52046902d0809a20f77020105a086b4400020c710608811c407ed0c23865883ac43c820e01012887804172600f083a5c2804380202d10e688100419a20edd069481724073d0c1f8e008780408221e4107008304416420eb10e08808ea063f0a010e00832c40802023b036e80c7a1057082b050040c7e38a20331018f425ee14021add056e8100217270a01016e873740801005f821082a5418420981034a41a1e35920a948415c337409ba04008167c0b3c00c702b104f087b843c820e010dd08078400fd02cf850080b3c00fe1ba10e0887904182209e102088018a059f0a010590807843c820e010e0087b8400c70401046e82302002f00170e104341e13020d8080f5c07443da208f5003b82804040201eb015287294354a0f45055281a941d4a0f250f5281694004a0da505f280154003a0d0701288794412621b310f20816841c020c110d3c86e8416621b190f70801e406620063014286904059e1d99045287b24105600fb03434018e0bae00628167c0b3c0336005e80f5c690405820b4100f580b94384a0c250e7281094104a1d410fe283f140f8a1bc505e280f143b8a0dc506728171409ca0b9307a4825ec0f320f8104d28307c0c820189057181d2a183f02010d428307c0d120c2305ac80b240f76014f000041eee391207ba84bdc071434821ec904bd86a14156609a50637820aa15670fb90559425ee08aa097b01b482ad415e60acf061d425ee134a04a50415407ae140202c100f583b941a0a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8706354248e05820ce10f8882c443c820e0107308300405a21cd10dd0809e400f21da500b08070404e206a9049180b0409ae0af90209817a209af02c10e6083aa4040204d70d6882dee16f600008625c312c04021ed100eb82dec116d04138f688104a127702c103808730405321ad1069482a043a520a7d078240bfe040202ff04bd824ea08df0ab302374283e0bba1a6884b1c258c398103078f2482f7212cf05e104b342d9e16ce0b59009e818f400ee03070507425de059203dc8183c0804362a06090183826240d1200c1012f87f74037a097706de80ef40b7a03dd0ede86904178e1ebd075e80af4137a1abd039882b3c157a1e89029081c0436020de104d983a241842098101048216404420a1104598304a13670ba10d2081c041a9207e30104826541102027d04c081a84090203810610818a416320c810e1083f3412720a81005e86c443ee21a5d00b283e94050203950e3e87f62159f05210d2086c0401220945056742f1e3d7a05210d2081c04178e0ebd015e826f40e621e8904d942f1e1d7a09bd0d2080af40e621e8905e3426ce13661c8103f186f8412e60e8904c083444044206a102888261a1367070101048220413020481058a87084130f00f9007a802f415010bc785d0869040e020bc702ca81f8c041209950440826040d420481058a82c6419021c21007c803d40ee20a810140875241b5a1f7085e3c3784174207010744830841a22098103508360404420bc70288803e401ea07710540836b405010c1385e3872041502026104ea8304a12e70c21058a83a2418fa0e108183c7014060e0e010f00826b4389201ad0f5687b841d5a06ad003c87ee40d621aad01208230412e60041010083454021200e904c342d9e140202c105b3826cc08aa0077009e8080411ee022504c480304037a0977075e836f40b7a09bd0ede87af43fba03bd023b82d243a120679014980c4404e61e4105908070405f604710608831c4042504778f44811dc17ba0de1015581f8c1d120d110350869b41586020102908097c11f602bd00008722439020a5b051d81af215870609056140aae0412088104c08120418420c810155824e2158705210d2086c041d120c210688826040d420209050886fc439020091056182f2c052a0261043b86af411321e09059442b0e02a2029b00e080afc04a202490f208398419620b11002b411de08ee1e410dd080a6c15850477867082c8408ed09b3803b826cc11ee068901ee423de11ee009a8149c280405820b410670823543e220b1101498094c3c8205a1070083984018206c1043f869e408fa0cb104bc821f43dc201610f60801f4016201c10020875c41dda0ec107e0813040dda0ac10dd287ef210d7091300494266e1dd203108559c2acc14010b87810086c5416f7060905bd421de0d7a0167034581af2130f0987043b42dee16820b7b04c483dc40d120e39072482e1c38aa1c450eac8266c1f720fbd0435869c40825086b84358159a1337099b07a487f7417ba1dbd01de808a417ba0fdd05d081484348207010d8086c840e42063d06de816f4137a01bd0f5e834f41d7a0a81011081d6438420e8104c081a84090201810f4082c54365207bd058c822040ec205810e40809840eb60091030c86af41aca0be30fb882f5401d206bd0f048226400720b2904c8825940f9a02810dde82a5419e20151015e819bc15a203630e2842f8e17420bbd057082f8a133703bd0ede8266c16b20c3d007487f740e021b01031e836f40b7a09bd00de87af417ba0fdd069e83af40d7a1e09023186af4157a0261050881d841302048103e4832043842075b025f4118e3482046303ad81c3c17b609810f4080a7c0cae0cf10eee80af43ae205c9013742f6e174205210d2081c043602020904048088414221c810130802440c320d650fb88151415c20a81014086e3400c209650fb0803e4397a0381065e41c3e348207010d80802f40e1e0981011082844150202610dc6801841aca1f610070812f40d4204810464822f4053e1d1105ed41c3e174207c90d9482e44359209910140825940b2104638290869040e021b0106c0878a41902058104c081a84090201810d94833641632088103b083a043902026100488186411320b290231802f415021b8d003087d8208c707010d8887dc40f9a0545054086e343ec1026f81378097c3f22027106118118a1337063d04cd8020a10d70a0104cd8781410d50b87816082e1c0b8a0af9010082d041752010900e3802c43c820eb1012883804026207778f0082e4a13370ce10588879041cc21c01012482e4c13350b87829e82e1c086e02c103bb81dae0a3e076b05ad807020eef0201061e81dda170f063d053dc042404950b7b831e814f405820b7b0189c2e4c3e7a02dd0e00878041e7a04110189879041c020e610608809441e1a03d10e0c81e4416421d79053883ac40e7a1c110145829ec04e206a905c3803a40e1d0b8785a0803343c1a1e6105c386cf43d620b3d060c41c3e010a03bb056881254165e1c510f3080cf40ca10a7b8074829ea146701d105194104e082608fb0387828040402031105af82d04137608c50faa8175c37421e41012881c64026205c102078085a1467053d05008080411ea0a33071e818f400ee013d05ee824f4032f05d70dd081ac438221e4107008304404a2060102088065a0e27095505e8878243a790bc38d60802e41785095787f087f04014500a780538726212cf0225043a4131e16820cb1026381464016100d784bd828da15670ddd0559425be3c820ce103454258e0f8201c084bbc1b041a790987850080b04164209a100f08058406621e4102d0838041cc20c110e008271418021a790728821c40caa02d10e6886e8419620795059887ec40a621b19043c871243dc200790fdc82c44366202410460801dc3bf2098705008080416821c550eac8315411621fa9028c81014062209770500808040582045504b182804040202c10f6083c640462096f01008194401ae09670fca8255c15d21d69010b4086e3cc2) (ReplayFast.packedGroup 6 0xb6f04c48252402fa01e501ee83af41a7a002905ad8305e35ea0c1685adc0b2416b602c105a08065c3ab20305023d818ec1ac20ce902b082e1c08820569010b42e1e040208f505c3814bc17260bb704b78790418021ea100008774405d204ae84b7c280416821f350128870641642013105d3869a4367a046505dc8306208f702010160820340d52076904b4823d4170e052f05c9811ec00020c010f2087cd404a203d10e0c81e4402620c190f3080ae41aa203d280cbc065c08820b8704b7818ec3b82014a84b7c25bc084d0197847a82e1c09ed0c0f829e878f43cfa013d0607818f404870bdd0fc08090a181f093d0d20818f417ba05bd04de876f4181e0fb904a480f720487093d004982f7211270fb901ee428ce181e067d05ee87e04012607410519838f403a208928607c074411ea0bdd06078024c16b20741071e80f7404860197045b4090e348202bd06788090c1e9208928121c090c0fc6006f04898341c18410c0f87dc8024e012606710d388175c374206b10f208380419c20601060742dbe06d21af5007dc03ec03a20b6f033481fec16b20687065f819f40eb6008906c0832040b02098102408060419b207610740838f407ba070105a086c0405920ca70687830d410821dc102b480af40c76039905408041c034a1f61073e80984388a00b106588790404a20719032d432fe197e0e3d0687432fe10821dc102b4832fc3482039104e8818ec07320e3d015e833c4196604c70f40835b401c60981024082f441b021df107488269a098f007b0eee8131c0d150cbf865f80e140dd50cbf871e8329a0d0f04550252870140d0e0841065f81a2c0e4e1f10865fc6904197e014f037141fee0d4e0e3d03fd8075c168204d3067082c443c820e61065880584016203070d2080f74094a0cbf048b81b8c19760cf10eee80af402ad07fb833c831fc19c21e41060086e8419620279010080b04168207fb00588248c170e09e683fdc15a40ff50b6f871e82dbc194e0715051b8255c16b2025f033e8129412ee04ca812fc27ec14020201011f8143c04be010f85908268406621e4102d0830441ca21ba106d086cc4021e0509046e871443f221f49032882cbc0001010f818f80a3c1145095781638255a060f030701ee42dbe16de04a501838043a19770c2105c08260407020d81011087604107d010f8d2080b04021e0299031d8358419760d49042887774034a09170fc8834440b86043b035083f840dc21e410004878c404a208d10e284043e021e1a4103808352412260a81035e836643c12013705c842dbe380a0b6f033e81d6c1b021e29064081604130206a10240806040f9207090d5081e9434fa0761074080f74045202010d2086c040d7a0b870f0481c4c1c3a053300008300411e61e41015e8094416420cf1015f804c4088601510fc88234415321ddd0130832640e020ed101dd81b440d321a590053414ce16821b010d6887d2401e202510d9887904182204e90168873443742053301988135c19a20a99003482f0c06de0d3d013082e9c3bba069902b8824ea16df022905b782c8403c201610198879041c020e6106088700418021fb9058886cc40a861ce9010082e1c172601b285b7c2dbc07ba0b8706a18110a16df03dd035e8782434820b4105c382dbc07b60b91061d8110c3ab20d9903ff8214419e20b6b063541ffe040207ff0000830040c021e410700809443c020b93013f80afc057a01510121834ba0fff070105a087d2435a20311003481ffc174e0271064183ec43ba2063b034c877741a7a029902b88039c0a560a8085b7c08040f921bc904c0806041b02022101e4820fc3bba0b6f0340834840c6e015f075e83924182e0c2305758312c00010b6f8d20833c418d60b6b0611c0804184600010600818043c820e0101288780417260b6e8611c2d0419120bb106118086c12150c3b81008338416221e41073083004049200010fa4830ea01f70f49007d8259c07ba0e3d00148329a12cf045504b3821aa181f01d1018882a5c02d61ad10100838f40001009381008024c01da0af101af838f4181e08ef04b1c0b0415661c0102088790418220b210e088258a058f023f01638030a181f0c0f0497c24bc16421e410e0082aca125f02c10020807041f820ab30e00879041c820ce104974024e04020b4106e0804f43da200928683c341c198d00938049878f41c7a0d23008d80b04008201c1043983fb412ae008f816383a843d62008f01884024e380a0093071e8034a0127020105a0834dc038204eb00e8821cc1a66028b0100832c408e21e41060881c6419c20c7102e087e54018609568435c21ac0126001703f14224e146e0ab304498790418021ba101b1811ba116f025f060f82aca03af056903434104e01ae0b66826bc774405d21f6885bdc6bd405150b5b8d7a8329a125f09ff01884331e174206370ec080e0417020cc68061c08040185086b843586902011f02c105a0873040496008f0dd0421ae1292086a8653c329c05920b8704978137e146e0b928297c70043c021e41070081e440c02052e8653c329c09be09578e02808040fee020105a08318c3ab2006900208268402c20331028f816841cc20c1103ca82c443662099b050087144141e00f0809bc37c4026e09570410414be040200010ee887984060a052e8263c0b0416820ce10588879041cc21ba106588131c02c200b102b0875c416b61cc085b5c24f404020b870575800043bba0c4b864482ec40fff0b4107ec82e540ffe021b85c9830f404350aeb8600818043c820e0101288780417260aea826fc097c047e0b93026f8045e38021eb10f208045a18d70c6b0600818043c820e010128833843c02031105c98312c16d50c6b86358137e04020b41026f80c44124600b1061183ba416f50c6b81c78137e19c21f110588879041c020e610e008712404920b93026f4248e12460200860bc080416820c1705c9870043c021e41070081e4419c20601075880c44150e00b10491c342416f50c4b8625803b41ee20689049180c44127a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf10ef081ac43aa20d0102d0838043d620ad107fa835c40c020eb10058800043f521e1881ffc2c843c821ba1033e80dba08171a410d608754410a2067d01db40e7e14020ce10588879041cc21c0101688734437420161066880e7a15e70a010160819c434e21cc10dd0870443c820c1101288104438a20af281dbc0da4045203b700188102c07cf0b410052835a407ce03f305b880ffc0f770a0105a0807740f7503e785a080f1c07ce1cdd000540f1e1d620777870081dda076f1a41033480c2c061e036f0e088081c18220949020882e4c1711036f85008080405820b4101b780edc3c8201dd0f9a80f44164205dd01e386b040f820b7104b8873040ed2031b01348168438ca04690328802c417520b950ed0869a206370a01010080c6c3dba0edd07be80e9c1a520ba90668869a407a61c7503be8168418221dd90dbe87da40ca201e90ed040e9e04021ad105d480f4a0637020105c9873743c020e0104cc8334406361ad105d48002a078f02c1013881aa439820ea9067480f1a076f0a010160816a405a21cd1066880edc09a201d3875483b741351036f81608714404a21e510d98879040b420c110e008394405a21cd106d080cc419a2036f0d6081f0412e206510e6081da436d20d0105c982e2403a60ed101d340ace14020363015981924075e1c5102ee810040576074a8159c0b0405661c51062887e443e921d5101d587904164201c10145801040f820eb10e60838041d420ed10f008340417260b8900e980e9e3c1206d08159c0acc3e9203a705908790438020c01014740ace14020ba10160817740566028103a587904164201c10145801040f820eb10e60838041d421e01068082e4c3f420b8907188074c3fe206a1046480e6c0d0102b38500808040a421a4106c08320413020481061087a040e12088101cd81a041a421e7101598790438020c0101688734417260401066882e241dba0d290d68800040c1201628159c080405821f350e0c82c84038200410d6081f043aa21cc102b883a841dda0fd10680869a409c21db102a481f4405c20c188103c280404020b410dd0877840d621c110f20816841c020c11012882c8404d2060104cc83ac408220cd1010380a3c0bba0401076e813441a520b710d6880aca040f0ba1010081484348202070e28817c415ba1f910fa482d443aa20001030480cec03820f4901c1803ca061f0ba1010086904168208d10ed4836a4061e0303032483f2407161ba10358870443c820e010608809441642060107588104438a2097b05c987e443e920b5105c4875440002094901c383d240382018e81c5c69040582038b01b18714402a21f910fa48754411260b8905c98700405771e010f208380416420eb101454224e348208930494804a412920b7d015d82d4418120add04c08002c1e120e29031481824030e1b088449c08040a42089305908790438020c0104bd8000416a2060900494224e0a4202c100e080a2c008207c10758873041c020ea10f008340412f60d8905a88024e3a4200930f5482604354207650f4081a8409020d2104ca80df43afa08930e4040c3e3482030f00e780d8c04461c508187c690437421c110f208304404a204110e28825ec3f22030e8181c2e840606028702f8810a41ea200d101038340406ae0b8901b98280404ae03630e2880c7c0dba1e4100ee87b7206af0357018f80e5c172503578d2083d2403360b51034087a0411921d8101e4826040d42038100c08302437e20bc90de480aa406ae0a91019b40a1e174205210140836043c520c8104c081a8409020f090610838a43d0207c90d9486a841102028705c480d6c1a021b090304814a4165200af01b580b74063e1cdd0005879043e920b67812887142015f02dd01034095e0be20f5101038340412f6031f01cbc78043c820e01059083ac404750337815d8714404a2034b8f2080d0e38020b928185c19f4061608d1018180d0a030f1b890e8040d0e06860b8900e882e840a421a4102f08061c111205210d2080d2c066e082902c486c2439020397078440d2e0be2034b012b802ba0697034b012bc3d2404ae0b5104bd8307a04af0a0103cc8081c063e1e4100ee809443dba06dd0e2840cde3c121e49019b81a841a2200c9012b830a2066f0337029040c3e3aa2085105a84088e3f221d51042882d440446097a812bc2e840a4204210410807240a5202810d848360413020f088123c091c3c0103438f9e82d443c1203428185c0c0c061502238d2080b0416821c010f00810443c820e01060882c841d621c1100cd808ec008201c10680873c43aa203238550875c4064501d3838481fc4351209810350806041b020209068882a2403a602228185c78241c12070903f8826040d420d810104834440192030b05c487cf404ae0b508185c148434821e49061480c2c061d03038d2080c0c0c820b888181c69043e7a0302812bc772404ad0a338f20870041afa04008607c1a44130207c88031c018c14020c0f003f870441822041105194303e14020b210f2087004146708dd0200402ee0176042085adc15f412fa04008449c22841529009382908690404120c090e4081e8404b1039784c08082216df1ed1047a8074400ee1e3d029e818f4027a0e3d049e82dbc13120dbd0d2080e5c0f32094900be807940126089301b480f741d7a0b5b069e40e5e072e0fdc85b7c7af43b7a03bd0fee836f40b7a039700de826f41fba0b6f05194024e077a00930f5e87f74181d00938f5e876f4037a09bd0fee816f401250c0f8f688303c1fba067d05b38066c374206b10e08813ec3c820e010608809440c020411017f4024e0f321ed10607824f401260243007d8129413120c1701ee4303e04020b41060783704027a063d049e814f41c7a1e3d07ee82704082600db06008180418e21e41070083044164206b10238828ac16f504138d7a80e5e072e04128607c1e64037a0c0e860bc7b44182d0c0f8f688303a1127089305ee4303e181e0369029e869040c7a093d009e838f43cfa1e3d02de826f43b7a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3110e7e811140ac6049703c38148434820cfd021e81ea411fa1f9103288011400f6071f07d4816c40f721f8506f080d840ae20939021087dc43f820589058c872040d420994838fc2d0413620405038f401ee05821cc1061c801ec06ce01e9078a813f41b61007b839c8305406721e8907c2824e408c20de100f487ce43f0907878d2083dc413d20fa902d8810f40f5208fd0fc881944008a04610428821140f0e1a61048883d841792098101c0808843b02002f003d41b2e350a0e0501c2876141b0a058504c28179a0df701850f1087a140bcd071f807e81ec20bcf05e7038f8134a0bcf1a7100b3c059c09a506a386028701439d107078e74807840e0d04d3850080b0409a60b59035183d240bce0d050efc837e417f205f904fc807e43df20505077c82414020a06f90f0286be415f206fb019783ee40d96020104b4803a41fb2069f05b881bdc00021fa901bd87064100a07910590875e43cc202710ddc82104147a0296834fc2d0401620cb10f20837a43e7a05e88351c2804058206a3034f81b7c0d1e1df906fc82fe40bf206f90d7c82be4085d06df85a0826241ee209e9036f805fc037e0693003f81a24164201e10f208380409d21cd1065887ee407ee0a01010082dc40b9206790074800040a4e0401001e873a20dbf0a010160877e41bf205f904fc807e43df20ef90482804140df21af9057c81b7c1c0a00e901008000435a20969033c80804168206db05a0833e41bc207e10367803040cfa04f9035f410be12d20201021782d0401620cb10f208094416f21c19040281e4416421d79001b801040cf200e90195805a4377202cf0d9c872e4147a01788347c08040582017f00df81a4c00fe0b2100f0879041c020c0102748734404f21ee10fdc81a3c398207c1035780b0435a20969033987ea40a4e0fa90f3c8018a0d1f0a010100803a400021ad104b4819e40ce60b710fd48149c10560401073c8163c39d10693834982804040202c105a08756416e205c9033780704164209a100f0805840cf200e90f20816841c020e610600813a434f20e510438816a439a20a79013c836843f620c79023c821e4047a1fb90330800043f520fa90293810040d1e02c1034d83ee40cf61ec103dc8139c377203b1005c819440c8d069b850082374140202c1034d879840cee1ec103dc8139c377203b1005c81944110d067781608730403721ce9033b87ae20d3702c104f481a6c140202c10f6081ee4377203b106bc870f40af106478500823740c8e0c3d0341419de04021e61033b832e4067208b9033f810f40f51058f85008163a0bcf0b4102198179c0bb705db0215c2dc41682042b0f208094412d200e90195802c43e921c5101e3802940f75022b8334808ac0abe01d1029086c040bfe055b06ec8176413b201d90f6c81edc066505ff829086c040db21ad9056c81edc0bfd055b82ad8111c0f6e0e9901f987d2418a20a0101008148407761e410e008300405a21cd106588100400020cd102f881824390202dd023a8062434820b4102c48028c0b4e05c9005d82a64016105a782d382ba201770eb50010802ec0b8d0447834c82dc40f8207b70500808040a421a41016081c0416820e990223873040532000f0058832c41d6204710f208380418220ce103858780418e21f49046c831440002031102008182416b205f105c98720408ea07a10f048162401460b9100a382a04044205f704c087fb434c2031904b04003e1532000f0f208182c16220e6101248183c073f039f0e284169e3a5205a68007c1c0436020ce103858003a088f02010dd081ac43c820e010f9a809440c020eb1022380fea0ab70799010081484348202c1038082d040ab605bb01dd8790438020c0101688734419620cd102f780b040e020b410d8087564153205eb0f6080a6401ce05ce82adc2d040d320b7103e08156c01cf020102908690405820b410e6080a6401ce04a1069080f2c3d020a9904c0802c418120cb10238872643c820c1103d081c2c03dd048387ec8120a0457022b02c18133c38b1022b862c8133e358204cf020dc7e4407e7070b0f2080fcc0835058382af8160c04560097022c81eda04570799011582804174202010290831443e921f910ecc816dc3c821c01060081004000205f10304872040b7e0ba10d2087fa40b3e0143025480a0417260f210fac821b400bd022b8115816ac16421e4106008036c07e505ab816082d0403a2070b02d5408ae140202010dd081ac43c820e010f9a809440c0200db01154157e05821a710338873040d621c110700830440c020411006d82bce040e0af282c1c6a640b061f9102af4115e3c821c0104bd4157e34820f4900cd83a643d9201d101f98157c3c82070a81fdc2804045602008385c280404021f350128808aa114709a9069440fce1402020104d080cc40b420c1103ca86cc40455036381b182804040201d10e288177407e608a30145832c43c821f35038540fce1682007f06b482c8407e61e4105b880fea0a37051b06104112e0582003102258115c0ce21a710e6087044182204110103c280418a20ddd02004115e14021a4100f880c2c04520c510fc887d243aa20851022b87044182204110200819f405ba020704a482e2208af0a0105d080804348202c10f648115c07561e4100ee80f440f220b210203809c40d521cc107548117c1d621f7d0238838041cc20c110f008374418e20401032880004051e05f101408237408b60d01024a8694208bf020105a08117c016205c907688119c04020d15033e878240846044f07e8817c4080a1edd071c8798208b71a4106c0878a4130206a1031486a840e220ab10d244112e348202c10d6081f0411b21d5104288112c19c21e410dd08730434e21ec900f8831443e9203ab022b4112e14021a41018883b4416b2044b00f880c2c18a21f49022d8101e0cfa030e81f3c2bcc03e203e70e288094436621e4106088734437420cb101988101c0816041a81f3c080434820b41046880f9c00620229020580ffc04e2067d01db80dbc10a2) (ReplayFast.packedGroup 6 0xb81028d83ef405ad051b83f183ef41b090937849b8146c02f50323816080c8c1681019b8e028277c03350bbb816082d0405ca1c25061287394084a082501a0875043f8a0fc503e286f14178a03c50ee28371419ca05c5027282eec0ee6067d028582d643e7a1a8503a38287c39fa09a48285c142c14ee0c2f06228219c06220ed104bd8080438021e01061f879041c021c1901f2839041642060100e0800041a2a0a2900748238c1e2a070d00d182b14092209ff001d87824140d0a778100827a40dfa097b0e00878043c820e0101e881ba4164206010538807040082000105d4803a435d21a510d60819420a170867028541dce3e7a1a85033e831140ee60a768617c7cf435090bbb8d208071417760c2e84ffc27fc134901a3850086bf436810bbb85dd826241ee20e39072486b14158a0c3d033e8068c0402044b02a7c00040eef077703004068e04021a4103f083ef417261cdd04d28700404ca1dc90ecc879040b4201a302a78094419c20b210606835c4166e06570188801040eda0cf1036283ba409da0b0d07fa8714217771a4105d587b2417760b5907dc826943b920797031581e4c0eb6083f036282e4c39ba0afd0e00809943c021e4102d08380404a207910606835c407c2060105388014c12360bb1064481db43cc21c51027680bf408310bbb810082e4c05ba1c010f00879041c021f35012881e4419c20b21030080c4400820053077483a5438a21e6103fa805a434d10b5b85ad82802175702010d8a8112e0c12044a85dfc772403a9044b8225826241ee209e90344838e41c920bbf07de82eac174205210d8082eec0a421a41038086c0409260c3d050080b040cfa008306fc82fe41df209050d7c82be439f20cf9017c876640fc2054f032b82e3c1ff10083853d8020a07cf070101c6876341b1a03e685dfc2e843482070105df83b540b1a098d00c687a341d1a068d0d4682a34051a0491047281f841f7a0bd285dfc3ef4174205210d8082efc05820adb02e282be40ed503e78eda80f9a0ed70b410084810de078e00b0853dc0d2c19c10adb85d08148434820701056d829ec086e02c1061e81daa14f70a7b05008690405821df906fc82fe413f201f9028283be4120a01050e7c833e409f202f903b1876643b9207e102598153c0eb6029f032b833c41ff21f7905688694407a20da10f208168405420cb1046a8015c3e41044b850080b0408960d050efc837e417f209f900fc87be40a0a0ef9048280554020a1af9057c87cf416e5044b822580c4c05820c250fe281f14378a0bc501e2877141b8a0ce502e287cf4038a1a4107de826940bd21dc90f6480d240aee075b05c98208a0897034b06f440c4e058203128579c175c38220c11020882bca07cf01d1038086c0416021d7506ba80c040aea097505a880f9c02a2044a80cdc7884124a035d0f42815fc033606b107008236c0c0200da82bfc0b041682016702bf4001e16421e410e0081f5a11b7019b0dd08790414ff0ce102694277e0582066901128277c1e920f810ff08294414fe08db04928001c398108db846d814940f6d08db846d81f8c151d0a7f8f8081eda151f0a8f00e8829fc15161f2503db4277e140202c104ef801dc08ae00d704ed4115e024a01d1038d8115c0f2109df810082d041b8209df051382d04142609eb050582d0413ee1e41067082c84062201c10764802c41d620e0103588236406c50a07859480884140d09df85a08277c146609ef07988136c3eaa058f02e041f5e0fae0a0082c7c0b040e321b190eca879040b420e610e00834c413420d9502c7827ca13df020105a080c4413de020105a08049c0582024705a0428ce007a0a32826dc0b0401b604db0600818043c820e0104f080f941c820b210f0081ac40b1e004107608730419820bc101a986d0437c9024784f081ba41642004100e0801a435d20ec90760802c4048e058e8519c280414660ce08433c115c19c103538500823740561077b80748280405820b4103bd80d4c00ee0867066282314108d0867810082d0410ce09210242822143fca1d4507f28351402421e2107108188401020a2103f281f4c0a02068900a9803ac00d507d383cc81f4c1c721e610035821ba10cf0847043341dee140202010d20826240ef61a41036b8216c00d61e410dd0801dc108e085e836bc280404021a410f64870a40dae0ee5046281b9409f2006b026981d0a0daf06d70035879043802082b008081404108f04d30423401ae0f220ce1038d801dc09a506cb830081fbe1c021e01041541cee04020b4106e0825a40cf200e9039d81fbc184a1a8503a381b2c00d507ef8d2081fbc019e0641036581f3a019f03850ec283614130a00ce83f7c3694168a0a2105128033a0e7705a501a2802043e020dc50067401ae00d607cf83e781cec0fde07830f2480a143e4a1c85026941cee0e7609210710818840efe0540839dc1cec0e7e01ab0f5286d141c4a00ce839fc3a940e8a1e25006741f3e0d4a01850f1082494019d077f83bf806ae0cfa01ab03e781cfc0c8a1d25006741cfe0f06073f00a28149409a5073b839283c94348a00cf83c18134a0d970a01016081b2c019e02c105a081cec384a0c250212820943a8200250fe283f140f8a1bc505e280f143b8a0dc502e2831140ade0201002082c8402c21e41073087004138a0c010274869e41ca202a10f50873440cc200010d68819f41402078b00e281f5e1afa07d683c5c1e640f161ac105d8802e40a4e049703cf41e2e140206c503c586b143ba200ab024bc7a2409220497049c87fe4040e1f68839dc2d040e760cc502628231409a60756839dc28040402073b037d81dbc0ac605e70490818840e9d05e782f381d14368a074e82b1c2d14144205e683b7c0d14010205e683a7c08040a421a4105a081d3c0ede0b2104d0805843c8205a10730869e41ca21ea10e6886e8400e20a790658809e416620da10fd8811e410f20b11033e8280404020b4102f3802c408660145070a879141c8a06450d2282914048a1c4505b881724188a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x523869b83d240ce21a7102eb86e840d621e41070081c6419c20b2103008148a093703690d7a8126a19b70cdb01404040e0e020dfd02fe82a0402060c0f01104040e1742070104f886e640205049b8ee4807440936066903538325a09870b4101e38130a0857042b01f741a9e0d4e080b063f81cec18bd0c7f833c831fc19c21e41060086e8419620279010080b041682077b00588112c175609e683bdc15a40ef50347810080004068e02730774801043c82016905b34126e093604f3026f81c54146e02c705ac811fc13f6023f850080804047e050f008740b1e058e07f68279c13cc380a0c6e82d9c16cc34810b57853d80cba18df0c6f011482d5c164201e100b0879041c020e610e0087ee41622054305c9873a20c070a010100809c43582060303288294c17361edd000083b740fe5038f82a780e3a16af1a4105ab8744410a20cf1030382eac0686077702214153e0402054f05d88086a073f0201067082c443c820e6106008092400021f4901cf41eae180206010638879041c020c11059081ac408e2023685f9c0804168209210242822143a8a0d450ef6823143c42012500408187414421af5009982fcc1e921dc902a0834dc0f550bf385f98150411560d3702eb8704418220411055942fce3482036905f9876640966075b05f58310a0a4701d101888148c08660a9700b582d040b820a990034809c435a202010d2080004358201450322806140e8a1a450da280d14168a0445002287b2411ca05af0675812cc0cfa083e869bc08041a6e0989007682bc406be092f00a281914030a07450d2286d14068a0b4503f183ef4070907e383f181b0401821f8504c7830520fc70445033e830dc188a002f03c98088438420981024083084110207e304478062c182a02e10fc2424be125e096282bfc2e840e021c6d0df6825341c42057e869bc080416820dc1010080b0416820d37049081214110a0fe506a2877b402421e2107108188401020a2100638690411c21ed105ad836140c820ab506518140411d609df0003801fa13bf021d0e028277a16b700290f3081e443c821c0105ad423ae38220c110475434de3da20a0101008690405820b41069b816c41a461c1d065280314113a1f45055281a941d4a1ea502d283694003a096b03638349c03820b2100b0879041cc202a10dd0832c416221cc1005881fb40a0e07b90188827f4013a067d016a800a404721d85055a8247a1a470a0101008348c028a0e150722830740c8a07450da280d14168a01d1016082d041a3e004100e0821cc081a0fed064f82d040162024b065883a843c820c8b00614347e34820b4105908268403c201610f20816841c020e61065887ec438920b11068f8346c0622064103f6802c41a860f150622830543d120491035d813bc0cfa08208691c348c023602c100208070410e60fed03fb8023a1a6f1c05069b415fe174207010ea6835340a9a1cad0e6682fb40afe0a2c869bc280404020d37054c8034c028a0e150722818540c8a018503a286914368a034505a282914149e0d3b00208268403c2016102d0838041cc21fb10e2482c441a860d470d2082d0414aa041d078a8346c182a06410622812440cfa0b4f03af800bc39fa0444869bc080416820d3700e0813ac03a20873069980a2c018702010658811c43c820c11038c8338418e205c10fca8030c0fed0a538500823740bba1a50849bc2e840e0207250e36875341a9a1bed0792869140a0a1ccd05f687b440aff1a41032082ad40afe02d503f18082411ea098103e4824dc1e920b910529424de126e1f4d0077c28dc1565093785c887724146e093682bfc6bd40afe0f4900e8803bc14a70af30fa6415fe0afe0a530501828dc038601e1014d838043f720ab30e744280e155e1d0905a08280c01620cb102388790418221f35012882c8418e2020105a4800040a1e1f490507424de12f6008c839dc15a40e750beb810082d043a8a0beb02804263e188a098e83ebc7e040fad019b85d081c04195a0ed5036a82634030a1e21049287a14378a068d0d208066c02920d49049b4066e03360989034481b041c5a032301464066e11ea04df0716825ec183e019a849bc23d409be0e2d04bd81f8c38020c1f0104879043aba09810590818a400820c350e8040c8e348208f5033e873f412f605f50e008780408221e4107008304416420eb10e088070400820323049b80d840cb900f78f9e824020b670cf10428816ca18671a4107c0824043d92067d061983ef4130907d7851b81f5a13370167008c4147e3e6a025105074318e38021e010208879041c020c11059083ac43822023683fbc70140fed066f8034819ba0fef020103fb8080416820c630eac801a4008209a100b080cc40a3e05a10730830440f2a0b110d988266c141f0a0f050040d1e164201610f2083984068d0a0f850787142017f0c21005f803da091f00410191807020eef0b410eac813940582077703aa82db436da1ced0f588123c3c8204e9057e8071a0af71ad10fb44071e1fb201c7064482ec43ed10777810082eac0eee00010e44815ec17620b4105ca8086a068705210d8080d0c1bb209d9071287714150e0e490d3a810dc18f601a70201410de0eee043681a1c0b040b6602e5067281714177603430f20837a4093d05b382d98146c09161ced063d810dc064d0c7b85a0801a40082011781a582c820a37051b011f82e4c086e0116828dc280405820b4107aa807f43bea075505b686db40a360369063d803fc18e60311062b839241c720f6d0f72831dc04020251078680f443dda07190590875e413460085001b87bf4183605c1077e81bb20a370fbd0f92416ce0582038f03aa82db41f7a05b281c7c1ddc071e043785a0829ec0622044b021b40e3e14f6038e8225c112c040101a782eb8069c16b50a87810082d0417261c010f00879041c0207910670818041d6203110543802c408970d0902254127e1f7a05e88225c112c000108eb820881f5a17d7070105f5823ac0a821f81024f834843d021d8104c080e041b02) (ReplayFast.packedGroup 6 0x791038d804840f8a0612838dc2d040e361d410ee281394134a0747048741c6e0e360621030941c6e0c260541038d8262408e50ab385df83ef4156509b785d081c0438da1d4d06a686914129a0e210e5680f14136d03e7810082acc028a0a150da283f1407ce03848559c148434820ab30e008780408221e4107008304416420eb10e0882eec076a012103e2807540bae0d370f648123c04760b590245802fe017e065e85ddc2eec0bae0c37031080a2a186f0c37028080a2a186f0bf3035342eee3b8a0bbb00e286a140e8e0f49061b42efe177e012303e280f14134a037700e242efe028a1a450e4280ddc0889012385d081c0402461c6d0ea683534129a0e210e56826da02470ba102908690402460d39029c81ed4076a0b3500ea82efc3d921a41038080d240c56093305a182a0415760ceb06cc869841f2a053f0555433ae0e020a81055d8366419d605fa8091c048c0c420afe8091c690402461ec9040787b64093501238d2083b641d32047304c4870a4024606410306811d416ae0bab05c9870043c820a7f02974082e020a020a857fc2bfc0a0103e78d20811141292049a8215c10ac07cd06d3873a81b4c09520d4905a34126e09360a1a84dbc6e74136d020b8d7c8082a0f270ce70d7a8074418650ce78d2082d6419ce098507dc87c943d92079303ad80dda19cf1a4104a48339c3e4a04a501bb424de03e20a1b074c4069e174207010392871b43a9a0d4d02a686914129a088d0e568733417da1b9d00e8826de136e0b59030980234034e04550353824dc3e990af385798318a126f04a5049b4069e34820a2d026f8069c05920f4905d587b241a2e042b82158134a1a2f0b41027b8756415320d1703c281244029a0e4901828260c13021b2900c180d2c383109b784db82a1c145a061302918035c100d0a87826f812cc150e0a7b009f426de136e0799029187d343b92057f05438225a122f07010d8081fa437d209168541c2e840a42059d07ba83934133a0d8d03a680d34150602c7026f82d5c150e0bab053d839241c720349052f80b8c389a065700ce810dc0d6d02c78e1680624058e05db0413426de0c2600d7829186dd409ea008d05a8807541db200d685fbc148436021e9d036c86b64391a0c8d0246822343a5a1f6d019f8184c05b1062f83178134a067f1a4103cc87b240a4609f50ee480cfc0eb604a50044836040c5a0981054382fda067f033f0ecc82a1c136d043784b4810da067f062d00c480cfc058f02c7027fc13fc120607ab01a340cfe380a033e8081c25540205033f82ed80cfa0fdf0ba10d2081c041daa058d04e686b54031a1e8d074681a340cfa07ef03cc8148c0bea0d130d208137c150e0b5283f7c184c351909178d20819040cfa0613027a8148c05ea01890ee48224409de021100c081844122d0af787c0834da18670c33057b8240413820c670f9281fbc163e07b28633c319c16810af7857b834dc1f0201778f688148a15ef1ed1006bc69040cfa07ef074c8059c10ea0641006b82bda0fdf1a4102398262438520641011c81fba186707990f68869043d920c330ee480ddc02ed0c3385a08286c3e4a0c67863383d241865037781b48203a10770a01016083b941a0a1df906fc817e413f204c500fc87be40a0a0ef904828041435f21ed10105c082c16b2083b0e7c819f434820377070280b241f720689017c811cc3852023905d5813e419f208570f20870643af20a3d0e5c81aac377103778d208190439fa0377017c420ee34820799041d87b2415ae0d2a8105c082c39f2067d0d2087b2415ae0fbd064d42b5e101e02f88105c1e6413821af50f9e838140416098903608030419f204f9056b873f405f1020b81058010c1f0202f900c482b8c08e507ef83f78161408ea074706c280e14130a1d8504e081f1e35ea061283f7c0804168207ef06e081f1a0fdf0fe50ef6804940a0209c103f741f1e040202c105a081f1c05ca04250412800941f8a01c50d6282b1413821af505d581b2c000202e90ee88206c3d4203e10532879040b420e01050c8099418ca057a83e3c28040f8e1ed1047a803dc150e009f0222411ce00ee04730480873e4114a04450280807143b3205170d7a812ac3da2070105a08152c0cd206e7026f83d24150e02c905d581c8a0a9706e7026f8152a09570ba1038080e4413a200ed0255811d410660e39026f811aa08e702c105a08270406ee02e50ea0800941f8a04e50d7a8243e3b32090f03868074417760f490e02811cc00e61e090d4282e443a520bab04df4243e072209d103348243c177606fe81bbc6bd406ee01d102e98115c0a261d9902558027e3e7a03848317c33840c5e09028289c28040a2606130ecc81484013e0b1f8f9e826120ba706890360803040ba60b1f024380c5c0c2707b7006b40dde3e7a037683f7c1fbc0e35016783db8137a08af0fe50ef68115a0fdf07ef02584040e0d221f750dcc8040a101f1a4103cc87b243b92080f029086c043e5a0dd902ec8276403b21ea50da283be40c420e250ee286c743b3201670116800a435ea0715030982c6c0bb71ed102ed42c6e34820919058d82eac073e032f0f0481e9c12b50613826f8184a02cf045500e887b44380a08f500b381f2c35920d990e9482f44119e05db82158176a119f02010d2080b0412321e09046780a0c135e07a785d086904121a0cf103d3832cc04560b9100d48154c0835016785578059c0ad5041b862c86b040835083f8269810ac02cd057b850080804382a1c3d006681004000206dd02bd412ce034e0d368675c3e54030208cc849bc24dc14590aff871082fca068f0311007480d1a1437067d00e8823d414361c85057f83d24186e087505d586904168208e50675818ac0966083f0d4c80f1c19e61d110d78833c40b66038f03bb8220c3aaa1b510261802c41ec203e90f3a87114130206a10248828440f1a0547008b809c219e70cf300db82c9c3aaa1e75054386d440a9d0aff826f82bfa14370c0f029182d64143606a78579803ba18c70c6305594303e1f72)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c8d0752832340e8a048d0f7c806343c4a088d019682f143eda08df05ac80cfa02cf07ef049083a940e8a1ef90f1280cb4178a016683f7c1fbc3d0a1bc50f68807440d4d07ef85d0814840fde1ffd02ce86a94133a064504fc835143a4a0ffd0fe281d343da201d1047a819f416ae034d050d8010c15ed0b5781b482d5c385a1a410320806240c261b7505418302c00e6083f0fc6401ce0cd20701051b870143c120073052f818ac39d20087060287ee43a520d990f208380415020c01072880b4439a20cb10643807840a6e0cd1050b80cec06e90af7857b800ba0fdf07ef0792814141c420d2d01e287b4411ea01a683f7c0b0416820a3703f780b94384a0c2501a0800943da201d1047a819f4136d07ef83f787b4435ea01d106338066c140202c1051b83b943bf20df902fc83314098a01f9046281b940415019b833e8066c064a0d250092820041756098480cdc066c06ee0077055940dde146e0da50ec280a1406ee1f3d045242ace15660a21005f42ace15660b4503db4066e028a0aa5009082b541756013883f7c1fbc154a01f9029282b541b6a019a83f7c69040e021b01032081fbc0fd21be907a683694168a01050510828940dea00ad0f688074411ea0917033e82d6409de07c705d0813d4005e1dc905fd83d841792021104c080e0403020d810104870243b02061102108062c104201a1066d41fbe3da207ef03728074411ea083a83f7c1fbc0f260077009941e4e0f261cfd033e811cc3e490133847a808040f6e0f4500e8819f408e60af70142822940266052283dbc07440f6d07ef8f9687a941c4a019b8f688074403350793851b80c941a4a0125040081e4a02670b59046f41e4e0f2609008633c7e0418cd019b847a81ede0cfa00be8559c28dc11ea01a705d5819f419ea0ab28353c2e840e020d05076a816340d4a09cd00c286b543c4209250f4681a9c351a07b700cd41a9e0f3206a700998690411ea07ef033e82d6400360d49069f805dc1c590d3f8ee4834fc08a1001b8dde87a043b02098101c08082417020bab000d838b20d4f06a702fa411ce146e036901bb811ca005f002f03eb81a9c069a02f50f6c824da0d4f1f81035341f5e13ea07d70fc08303a15ef09c1057b873f405090af7857b819140e8a0b450e4287e04017d002f8fa687e04034d0af7857b86bd417550af7857b81f5e13ea1f81025942bde11ea0af701a680bd4017d0af7857b81ff40fad083b866282314107500bf851b826da11bf0521051b81e6411be014505da82a9403f20121029282b5411ea0bab005f87bc4136d08df846f824841d4a07450f7c87894065a1af505d5812ca11bf0a3701bb8237c005e08f5003b828dc3da20bf3038d830cc146e1ea501428042c18cd08df851b87b4411ea007705f981c6c11be0c338619826da11bf0a370f5280a1411be0c66805fc1484146e03b5005f80752096705210d2086c043d3a06d90d6c82b64191a048d044687db437fa062d0320812cc16b20ce707a487b4400761dc90077827d2007702d90e7e86904146e09f5001d825ec044207590e008780408220c1f04c081a843c820e010608804340c521aa1012882c841d621c11002080704091e0c35034c8716439e207110d248234402a21c508673c339c0cd21ed10579818bc0bb6099a8673c046419ce09f50f6881a9a19cf0369067380b64094a1ed105fb81a8c155e0cb3036986d44380a1ce90602819b43f720bfd027b879040b420e01073087ac418020e5101688734419620da100f080ff419a206028659c2804348202c1051b8043419e20cb304458040c04560151028f879040b5201d3064342abe380a0aae8369c6904146e06d28557c78240e2a0aaf0175828dc021a07e70659807da0d4706a30f20830041ca202a102d480b4439a20cb106688154c16920707050b4154e380a0ba10d20828dc3c120715019d8043408320cf106598222c1722022b00d4805440aa6053b0e2c40cee058204950e74819b43f720bfd02d0838041cc20da100f080ff40c06033b03548120a19cf09c1030942eae08aa1f3d00bbc28dc02ee0bab0392874940a4a09250f1283894144a0ce7048042eae3da20b5785ab82eac09bd0177863383ee402ee1e2502594137e04021ed1026f82e4c39ba1c010132878043c8205a10700809440e320ce10590877640b3202690300826641d6200010d6887d2438a20557020783344174e08a28619c28dc0e4a1d250292824943c4a0e2505128339e19ce0c328259c7b4417ed071b8662820ea18670a370e92834940a4a0e250512830ca18cf0369050dc01dc14360c6700bb81c6c08ea09010e7c81114114a04b280bbc34143c42092500bb4319e13820af7068281a94030a1e2104928059c1c590af7851b82bdc0e4a1d250292804941c4a0a25063342bde140202c1051b82bdc3bf20df902fc8331413f204c500fc823140a0a020b877c8082a14370fb90ec280e141c0a098506c2838b40e36047504e083e040fad071b83cc82fcc0e360fb90e168286a0e3702c1051b81c6c0e4a03f50192874941a4a05250712828940f250bf387f2804841c4206210f6882fca0e370a01038d80a9402ed071b841d805da14371a41051b83ee43b0a0cf5051683814130a0d85009c808b43d921ed1050d428de0e021b0101c68763416021d7506ba80c041cba057502d283634068a1db50482802043e020f0106e2825d435ea1ed100e8828dc06d2071a8607c77f4181d0a3780f8828dc09be0f4903db810aa146f1a4105c4819040312067d030982d443b92042b051b819bc380a0bbe8337c6e840d621e41070082c841d62066f002042efe177e1e410658808fc09fe0707011b408fe0062023f018581f9c061d0bbf860282c8403820041033783ac41c0206b105df800c43582023f01858122c061f030f0159419be0cde028a85dfc73a409fd066f833782d020e3706a700f8426de136e0ab300a286d140e360bbf07de80f9a0e371a4103cc87cf439fa03850e428190408e50ab3855981e643e7a1cfd04bd870043c82) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7ef0320818b435ea0166851bc1fbc03a208f5033e828dc05b2016703f7824841d4a07450f7c806343c4a032d05e2812ca146f05210d80828dc0fde1e9d049081b6435b2) (ReplayFast.packedGroup 0 0x28de3da20a370d2081fbc02ce1ec9016c4059e3482)))))))

private def bank4 : ReplayFast.Store4 := ReplayFast.fromStore2 bank
private def certifiedSet : List Nat := [0x200000000a00000000000000001000101020402204080020000000000020100, 0x100000000a00000000000000001000101020402204080020000000000020000, 0x200000000a00000000000000001000101020402204080020000000000020200]
private def outputSlots : List Nat := [245, 1463, 1307]

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem checkOutputs :
    List.map (ReplayFast.get4 (ReplayFast.runProg 8 (ReplayFast.evenMask 8)
      (bank4, ReplayFast.get4 bank4 0) pr).1) outputSlots = certifiedSet := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem certifiedValid {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    ∀ c ∈ certifiedSet, Valid (CertH5.Sinz.extAssign p w) c := by
  intro c hc
  have hg : ReplayFast.Good4 (CertH5.Sinz.extAssign p w) bank4 :=
    ReplayFast.good4_fromStore2 (Replay.init (bankLink m sz extraU0 extraU1))
  have hs := (ReplayFast.runProg_sound (st := (bank4, ReplayFast.get4 bank4 0))
    8 8 hg (hg 0) pr).1
  rw [← checkOutputs] at hc
  rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  exact hs i
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124)) (b4 : f 4 = true) (b8 : f 8 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [9, 17, 65, 79, 86, 93, 97, 106, 113, 120, 128, 144, 213, 215, 249] := by
    by_contra hno
    have : (neg 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 9 : Nat) ||| 2 ^ 17 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h9 : (2 ^ 9 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h9, h17, h65, h79, h86, h93, h97, h106, h113, h120, h128, h144, h213, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 9/2=4 by decide, show 9%2=1 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b4 : CertH5.Sinz.extAssign p w 4 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b4 b8 b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124)) (b4 : f 4 = false) (b8 : f 8 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 65, 79, 86, 93, 97, 106, 113, 120, 128, 144, 213, 215, 249] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 17 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h17, h65, h79, h86, h93, h97, h106, h113, h120, h128, h144, h213, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b4 b8 b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107 b124


namespace Packed34Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| pos 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 79, 86, 93, 97, 106, 113, 120, 128, 144, 213, 215, 248] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 86 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h79, h86, h93, h97, h106, h113, h120, h128, h144, h213, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| pos 124) :=
    Packed34Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main Packed34Bank.L0Proof Packed34Bank.L1Proof) Packed34Bank.L2Proof)
