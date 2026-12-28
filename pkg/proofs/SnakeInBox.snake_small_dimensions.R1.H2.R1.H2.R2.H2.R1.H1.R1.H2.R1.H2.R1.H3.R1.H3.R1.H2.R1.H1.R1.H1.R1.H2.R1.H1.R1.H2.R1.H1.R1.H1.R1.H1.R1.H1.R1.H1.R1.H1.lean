import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(31,true,true),(59,true,true),(26,false,true),(41,true,true),(31,false,true),(55,true,true),(7,false,true),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(59,true,true),(26,false,true),(41,true,true),(31,false,true),(55,true,true),(7,false,true),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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

end Packed33Bank.R0


namespace Packed33Bank.R1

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
  (∀ z ∈ ([(60,true,true),(31,true,true),(59,true,true),(26,false,true),(41,true,true),(31,false,true),(55,true,true),(7,false,true),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(60,true,false),(31,true,true),(59,true,true),(26,false,true),(41,true,true),(31,false,true),(55,true,true),(7,false,true),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (60 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1


namespace Packed33Bank.R2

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
  (∀ z ∈ ([(54,true,true),(60,true,true),(31,true,true),(59,true,true),(26,false,true),(41,true,true),(31,false,true),(55,true,true),(7,false,true),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(54,true,false),(60,true,true),(31,true,true),(59,true,true),(26,false,true),(41,true,true),(31,false,true),(55,true,true),(7,false,true),(7,true,false),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (54 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R2

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81922811273347))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 79790579942186610048679940))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869320014209028) (leaf 84122371432583))))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 23641312026627) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 112711552966797)))))) (.fork (.fork (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 43432789794823) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 96217938911367))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 114908697059465) (leaf 120899075936032527735685256))))) (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))))) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 1253401) (leaf 18143619768341))) (.fork (leaf 48929945329673) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 119307280507029) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 1946378259)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 3959676955) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342732825) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169))) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 1384489)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))))) (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 105015105872015)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766673)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 1482805) (leaf 64324987412501))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 99517816152213))) (.fork (leaf 103915996881045) (.fork (leaf 134702859460773) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161715))) (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855638)))))) (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015642841255) (leaf 100617327796375)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 66524816023607) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))) (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 97926681079912863791333380))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 136617030250594996665729156)))) (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 47834057990151) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566992417901101244610))) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 40136939708425) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128107668906181) (leaf 128107668971721))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132727140421)))) (.fork (.fork (leaf 59929625468997) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 130306155323533) (leaf 121509793800333))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130305886822541) (leaf 130306960629901)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708))) (.fork (leaf 61028197556295) (.fork (leaf 100948774286038799349235726) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843418185) (.fork (leaf 123709085556937) (leaf 114912724066449)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 64327135158341)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 134705007239381) (.fork (leaf 134704738771141) (leaf 119311307415701))))) (.fork (.fork (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028676) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 65426781003799) (.fork (leaf 103367511405016791359471638) (leaf 135804250415303))) (.fork (leaf 135804250415255) (.fork (leaf 122609976533143) (leaf 135804653068439))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622509781)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385)))))) (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 142662397308512430458568856) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 139103053652125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418591) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 144474900589715786290544798) (leaf 144476007398866557538517150))) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025179345))))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 123709890961617)) (.fork (leaf 141302345474265) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 66528037642341) (.fork (leaf 66528037642313) (leaf 66528037642281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648))) (.fork (leaf 1925227) (.fork (leaf 67627415068771) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 139104127590605)))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463))))) (.fork (.fork (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385))) (.fork (leaf 70926084202601) (.fork (leaf 62129722499121) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 139104933028069)) (.fork (leaf 139104933028021) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 113039213249465437307715638) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 2039929)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775456473) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816699))) (.fork (leaf 16846315755) (.fork (leaf 16846315707) (leaf 16846250203)))))) (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728959) (leaf 69827243663423)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4260103))) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489)))))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4260111) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4227361) (leaf 4292897))) (.fork (leaf 4325665) (.fork (leaf 4227365) (leaf 4243749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4260175))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4276565) (.fork (leaf 4342101) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4243805) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4227441))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4505997))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4489631)))) (.fork (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4473253) (.fork (leaf 4424105) (leaf 4456873)))))) (.fork (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4506031) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))))) (.fork (.fork (.fork (.fork (leaf 4506061) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4424153) (leaf 4473305))))) (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4489711)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))) (.fork (.fork (leaf 4407799) (.fork (leaf 4473335) (leaf 4424185))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))))) (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))))) (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 117659824472116) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 548923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027))))) (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))))) (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))))) (.fork (.fork (.fork (leaf 15772336214) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712)))))) (.fork (.fork (.fork (.fork (leaf 16309289056) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 97) (leaf 13087318147)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39034206347267) (.fork (leaf 40134926082057) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740957888517)) (.fork (leaf 42334217674757) (.fork (leaf 25840603750407) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 117110136316053) (leaf 122109330011298504530632850))) (.fork (leaf 30238247673863) (.fork (leaf 84023517546408279781031942) (leaf 118209782145159))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18143619751945) (leaf 119309428007063)) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 2080595987)))) (.fork (.fork (leaf 14698143899) (.fork (leaf 18143888236565) (leaf 51129505521691))) (.fork (leaf 51131384569883) (.fork (leaf 52229017165851) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 52231030431771)) (.fork (leaf 105014032031887) (.fork (leaf 29140078370853) (leaf 55528357404677)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 25841275035655))) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88859811120685952419553314)))))) (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 33538124898341)) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59927477723173)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 103915996995733) (leaf 35737953558553)) (.fork (leaf 106115288719541) (.fork (leaf 68723839311901) (leaf 1630279)))) (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 44535120437257) (leaf 99740291233316286277107722))) (.fork (leaf 59928551710789) (.fork (leaf 59929625501773) (leaf 100344827939109294114897932)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629957) (leaf 52232238784527)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 51132995624981))) (.fork (leaf 65426915254343) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 138003407855771)) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))))) (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 55531981545509) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 67627280851043) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 139104127393965) (leaf 148706731317236538923385004))))) (.fork (.fork (.fork (leaf 62129722695761) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 136905775308983) (leaf 66528440393833))) (.fork (leaf 66528440393817) (.fork (leaf 66528440393785) (leaf 66528440295513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306077785) (leaf 8523833451)) (.fork (leaf 8255332459) (.fork (leaf 16846315739) (leaf 139105067180221)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 141304358985951) (.fork (leaf 4276503) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4276519) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4358447) (.fork (leaf 4243763) (leaf 4276531))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4211019)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4211023) (.fork (leaf 4292943) (leaf 4342095)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276567) (leaf 4227421))) (.fork (leaf 4211039) (.fork (leaf 4211047) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4440469))) (.fork (leaf 4538781) (.fork (leaf 4456863) (leaf 4489661)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4456951) (leaf 4555261))) (.fork (leaf 11677818926) (.fork (leaf 122) (leaf 64))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x64e024e8227401383e3b078e038e86c741638063b8747034740a3a091c011d8787038740c3a1a1c0a1de021c1c1d060e810702076001c1fed07f681fb06fb705f601f6877b41bd80bdb0cf604f6807b43dd81ddbe06ec1aed057680bb073b60cec04ed0476803b07db707b603b686db416d806db0eb606b6815b412d802dbc3cd81cda066d0d360536c04d838da0c6d02360436e006c1fad07d681eb06eb60bac03ad0ed6836b016b7e09ac01ad0f5683ab01ab61aac0aad0156872b032b702560456802b43e581e5b03960d9682cb406583a5bc1a580a5a092d00960f16c1c580c5a1a2d05160116e1c2c0c2d0216820b000b61fcc0fcd03e686f302f37c07983b9a0dcd02e604e6c03983d9a0ecd03660d66e0acc02cd0e6683330133608cc00cd0fa683d301d3786d302d34069a1d4c0d4d815302534029a1e4c0e4dc0c98349a0a4d01260e26c1898089a084c004dfc3f181f1a078d0dc605c6c07183b1a0d8d02c604c6e018c1e8d074681a306a360a8c028d0e468323012378223002343e1a0f0c070d86c302c34061a1d0c0d0dc0a18121a010d0f060706c0c18341a0a0d01060e06f830301034101a000c1ff583fd01fd437ea0bf403f5c3be81bea05f50cfa04fac03e83dea0ef5037a0d7af057a017a873d419e809eb047a007a87dd41ee80eeb86dd02dd406ea1d740d75815d025d402e83cebf073a033a869d414e804eb0e3a063a811d410e800eb87ed03ed40f6a1bb40bb580ed076d41b6a05b409b5e01b41eb5075a81ad06ad60ab402b50e5a832d012d7045a005a87cd41e680e6b0d9a059a80cd43a681a6be05340935009a878d038d606341a35051a808d070d7061a021a820d400683fab07ea03ea86f5417a807abc3ba81baa05d504ea00eac3da81daa06d50d6a056ae02d41cd5066a81350235600d41f5507aa03aaff0daa05aa80d543aa81aab02aa04aa805543ca81cab81950695414aa02541c5583150115410aa00541f95e0f9407950dca82e500e561d940d9502ca8265006570f4a074a81a543528152b014a0e4a832540928112be00941f15078a81c506c560b1403150e8a834501457048a008a878541c280c2b0d0a050a808543828182bc0828102a00150ff207f2c0fc837ca0be501f20ef2e0de405e50cf28279007961ee40ee503720d72fc15c805ca1ce506720272c11c801ca1f6507b203b2e1b640b6501b28759035960564096500b287990399781990699414ca02641c6583190119410ca00641fa5c1f480f4a1ba505d201d2c3b481b4a05a504d200d2f87a903a940d4a1aa40aa580a907294194a04a408a5c01483e4a0f2503920d92c1648064a1d2506920292f04920092878941c480c4b0d120512808943848184b810902094004a1fc40fc581f106f141788078bf8771037140b8a09c401c587b103b140d8a1ac40ac5c0588398a0cc502620462c01883e8a0f4503a20da2f05a201a2875141a880a8b04a200a2879141c880c8b869102914048a1c440c45811102114008a1f840f85f03c20dc282e1407083b0b06c202c28261403083d0b83a101a14350a0a840285872103214090a08840085e1f040f05038286c102c1603041d05068281410241700820f02838140c08340b05020102870103017e04040805000287fe03fe607f81bf905fc80fe077e706fc02fc867e413f003f30f7c077c81be435f015f3c05f039f20cf9027c047cc01f03ef20f7903bc0dbce0b7803790ebc835e015e6097801790f3c839e019e7c34f014f202790e3c063cc08f010f200790fdc07dce07b81bb905dc80ee076e60db805b904dc806e07ae783ae01ae435720ab802b9872e032e4097208b800b9c3e701e7207390d9c059cc06703a720d380539ff049c009c878e41c700c730d1c051c808e438701873810e020e400721fd80fd981f606f6417b203d81dd9e0dd805d904ec807607b660ed806d90d6c82b600b670e6c066c8136411b001b30fac07ac81d6436b016b3e03581d5906ac81560256601581e59072c819606967052c012c8716418b008b3042c002c87e641f300f33c3730173203990ecc06ccc0b30133201990f4c074ce06981a99054c80a6072660c980499044c004cfc3e301e3207190d8c058cc06303a320d19028c048ce01181e19070c8186068660a1802190e0c8306010678206000643fd20fe807e986fa02fa407d21de80de9c0bd033d209e900f40f74c1dd00dd21ae905740174f873a033a409d208e800e987da03da40ed21b680b69c06d03ad20d6902b404b4c02d03cd20e6903340d34f05340134871a418d008d30434003487ea41f500f5386ea02ea407521da80da9816a026a403503d53f83aa01aa435520aa802a9872a032a4095208a800a9c3e501e5207290d940594c06503a520d2902940494f00940f14838a40c50345305140114870a418500853820a000a43f920fc807c986f202f2407921dc80dc9f02e404e4807243d901d9303640d6482b2405903993833201324119200c81f4983d201d2436920b480349e1d480d4902a48252005261e480e49032486920292701240e24831240890109300240fc483e201e27e1b880b8901c48762036260588098900c487a203a2703440d4482a2405103913064402448222401103e13c1e100e121b0905840184c3a101a12050904840084e1e080e09030486820282602081c090604810202027c00103fe20ff103f80df8c17e007e21df106f802f8e19f009f100f887bc03bc606f01af1057880bc073c7833c013c411e200f01f7183dc01dc436e20b700371c3ae01ae2057104b800b8c3ce01ce206701a71fe0a7002710e38831c011c6087000710fd883ec01ec70dd805d880ec43b601b6302d804d8806c43d601d63c0d6035620ab101580e58c1960096208b100580f98e0f3007310d9882cc00cc61d300d310298824c004c7c3c601c6206310d180518c046038620c3102180418e00301fd107e881f406f460bd003d10ee88374017478274007443da20ed006d186b402b4405a21cd00cd1c09a011a200d10fa807a8c0ea036a20b500351f8754035440aa2095001518794039440ca21a500a51c04a038a20c5102280428c00a03f220f9103c80dc8f05c801c8876441b200b2304c800c887a441d200d2386a402a4405221c900c9181240224401221f100f11f03880d8882c4406203a23068802888244402203c2383840184434220a100211870403044082208100011e1fe00fe103f086f802f8603e01de106f081780678704f000f087b841dc00dc30d70057080b807387f067002708238401c03ec307b003b086d8416c006c38758035840ac2096001618798039840cc21a600a61e02601c61063081180218600601fa107d081e806e8705d001d0876841b400b4304d000d087a841d400d43e1aa00aa1015087280328604a008a1005087c803c8703900d9082c8406403a43069002908248402403c43c1c400c421a2105100110c38401842042104100010e1fc00fc103e086f002f0603c01dc106e002e0fc138003821ec107600360c3580158202c10e600660e04c008c1006087d003d0607401b4105a080d007507835001504128201401e4183900190434820a400241c38801882044104200020c3f001f0207810dc005c0f80e0076041b0205800981806007a041d0206801a81c150005021c8106400240c110001021f0107800380f0d80058080c043a001a0302800480804043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9729da4c7fc410512b4985518353417aa08e31e7885e6c3f6a084b0f75833d2629316490be885b9410521fa505aa499261236084b0bf54a9261802093d05b182f6c3cf60e0704238379c11820b990bb8820e4752209d90bc487f0c108a3389860185c1247131649059985c743e3a0ddf050f87f74178a346111c04fa26180216490b5887ac43f120b790f3d85f6c791309bb05984b226104a2fa09a44c29ec49131edb06234e2261802318104248276414f60b9917104dc2612260c2c9384cea4411f93b099af08238a561308391d4888c26178608fc9e84c7fb43e6a17f49a84c20ec3ecd2509860085a5c132e1edb0bed85aec17b60b311304c354411813a098f61823f254131649059987b9413ca082904b9833ec14760b969404c7b6c2d2d300997a085eaa40133df104714ffc618660a5b0b2d82e2c2f160b5b056d833cc15653df19e9882e6a5be317870fc387b6c1bb60b7b0b4b82d1c538223309778c2e2c6de30b5b1b9049bc66a620c329d78c7d243eca16949978c27c476e122f18b658b94279e30801199082e0269e30ddb0b1d493c62db60bdb0f6d85f6c1ace099711604bdc62d4a09f89bb8c344c15323d709db8c2acc1aa6175b0bc58316a7ae30c330ffe8596c2f16099a9cb8c7ffc3c6e08cd055b485c61a9a17231738c27d44bc208e29338c5e2c17d53a71852d8e64254e30a631e10889c64e420ab29e38c226c78412c7185c58366a68e30a5b06ad82e2c2c9617cb05e58dec27f630b8b0be58a5426f63295106c449ec63c7a0bfd04fe8cec6186623b19f888238a7b630a5b05e6830ca6b630c011c3085f6c17b608c106a882cc42d760dbb0f6d820ec2d2e1f67183048ac61bb6087a9e58c7b6c1bb60a2706938dc427163080505a24a2c617b608c09858c2e2c2d9520b18b31879ba7e6329a104dd4bcc62cc60d6e9b98c36943e912731870982aca76631edb0b5d4acc642c21eba9998c5f6c17b52331960082d527a63178b12984b4c62cc60dce9a98c284c156525318bd5834e272630a490fb287f943e921e2906794b8c619460ab29b18c598c2eed26318f1e82b8c131e0c331b288296c17160d8a9a18c78f42d060833052d8356c1716164b0be582f2c52a209889de8c598c2ddd2bd18bd485a5267a31fb111e8c2e042de21f4896e8c2e2c16b535d186cd85e6c1716084b05ad8796c15661f9304194db4618461e3c9368c2e0413e20bb10fa44cb461b161f8b05c58212c14b61f5b1c68c20cc51a30bf305594c3461796164b06ad8bd4617e608329ba8c5e2c2eb5275184c4836243f621f490b78831c417012d51861987bf43d7925518ba8820a272a31fc105c04a54614921f690bb487d227ca30b7305594b9463f620d889b28c20043ec20ae105c04a94618260ab29928c29243c7a16cb052d8262418661f69048987d243d7a082b17c8c212c1535379185c58212c11360b5b0bcd894824723093d06818a6425b230dcb0625827aa4b231ebd1cc8c244c186529918b81827ca632309d906dc8fa4611720a389748c2e2c1b160b809348c284c19e53a91849e820e4188609d89148c26d43de93c91851c82ee25923093d065a87e64171a0803041c4c2463d7a209185c58226a7e2321e10f2d4bc4614260c329b88c38341b1927118bc587daa76233d110b2d4ac4617160a5a9988c296c17161e6a9e88c5e2c1c352d118fc185d126a230dbb17b0820ec2f3a31118fb3858f24223086104244f8462fb61f7b04144d84618d216309308c218410613a118bed879ea542317a106984c84616660b7b067d87b6c14760d4706b382e5c16aa163d051e85e747cc137e18b24825a45cc20b550bce8231c2c7a0a3b04734d7863dea25e18bcd8212c3dd529e18f5e8c7862e4608e290f0c212c2f353ee19ba0820a25dc31649059987dec2e8e176704cb8e18410520a3d04b485d7416aa1ef304b94c3862fb6174705aa4fd8662c20b5497b0c5924166616bb06dd87b6c10760b7b0b4b87d9c105209730bae828f252c317db04dd4c58617ca097290b0c376c1a4d3e618485825ca5cc31649059985d7412d2097305aa85a5c3db60d469630c5f6c2e8d34618bed85d9a48c3175d04b94e1862ece09971830cb0042c7920618f6d82a1a7f431e6904144be861802093d068c8335c16ee162f0b578213c16f208911aa082764534317db07034c686149209290694833ca5d430c01049e87c5c192e1edb041d85b6c19ce0907047e8f30416b21fd91850c5f84122208c09f90c298c444208e29b90c298c15652721854d8ec8610961f5a9590c7b6c1acd33218f1e8308c68413d21849e8200c12060d329290c298c4c4139218bf2835a2524308011a008292242430ddb05b34f8861bb61f869710c7b6c2db608c09310c78f418463c21186082aca44431f0b05594f0863c7a0c2311e04d0863c7a0d8b0fc58292c1716084b0b258366c3eb61e9b053182acc618223c1843187af27b830a49052f87d226b830a490fff87e7c3e9129c18b2485ba41bd208289f60c930414912ec1853d879ec3db617db0b4b85d9c45832c01051e4f306127a0dc30b61823f2498308b30fa44e30614920b4905594c3063e160b2304714fd063ee208c097a0c5e2c173537418f6d82dea4e831ebd05c087a6c2c960a4a91a0c348410713d418454858f25a831ec30fec4d506132e2c0111204e50618021e7b07038d90418920d2104ec4d90618020bdb0f3d8a90611820c0904244890613761f7b0bb38d10616620d310b24828f42c7a1e690554820a25f0308c1053d89e063db616da9dc0c380c13b12b8184d2823142d292381860082f6c3cf608490624830245303177104604c6062c920c07048387b6c10760b7b04bd820a43fe208489140c328c174a1f389640c3004127a0bdb07038211c2dce09d9041c8310c11fa0c03044285dc466030d59046048c0618021649049e82e642f3208fd067385b9c3dce1edb0bed828ec2d761f7b061d834c44403082906e8823025803300105994d00617021f490fc58212c10553001854587a2c12e5) (ReplayFast.packedGroup 6 0xc691e9248156127a0b3305118588c3c46092304db82a3c175e0a5f041f85ffc12fe0abf0461829e4452a1fbf15a482bbc2fa20d310bdc881842d75229586a885e3456620b309a4ac24f45e2a097d06be887942fa23f158b3182bba5e2b0c010b24824f41666097316f885a5c132e1edb0bed85aec17760a7b070b82f6c1a620dd1063485e2419e23da90460834643e321fbd06c983412482b093d059982df42efa0ce3063987edc1b1e0c6f06af878fc177a0c7d05bf87afc118622e510f285f442cc61eee90f2c30041a6216bb0f6d85b6c13f608c10bf8835a245cb0cc1053c82d8c74ca35650f778ad2418fe0d51059885aec3d761edb06ed8289c1a4e17e706d18b5961c1a178c9ab2c2d8c2fa20d310b5d87b6c160e0a87040b828e412c617b89d32c9c9412a216bb0f5d87b6c1bb609fb05838321c534a17d10ff8835a27f4b1649177085f6c3cf608490b34829a4474b0a3d05aa8239c147608c692d2c7d1c10760dba94d2c58e413320cb890d2c24f4141a3aa50401823f24d4b1669051e4ea96127a17f5042182832454b095b06194f29612da173e9652c59242db60bdb0f6d85f6c14f60d670fbd83124408a163c9392c254416613b2586248e84470c1332585ac8c7243fb13d258b1085e225a4b1e2104ec4d4962c9216db05ed87b6c2fb616bb0fbd82cc416a208289312c592416660bdb127885f6c1aba1f7b04cb8e1844e9208289412c20042dc221449012c29243c4a088b0b4a4df162c960d5a93e2c2f1c3f8e08270f6d85f6c10760ce70b4b85d9c192e318494e2c7bc416ca1e8490e2c328c1a713ec58fad8f5e25d8b0c0707038241c3db617db041d85a5c2ece3861064b8fe12498b1e3d054182962518b0d8b0fc58292c1716084b0b258366c3eb61e9b1ebc8a782468b093d061d8be14147609c3056187b9c11f931458fd187af2428b08e105c04f91610020b8104f0899161b160b8b06a54a9162f961f489922c59242db60bdb0f6d85f6c14f61f7b1c3083124408b08a904144fe167ed20a3c97c2c5b6c17b624f10f6d85f6c3e2e09971fb48e1825b0b097906b74d61611362c8505c588bc2530b0da105c04c616127a0a1d0b1e828f47ed2268585618270c11f92a8584c48362413e232789e42c7c8c3d792c8585248226c15360b8b042585b2c10562e049f82c226c15360b8b04258366c3eb60a6317188fc827a0b0c71061a8e9e26a0b0b5506a387d1c3db6083b1314836ec16612e058fa48a54413e209889d02c27f43d061ebc9902c3004127a0d19058c82762680b0bd516bc827d47af22dd10b7548016171617ca9ffcc21744ff12ff9963885f2a6ff31e510f5449fe619ba083c9dfcc5bc413112bf985c585e2c16b60b9b1ebc8238a6bf317db04cb497e6109e0d7106248abe47c42167a9f7cc2474143a0b4e9b7cc7eec188e17090f224abe61802093d068c87c6412092cf98600824f43ffe16d50f6a87df4193e17df051f834fc3c8217bd053e8b06413a634789ebcc5c2c44412d7986a682a8c17aa2e709cbcc7f6452f31edb06034c5e63db62e7890bcc2d542dca0830973cc5aec180e24b8933cc5bc417013a7984fa8b6441b11327986f8831c452413c798b2c836e258f30bb505c04d1e62c920b791a5c82e5415162c010b4b87a5c1b2e0b970f6d8376c10760a3b0b5d832ec2d0e0c170f83833ec1a620b311b5c8f6a4105136b98b2482d8c11920b51051c820c42cb2096305dc4d2e661722da8925cc2cc410720c511ad44c2e62c920b3305b185b942cb237d9046487e9416aa0d470ba387d1c118e28990f6d85f6c10760a3b058382a1c2cce0e0706f3836ec11ce1fd904ec82cc43f861e99055487bb414720c3d05dc8382c19b937d98b248a76416aa0d470fa387b6c10760b7b06dd89766105217d106984a76645b217d1069885aec13761edb0bed82c1c150e0e0718c848b662c920b6304148dd6416f629190f6d87bb4180e09e717acc7f0c3fb137598b24820a416f6177b0f6d8376c180e087b0523827642e121ff90f224c56616622b3106c64f96610020c9d10cc89e64121a0b5b046d8ae641716164b05608352c11960a2b04f08594452a20aa10fd885a224f330ab3065188a6257330a4905ad8236c1716164b0b15828ac3e9229510fd882ca24333165d04338299c1bb6083b0f5d87cec15a20b30914cc284c7fe13c99866e830f25933175106c64d2666a8217f51c4cc5f6c3f8d289986a387d1c118e1edb041d828ec16f60dbb04738d10266331649046485f441a620dbb17b0820ec67512919859982dec19f61edb051d8351c1ace0b9705aa828f410ca3c1986ae825ca58330b79100c4d0661892084906b88ed2250330d4d180cc2a8c11c520198b2482d8c63522b690ff8820a416f60cfb0f6d828ec180e0d4705e38279c3e2e0b9716008dba472d23e289b74c2d8c171217f518b4893a416aa2a0905228324c3c6524e98599821941c0a09730ba9878ca7ed30b330699824cc15e60c0b04b94ada616c622690f6d829ec180e09e704248e5a61c3a091d18b4c7f0c54d1216985c58212c16b6179b05598328c11c52a698fec859645b5122698b2482dec13f6169704148b0043dca3da91034c2ccc1a620d6906dd85d741076097319d4c7d1c10ca0b549ed4c5f445b53166305b74d6a611320a63114082aca53531e5b04194c6a616660d710fd28f8a42cda0e1d06f68237c3dbe088b04618aca4166216bb0f5d836ec3db60ddb041d85a5c2df61f4716008fd2256531751056f829e47a530aa306a682f5411c639298bcd8212c3dd6212984da833d27c530c491714ce8446a813629851d87b9a4c530c010b2485b6c16f6222984608794410512c2986008276c3f0e08c10f1085884120920298b24824f410520b7b0bbd87b6c1bb60a7b06038291c2f1209d90fec82014460231c98fc182d124393093d069885aec13761edb0bed878ec3d8e0e0706b087f6410860d749264c5a4c2d4609f29464c2d54619309e504b94832612261ebc9fa4c2d543d52374984f289d2610ba)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x378d0bed82f6c1c0e218306f2820a416f61edb0b5d834c416620bd104dc8b4941181218386008ec0c560617a50552880241546172f144187b6c2d763483869882cc417a226089441c592416f60b070543820a4147217d1113e4ec0e5b7a17ce9581c30042c92093d05aa8b7c41a8e17470fa387b6c2fb6083b0b6d82dec19ce0e0706dd820a41a620b3106e8823043c4216211d48820e4110a0c03047e4fff62f4a1e990b7289ff616aa17470bed8381c2cb209d89efec300c1a092dfd85248296c68e20b8b0bd88a91263fb0ab305ad85d6c1716178b0bb582dac15ca1694997ece3f4127922fd8b268c3f45a612cfd8ba585aac19b209e09c7ec381c2dce2b08987ec30042c92378d0bed82f6c78fa217d041482dec3db616bb069882cc417a208c10f26835442e5d217d86f285f441a6216bb0f6d82c1c150e0a39113ec2e8c2f713c7d8b248bef42d761edb05bd820a413522bbd0bd28b3525f7b0c01069889c9417a208c095dec37942fa20b5512d2834c25b7b0b130538883d24b7b17cb051582e2c2c960a5b046d830cc10660a13155e4eaf61a160972955ec214c156532bd8bc587b2a457b233d04488bc3414f220bd0b2682de4447930bd8532825ca417b0b791f9ecb4c4549a261d1b2e49cf61b360a5b047182dcc1865233d9e1e825545802169704cb87b6c2fb60a7b05ed8e8f45c7b0c0105888204411813a3d925682f7414f2223d9b568b4c2787b0b791a1e4b0f61b3608e29a1ecc0f45a61243d84cb8e0f64e923860941ec80f42c91303d84488d772407b16db05ed87b6c2fb60d471c308af762d520b5499eec238c1866083305f98f9426bbb2edd10ee829e44c3a36ac98eec5bec3d5121dd8b26829e46d592edd91ae85924166616e505aa87ca42d52166506328312414f61e7b0f6d85f6c160e0a870b4b85d9c14720973041e8382c45a9235d86a385d1c3db617db0b6d879ec4959295d8b2482ccc2d5216651e0c820f26cbb16491b8e89e742f9e285d0424829ec3db60b7b0414826a459a9285d8b2487fc410520b7b0f6d829ec7e19279d8600859247d3a0c090ff8820a416f61f7b0f6d85f6c14f60bdb14c0831227d3b164905998212414f61e7b0f6d85f6c16f609fb0b4b85d1c10520de505aa8219412e6175d0be8835a26e3b16490b6285f3c2cb239410b728c6042fb61f7b0b8387a1c2e8e082905aa87fc463221fd11c44498762c920ded070e82f742dba09dd04578f9b45bda16c50be7859642dca2bed1a9a87b6c16f630b504144afb62c920c090ff88f84454912ded85d185b9453da31cd0be74a7b62c920b3310b6820a416f6177b0fbd823ec19f61edb06ed85f6c10760a3b06a385a1c14ae1f0705cb82d545ada17a504328ce341472097305dc859141a152d6d860082d542f4a0a390bdc831841771216d86f28c2d27cdb31ad12368d1b42f121e7b0bed85d1c4fea17cf0fd28d7d268db0c091836491b62d8a17cf0fd28c53260db0c01131a8238c639a17cf0fd285b9416aa0d47171082d1c1bb616fb055187aa411a2172e98d6c36c41ae217cf0b628c3d26d5b262d1c968eed4455a2f0d1f9648ab62c9208c919228b8a4495b0c010424831241812097104604fcb618022ee10bed82f6c3cf60849062483024118217710be785b145119392d8b36884b45e1a210c9096c592411923245171489f324c5b164905998a93411923dcd0b368c9144f9a0a7b0f3d87b6c2fb616970ba38e184580239cc93e6c300410920c4904b88bfd411813dcd9d7a89b342f9e16c518e64e7362d52085d1fb04c73616260c330b2d85e2c14d62f709366c35c43f4a314d0b7282d541a8e0b470ba387b6c1bb617db0b6d82c1c150e0a270b7d8349c3cf60c4906f6822bc4c6a08e3069182a8c2e5e1f9d13ba4c5362dca0b550ba385f6c3cf62381070e885d2549b2f0d10868ca346f1a17db05ed879ec4b1a0c01046085dc418920e1d15244de362c9209bb0fbd89762571b17d104144ce3618020bdb0f3d823042ee2178892c6c592418120bd1069885aec3db60b7b04fd85a5c10520de510344ca362c9217cf0b6289fd459aa248d86a3826a47dc1288d977085f6c3cf63f0d9bfa831225e1b1649160085a5c172e1edb051d829ec19f6082904d48a6d42cda35b49486c2d5410ca09729086c3004127a166d177085f6c17b61e7b0fe385b9c10920c4917fa8230416421f6d069782834754a230897fac2824736937f586d88c3d24feb0b1306198596c2f160a6b04fc82a946beb16e505aa497d61c262fb517ba830ca63eb09b5067a85bac5deb0b8b1b7ac2d6c4deb0c6305594ebd658022af58b4b8265c172e1edb0bed828ec2d760bdb067d8e9d261eb0b13107ac30cc17f22f758b2d85e2c14d5277586008a5d43d52178904688334411820a390b308e5d610c20db894bac59242e522d6490bac5b142f9e0d711524830242f113a758600859241a620b3105e885f44445134758600834c4166208610b108230240eb0c011308834c25f6b16c507098269413f13bb5870e825341a5d33b5864e833ca476b1f5105984f6d61b7635090b1e4d6d6109208091cdac25b4115d29b5960085a5c132e1edb0bed829ec17b632b51a5a8b352656b0ded070e8207417ba31d49a5ac300410920c490bf88a602616b093d05998f8d42cb21ff11a9a87b6c188e0b170ba28202c14861ed29a9ac29ec180e0d470bc482764180a0b549f1ac596444692e35858985a941bf126358bcd8ff541096085314d4488d647aa2a490bed85c1c3d0e174705dc8cf5416a920358b4187af27fab0d9b0bcd82e2c10960b5b0f2d89bc267ab17a5051c48f562fe21e590fe8835a43f720bfb041d8261a63ab0b0b0f4582e5410aa165504aa82a2c1bba1edd1f2a48b562cb20bb89e6ac256411f92cd58400829243c7a0c19048c879dc105e17cf0b6282c4c18660a5b0b2d82e2c2f1617cb053587d242ce20bf89caac296c6f221e5a98aac33143ca608329f2ac30042c920b33120a8d2541982205504b985a5c3db616bb053d834c41662) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eab044d8332c2f560a6b056d823ac2f360bcb1b958ce6c11461e4d04714ce6e63360ad7061c8b66e19461739069c83264533731a10b284c66e18021e3d049e87e8c3d7a0cfd05918ffc4193a3a1b104d85b5413aa0c37056f830e446363158904dc29247a360d3714a885a7414e21f491f6585a2246370c510b9c4f46e74d617db05ed8b86c166236c3062887d5c18721738970dc592416660b63180d4e86e2c920b3305b18353c109e174f1d3585f6c17b636c3180dc5aec3d760dbb0f6d8376c10760b7b051385a5c128e0d270bf387d1c3ece0e0d1600825cc187a0be50bae82d54105238eb06328368c2f1922eb8400829c42ff20a2d0f60878d271d71f510ba88799261d708011a38826245bfa0871133c49dae1bb61f969db5c359c3ece1edb041d82dec1b763a749ab5c7c8c78d5256b849a836741319296b86b3858f262d716490599821743de62bbd0414499ae2cca2e8a9d35c26ec6f1a326b8ba882cc244d723ab1e35c78f46f560ab305ad87d6c1716084b052d82a6c5f57203504194deae3c7a17a305f987af46056083291d5c344c18662ef5052d4d6ae114625ab854e833ca73571fab0535823ac149229510b4a835943eca1f790fa485ec41bf122ab86cc823f2795734ab0589830ca69570a5b0f2d82e2c109617cb05ad823ac52a2334a9b95c200414921f310658837e266570c3317ba837e27a570dbb06984b4ae11523db50598494ae10021e3d060c824642eae223c9f15c796c10960b2b0475880aa74570c01041c87f643c4233009e15c24f416c608fd0fe18339c3db609e69815cac441135202b852487ffc124a094906a4823a440492bcb8524834943ef123cb86a78224459f12dcb852487ffc3c521f49049288094111208e89f65c29241b522bd09b65c78f41796164b0b418356c106522cb8fb3828f2799736c30f5d8d4441bb61f9d0ba88c77261970801052487cc4116216889ba5c7934141d274b8f1e8226c16b62c4a99a5c2acc11ca204a9ea5c344c41e92d4b8be2823da6a9717c50f6b4952e3c7a0c13101a4a52e16661697062b8eaf27c97262505ae893c26c971e3d0415828ac1096164b054d8236c58972a510f5e4d12e3c7a0c3304198344c60971f930f5e4812e2d4a16949fc5c20043c7a0819050c83864123217570f3b878bc1b5e09010f8082cf446e60c2906e28802c6d152e8b842e827ca6d173b030fd28ac2c451616e5169848a2e16aa0d470f6d82c1c150e3b0b05c58dbc41b9e16590f1c828e417460bb89d85c296c5ea12b0b860082acc56660b5b05b082e2c14b608330f1c85e4c2cc60dcf0b72859644ffa0b5505cc8351c3db616db058382a1c188e08c1051c8e5d42e89200b8b99835cc4bea17cf0fd282e941492093d0599829e444e60b8b0be5835ac52a21f4919b985a5412ca1f6505aa8373c1a8e16590f6d82c1c150e0ce70b4b825cc4ee61e990bcc828e411fa1e6305dc49dce4ffa0b6115e98bc4266e726730fb548dce14f231729eb9cc28418012d73859985d1c132e30bd05aa4a5ce1a8e0b5498b9c37146ce521738f7c85ec43e912e738be285f3a6ce73c731698499ce2f1617ab10e24a9ce12e617e505aa489ce175621c49e39c30042c921eb9186988b0c16c2283315998d8cc154a34b3041985e4c10a608af0b7287bb42dda0b5506a387b6c16f60c470f638229c134e08290b6682c2416ba1745053687e843eb20b749a59c29242c920a5b1a3882e2c2c5217cb0b7287d24491a0b549d99cfb841a8d2b33855982d6c2eb608db05c585e2c2c9616cb052d825ac1456083314a88fa4a6c673c9314a88824c17160b5b055987fcc2d2a08eb04258796c5ea128338b998fb4c44a6273d05c585f2c52a236d310e24af4e14921e5b06ad8212c2c9608eb05e585a54131217a9064282b927da7094d0548834ba6da70a4905d585eac1716178b06b587b2c3ed6165b04c485a5454a608329869cb14c1ae6265317708bd842fb60bdb06518e54c3c9a172f04a6834bc152236c29ca9c894c11c6179b04258796c18660b7310044994e2c9a22531d914a94e2d0a17a905724894e11e6177319d84b14e14921649154982a947f260b8b0be58b64a7f270a490b248296c10660bf305598236c2c960a2b16c9c5b9416aa0d470f6d82dec105209a91b984fa4e149222f104c487d24538a32f09549c8b8c612629511e49c5f2c14560b8b0b258296c11b638d09849c9c8c5a252093852485b2c2ed60a5b04c485a54106617a90b4282fcc63f92d13852488f0c2e5e31e31e0982e2c2d96176b052d826242d2a08330bd485a142fe631fc9e09c29242c9217cb05ad82acc2dca0b5506a38231c3db60a3b05bd8239c10520a3d04d482d743e9208af0fd88214c68e2083298f1c2d845a460d4d167e8a26410960b550475825942d2922e38b24824f416660b630f4a89c8c5dc217db05c38591c5d46295117d182e2c16b60ab306f98b6f42f9e17a50432825cc2d2e1e9706cb82e5c3db60ddb041d828ec1ace1687060b87c1c19f60a3d051c820a43cd230638bdc836e42c86096297d1c5b2c2ed60a5b0b4a820cc2f2629a305b08968c11f232c292d1c21945ec226c294d1c292445e209890bd487d225d4716490be5828ac1716164b052d8236c10660ab30bc98214c115e165904a285d1411f20b09148c820a24e47164d15914ec8e194620089591ce10c3e9a172e9191c5b2c7b620d889691cbb842fb60bdb1ce188f0c2e5e384305d2829242c920aa30b528369411c617cf06cd85e6c1716084b0be582d6c3cb61f490559820cc135208530b72820a4523208ae91e1c59246422082906f28df84474939c385528ec0c10ca2f611c2185cbc6d873483060049b0e17560939062882cc26587165904a248b0e45fa28431ba18373c3e9a172f1c2182a8c174a08e317788366a6e8716e50600859243e9a172f162187b6c16f608290be88910c16aa0b470fa38376c10760b3b06dd8ec0c14623ffd13fe8788415a12c4386a382d5448870aa51c21c2a8c401128438600859245a62) (ReplayFast.packedGroup 6 0x1edb06734a63e791e08e31b47878f45c2e31449b47c78f43f461ebd044d82e2c1436388e9e47c78f41b360b8b044d8c512711f1f7305b9820b2611f0c63119b4823e2f0a081506c24bc3e3db60a7a9b87c24f46a4e3cc10f81834ca661f0dc30bcc820ec120e08389a87cd1841079250f920787e8c3c7a1ebd044d82a6c1716084b052d87d6c781e0dd31107c2fcc5c613c0f85b989bd2581f3d370b998f1aa481f1e3d04718366c2f360b8b04258226c2e961ebd157b827143d8a1ee106da8ec225bef08350f918238c5ce2179b0f708212c2e953ef7957b8f4dc2e6626f79e358ebde78ce3990957bc78f41a7a3c6b0b998d41c16e61f7306198596c2f160e1b04164fdde10020a490f1e8a8dc13220d910f5b828041602088b19db834f444ee08e305cd85e6c2f16084b0bd58796c64ee0e150b9c4c9de5e223c6a913bcaedc70ee3c6b05b9891de78ce0c329c3bc3854138a1ec50b6287b841696178b045585eac6d6d2bb797ab88b5a676f1e3d155b89adc3d7a089b05c587cac17563337070a87b142d8a36b78b4c824e24d6f3917041a8b9c2556f28b7047185e6c1096174b0f2d8ecdc5ea23d36945bc7c8c3c7a1ebd044d82e2c1a9633371d9bc27143d8a1ee0999bc9cf478d52337845182aca7a6f3de7100b4b4de3eb60ab29a9bc318c7c6e1e3d1d8487bd4722e2ae69f1bc26d47d2e22e717ab83314402d2a378f1e8308c3c7a088b11ab8c65c16b61f5b05c58212c14b60a9b0fd187af47bce09fd059187bf4198a0dd305f98c7d45ecd25d786518f1aa73af0aa104e082e0263af0c0114a58342c3db60a570b5d8376c166209db130448b5e3c7a1e830b4185e8c3dea0ab304f582dcc1896095b06e94bd5e16b61f5b05c58212c2dd60a9b133348d5e672e08e306cd82e6c2f360b8b0bc58212c11360b5b04cd87bac3cb63e970f1e8c15c19ea08350f5e85e8c2d060ab305098374a60af08010f1e823d43d420b810f608865c12261ffc99cbc362c3f160b8b04258366c7d8a08e29ccbc5bac68ce1eea98cbc328c4de9219786da87af27d2f08010f1e8222c11c63b0917388366c1736179b05c585e2c10960d8b044d85eac3cb627170f5e8dc5e146a2c78938bc20043c7a087506c182e0410660bc10410838543e7139178f1e82c8c13fa1efd15b3827d25c2f0a9b1b0bc212c3eb626f49d0bc20042e4617d5067a831343d42088d056082e02702f0a510b9c4a05e14920ba904e84805e3c7a0ab3139e82e2c1136274b0f5e830cc7e2230c09ef3c78f416b61f5b05c58212c1b360a5b054d8b54411c52ee7856087b043e7126e791208e84410912ae78f5e882442dd522e78f1e8bd9c3d7a0c9b054d85e2c10960c5b0fad8354c52cd2f678f1e82c8c3dfa3b7106e94ad9e2dd609eb05c58312c16b6095b055982fcc1ba529679f288374a62cf17ab0f9c4859e3f460c631b334b99e10d21f489b33c819c156526678f1e827d4740a1ef49933c7af42f460ab29e33c296c3cb6346785c58212c11360b5b0bcd8b29a40cf1e3d05ad87d6c1716084b06cd82a6c53c133a78b24824f416c6175d0f348b5cc1472306294d3c24f416660de30bf185cb25d4f093d047e8216475213aa78bd187af2554f0c0105dd8301c46820cf09653c78f418c61fa305598c3043d7930a785ac823f2414f0c0105ed879ec10920c490bf88fd02564f08010f1e82354724e0cde9693cc09c156535279e60820e24a4f3d4106244e49e17aa31f5067a87c2c3dd621e114134d89e166616b3042e8f262544f0c6904144c89e2c92172916954f09e16662af518b08b01a484f1edb0b5d8d1d2504f31f51813c228c11c520278b248f8a410921f291a3a8ef1e16660dbb17b0820ec3de6311096e3c5b6c16f6220092e3c3004127a16bb04dd87b6c2fb616db06738381c3fb2083906cc82664798f08fd0bac82302698f08391f9882cc2718f0aed05b687d3a618f0801055182f545af208e306cd82e6c2f360b8b0bc58212c3d5617ab0ba587bac740e0cf50f6087a843dc12e478400878f4111608e306cd82e6c2f360b8b0bc58212c1b161eab044d822ac2f561eeb0f2d8e81c186608330bfe8b61c470f1f55046a833d25b0f08010f1e87af41b060a531d848243c2e6e28250f608d7441c2616989543cc2441b3532879c438337c10fe17bf1a838328c6ad5388785ea82a8c560e350704718e4a43cfd370786cf87a7c11163d289583c78f415c616e30fe98222c4761350784458ff5411c539078400878f418320e190b9782534111608c31c214e81e10020a490f9c834e413220c389603caef416aa35050fa382f4410763d2a9003c359c4f023b6a97fdc799c77f60ddb04ed4efee2cce1e670f6d8376c2d76177b1d3a4d7ee6a822899181d85f6c17b60e07065387a9c2dce164905998c4ec6376097305f282d545af63b7b05b387d9c1bb6083b04a3836ec3cca0ca905984edee2c92163d051e85aa42eba293a96bdc30042c92093d05998cc643f4a082917b082dec2ef62919059887b6c1bb61ecd069d87e9c1ace16870b1e828f41c163bbb0b2e8db0c1632171905dc4eeee1802093d06ce82b44188216210490878843e5a099313844c6ee18020b331f9d8c81476d6163d0f798c5ac10ba0b5505bd87b6c1a7616bb069882cc413722d2505684fcee2c92179d0b1e8359c3ece1edb041d82dec1b760d31059885f444aa1393b85c9878ca527721db04144c4ee547632051db58bef42c7a16bb1ba08c5aa54770b3304b982f9416aa0c6517b08c8145f79383b8bed8381c6409303b8b4b82e5c3db60a3b0b5d8359c19f6344095edc78f414b61e5b1eedc2e2c1096089b0bcd8238c2e46314498edc2fc4170921db85bd879943db61e469b6dcd36c3c7926db862987bc42fa61689057c8261279b71e3d1a258d36e3e8617430f5e4e36e61960a76946dc29242d2a3b5b055985d9419ca1f7910b94ed6e1c262fb50be982a143ef13d5b86038c8125ab71663113585ccc1ae609a50709830cc14b6165b0f2d8356c1716178b04258592c2f96)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9d041e5c88616c60a31069885d4419997c21860085924141208c10b6d8276c3db60ddb0b5d829ec1a8e0cbb062482d542e520be532e05ff063eda08beafe0c30042db608a704d3823042d9a0a0904365ef0619ce16e70f7387b6c2fb60a3b053d87dec18763b2eaee0ca3143c796dc1860082304569e42c0aae0deb049b0165c18418828c28b8308c1041e96706564216dab4e0c5b6c18761edb051d8301c3e2e74c0bf60c30043fb60907046085d643fb156c18bed99b061c0e16e731a05eb06a9820b553560c351c2e8e1edb0bed8339ca68142c18b6d830ec3db60a3b06039d3063dce4b80aa60c30042c925f8104b8835c411520b710b9495d0419ce1ee70f6d828ec2d760a7b061d9ed02ae8361413ea08234cd6817b4184608844414616b419e6083004f2820932a9a0c381cc683089725c050d066c2e1f8abea0c24f411fa089322a08f48413e67f81042b51506180279418f8b82a5c3db60a3b0b6d835ec54816141a82083004127a0b3305059d104137a35ef0bed826ec14625c41042482184118216db0f6d8385c3e2e393aae20c35ecbb020a3b054b5d1061802338f14978e8bc2fb608490460826ec10c20a30a820c2ccc12e609973fc0c5f6c6c815f8186249be0614f6097b06bd87b6c10760a3b06738241c152e4b81849e8f3046e1e09330fec8250c11f95d8185998282c665d4d818400830043c7a093d059987ffc4fbe0c49053d859ec3cf6097b0f6d8376c2fb6083b0b6d8339c2d2e16fb0fc387e5c13761747048382d5459fe0b15070a85b14bc0216ff04ff82adc3e1e1eaf0fcf82f7c2c3e16e504f2833bc12e665011f829d4041132179905cc823f411820c8305ac822843d7a1fd91e7887c8c3d8608e3045f82e6c7d2e178b05608c59aea0309d90fc282412ca03093d0fff859347fbe1e4d045f82efc7cfe1ea912648e82474555e01910f859343c7a1ec515ff87aa418a26401360082b8c2dc60dd30f2d87d341096087f0bcd8c062d8031e3d1e7f940043e7a2abeb200c2924164a1f4d0f4f82a8c11c630090b9c5400610021e3d19ff87d5411aa0cd51f1f8e4fc19bd2bff9ba482cca67ff1ea91557835cc3e9a31ff1fbb8233442ce0b3e98ffc2004127a0e010b808e13c19fa3a2b047e87b0c5bee080e9e7fc91b45a612cff8400878f43ffe3b7f060c824642eae082f0f57836bc10de22bc9dbfc7ffc54fe16ff04ff87e7c17be0a791b3f87934177e3e7f0ba887aa27cff0b33052e8c3226cff0b3304f28bcfc12e52a7f910f8593414f208010f1e8befc3eaa08d5066a85c7c3fbe163f1b9f4befe577e2b07055187d3410fd2bbf91df8eafa677f2667047148efe14921e2505928317c537e1f4d0f4f4a6fe57b60c33040982c4c13de0885044c8e10a757f3cbf155fc323c7eee3ecf065f4f2fe3c7a0b331f9f8217412e60df31e9b834f4563d3f3f95578bcfe1ae626f69b9fc2ccc7c7e0cdf1a9f8217412e60df305518d41a6a7f1ea906288e4fe154608e30446899c417353e3f85a687e743ebe1ea91557833d4191a0d7313358204c56cd343f87098344c78d5383f8619820cc1a2622ee901fc2cd411813fdf8fff8353464d60bbe93efc29243c7a1fff06d8835c462be16ff04ff82adc3e1e1eaf0fcf82f7c2c3e16c50589830cc14b6165b0f2d82e2c2f16084b0be587eac3cd6089b0535823ac3e92395f0f5e829e42d4a1e3d06fc8fb2c3ef20b650b298260c1709395f8b5282a642ff1315f8400878f4753e2e9f0b628db4448be3c9f0faa82b5416260c331d88830b248bf1e3d0fff82b8c3dc609e30f99830cc2cb61e5b0bc58212c14d60e1b0f8d85e6c1bf20c2d041682454133a0d0d05868238a5d3f0d1f0f0f82fbc793d3a9f8400878f41832091918d64f27e423e322704668bc7c162a16c504f7823dc7eee1fee978fccc7c763e0a791d7b4ec7e14f22b1f91778fe3a663f0a490f128349413de0b1319954947e7eee173f059f898d463c1211f8b268c89a7c3f0bc31d044b87e2d8a23810ff74987e1666176704cb891841079221f8599829ec3cf62ec10f6d85f6c121616971c1e4807e2c921747046385f6c14761e7b04738949a67df16490f9485aa476492def8f5a85fd26bdf1e7b068b8225c1892376f0f19487be1666174704cb8a9ca6ddf1f1312d549bbe2d3a0cf29d77c5b6c16f634b5041448bbe739e2a6e9e77c592410920a7b0f6d82dec114e09a7041485b345edf0b5d0fd64ddbe16e20b9293b7c5a5c132e0b970f6d85f6c14760a7b067d895be1892216f04244a5be696a0d710414485be2c92242f1b204b9be1092348906a2499be3d3217a506824a9be3f463faf0f1e489be3e920b6515c04b1be12e616970f6d8f56a70df31810fd2897e260df08491a4482d127f5f1ebd044d82e2c1b36220f04714aebe2fb6174704cb8a3227b5f0b330b598ffe26b5f17a50f4c82412735f1f9904604a6be180216490690825c47c2232fc9b57c5f6c17b634749d57cf3043fb12aaf859985d1c2ece099705aa8f984107924af8b41878f2715f16bb12e387b6c19ce3cc09f97c20042dc209f5041085b62765f0c491597ce0bc1091332f9e60824ca465f0c010b248b4be10c217f1041485ca41461292f849e829ec1af61edb051d8339c152e2d8e9d17c24f42db60c3b0f6d828ec3e2e1ee716c7490be3fe23b4e9c17c30042c920a091ba7480be12160cdc9fe7c592416660c49042487dc412e208290534859a416aa083d12e7c7bcc2cb939cf8f1e87d6c10960a9b101a4fb3e119a35409767c5d34476936cf844b8ce3c158609329567c30042c92169704cb82e5c3db617db051d829ec17b60cfb0624821246e9f08c104048ed3e12e2082895a7c30043e2e0c97054b87b6c10760a3b0b6d8339c120e0d7b04608d49c1a420c489327c2924134a2b810f8982a1416ca0df90b3887d22489f080904144e13e10020a490f9882ac4531d3f8f9e33820ca5f1f16c511c0823da4f1f0a5304298f4da571f17db11204ce3e127a16e7044b8b63e11fa09330601878ca731f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b32ae84c592414d2677104145d426111609cd3a045942611c608a310b35e4261b360b9b05c585e2c16b60adb05598228cdc217e098400878f43eaa08d50b8f87f7c3ebe0cf50b7587bac13d60b8b04258312c16b6179b04ad8cf72b813172b0675880aa981353d105aa5d02610021e3d26589b7c4197a0abd057185b8c3dc617b70b5f90c841ba60a5b0b2d8256c1716178b06258362c1c3609eb3478821fc17aa0c2d067a827d43d4216c105c05b7c610021e3d2e389c7c4183209190bab820bc1b5e6321115e5c7c614f27ef0a8f8c214c44e161f1855085a8417097ef18400878f4e6e247713448913c43eaa08d50fef87d7c2dbe0cf5131a85bac13d608e305c58312c16b6095b0619820cc16e62abca278d7244d1e240f0ac78c9e3c7f1d68f18fa68bb844dce3e291a888daba81e33f77065f82cfc4c6a251f04718228c78d56771921382dea8ee34b710f6d829ec1c120848a5b8dd5c42c9173718b2482a7cfa42667122b88212414f61edb3ab8c2dec13f651b10414515c61802164904048282410520b7b0fbd87b6c2fb60a7b05ed8312411820db10bb88cc7acce35991177089b9c7c5217db06d882f6c3cf6331f1a3a8ecc4e7a15c718b2482c542d8a40713fd8827bc470217db0fbd85d1c18ce2ee1041487b94b36140719b8e8b4c2ff63164925d882fbc470231810bed87dec174608290f72994c45e614bb18b2498ac42fb61f7b06fd85d1c18ce2ee10414946c4d1223f770f7287fbcb3630b5504328987c3e9a63d0a8d8c3004127a080905ae8212479de0a7b0f6d87b1c114e09a70b6685eb43c8652b1053082dd2a5631ee506b458ac63cf60849365883824d1216cb19fbb8b87a99630801052487a0413021f31055882d24191e098f070085c04101e1f6d3b9882c543d8a2df712875dcc614f23ef6ab98c5924119a3ecf1f1489b9c2fb60bdb0f3d8d1d4404e16bb1fd28fb82ba63093d070385b9c65fa50a11155594c62cb209d91ca085f6c2e0e1e870ba382ee47d220b54a098c23345dc217db05ed85eec3cf616c706e387f1c189208493918910c29463096d131a5c8c6180216490fb88829c118208290f3082dec2fea1edb06968a5aa88630c010b2497f44cfa208c1067885fc41052321106028cbf2bfa367d10600824f411821e61368859f461802178105908ea942fea0e090bba5cf4675de1648a9e8c80bc166563d192e782cca87a37ec1047e5f7462c9208c906148222cf3a175d1849e8200c16060838a2e8c3214579579d18b2482cccc9220aa50f9487e942cca0ca90624829ec3cf61edb0bed85a5c1376176704b9837cce2a20a79316885934166162d1a0689ad443ffe082f0b8f87e7c18be09ef19f78a574169a16c506cf87a7c57b60b1304b6830ca81a31fff04ff8347c67de295d05a6835fc10fe0aa30b62825b4560d6b51b9a88233467dd73518fff85bfc2c3e1fff26a882efcdaa3174d059853546154608e306cd82e6c1716178b05ad82b6c6dde0ab2b8a8c7ffcb4a2295d0b7f827fc3d5e1f9f05ef8587c117e0a792a2887db488a15a518fff9c1442dfe09ff0f5787e7c17be167f0b0f822fc14f264512a28c59347fbd64518f36911463c7a16c51e9b834f44bae3506b828ccfbc2c9a6891053c8200414925b9122c883204150217490bdb8fddc3c6d5b918400878f43eaa16bd0b8f87f7c2c7e16df0faf82fbc2cc631f50b628328c5c8d4591b4c882a7cb3231f4d1b835a6463e9a669130c88e41c1a5d6191ab488a8dc197e0b3f0ff78af6c2d8a383eab48c323c952166918f1e82af42d7e0d1f0b628ca1a95230801052487cc4156208f70b628fbdab92308af0b9f8367c1afe090f1fbb59246ab824111288894244d12370910fb685cfae1230b6d1e52542462c92471104548312414f61e7b0f6d85f6c2d2e1747318851c46119a201f0b1e82d541ace1edb0b4b90c42c6230b552188d6684189209712a885b446181a17f5050187ad2aa230b331b20827942fb6097304b385d9c7b5d711184b68243aa2231fff04b6859fa82237bc12470838249c216e118709833ca9c230b330424829ec2cf61e7b04bd87b6c1bb617db041d8229c134e16670b7d85a9c3f2e1747048382d54e7c26fe13808825ccff42085d23f05c046166616b304858aabc3f5a0b9d0b665bf8616660a0b04b982174f7c247e184b88dfe2f7c365610b728598c3eda176eb9f0c7ffc2dfe09ff0f5787e7c17be7fc12d7099784ba427fa0b2f0c2ccc12e249e106368242c11b949e1849e82ccc14ea08fd27708242c3f5a09cd0b6653b8616660973046e87eb42d9a0c5d2c5056b8616661fff0505825cc1ae67f6104b89e3843d520a5d05df8793442ce16e5063c833baf1c30c010f108311413b148e18b4b8ab3c3db60a092070c29ec10917f618600824f41c120849053d859ec3db60ddb0b6d8229c134e16670b53823042cea08dd0bd685b3416e20c5d2c5085b4c11f96561842e9b184e2c208490b3d89dac82c17161860082824175a45c0a0b0c3004127a0a7b0b3d825ec443e1edb06ed820ec169a16db05638209c118216752d90823f43d6a1f8304065b186127a0b710624859ec12f60ddb041d85a9c3f2e09072c50823f43f0609430fec5fe8618020b3307048212414f6167b0f3d825ec3db60ddb0bed820ec2db60d870b4b85bec3ff61f87056385a9c3f2e09bb048382304d3420972acd0c2334443d69a18fff92284ff820c01042e9da843d520b712fe082984146176a1860085924127a172905a893284bf82097504b0823f460de08f90b49827cc16060884a650d62845d4e1e930456827cc2d1a0ab4ac50c8e44152608aca450c59d4139a5fc0a850c25645a8160a18f1e82b8c2dc60bd2af90c29243c4a0d2504f782c4c1bf167218b8f87f7c2c7e26f4ad90c24f44722080d06018200c4cd563218fb6834ba86431f6d0b5f5f4863eda0a9eae90c2ccc14160c0105999f08410920a7b0f3d87b6c2fb616db04538269c137617470f9385d9c11820b55048587eb418da16cd0530859d4e442) (ReplayFast.packedGroup 6 0x5fa8b8ecc2004149217b1043888f42fdb34d6934e097aa49cb14ed9a86c82622edb316490fbd85c1c3d0e174706338259c2ece0a173a6c9736410520de519d3573662c9208c9063293022e9b30b3337d4820f42d660be5373485972d1b308010524837c44da150d98400829241b121fb11e8288f42deb308010f1e94e649ab23d7905ad87d6c1716084b0b7582a6c13ea1ef50bea87f543d7a087505c05356610021e3d26cc827d43dea17d50fea82e0410ea1ebd044d82e2c1b363018bf2cc2f6c7ae55e599ccb91e62dcb30bd504fa53966d58276598bed8319c2ece0c010b248b8f4cf327dd104248ff3ce49162598f7a836d46a6d7c59a62c829dc138a7048a62cc224491520ded334c8243a88b340590f1e5e16614f22a36ac2cdc164504a4f98a42cd8164e0b3434105918ce5ac0b3365127cc501661496164b0f4d8c512df33232304fa53e66100209f51b8b87bd2cf33091d37c051e6610021e3d04fa87bd42faa1fd52b4c54e66672e08a30fc597704109617a3169b536663c7a16eb0f75996661716084b044d82d6c2f3608e30b918228c64cd61998b75827ac17160c4b04ad820cc495e70a8ab4cc2ed48d31669985ea884a28d330db513a05ea66127a0b7b0fbd87b6c2fb60c070b738f3046a4e1fd906cc8f35299337dd1122782122a9330801052487ffc19020a810b4087a442e921e570fab82f5c186e08b7055b826dc3f6e0a792a8c59c662c921f51049885f441c1a0829063287e743d52163d0bc6836343d46092d0b5a5d46613c20d88aa8cc7fa48bd2088b3b0c859b47eee1e37070e87bb41aae173704e2963c2bc33084b054d8c5129c3338af11da5d86698321f75350c820941aae0aed3ef45a866d8320d5705bc8274c4ede2c013e0cdf744ea115c19a5a493ba2d8330aed1fbb53066a8321e36ba0cd7fa412795419849e9dfa42caa0955160085a5c132e1edb0bed82f1c65fa39712ff4da7241786088305065dfa616f239711f6785f6c9bd27de935748cbf4d3921f0904e285e64b5d17de98fa28d52cdbd3343f123b537a6cbd2082506768355acbd30ced3574517a616c2088b2b74947a415da089106ab547a611220d571e3382714969208332774cb03c739e66e8ab74c2a443c6d66e98f1e88b5c3d063b08ad74cb56c3dad6ae986ab92ba6fba24130b974c5f6c17b668e8b174d16244f8a60491120573a618020997157a85f6c1a221fe11458513a6f4920a3cbc74c7b6c124e0b8cb474c300417c20e110460543a611c61f231e10503a61002089b0f4d82e2c2c960aab0b758292c15b21ef51f978a612d6d34269041452da612664369069954da61546170cb1b4c2dc4e4914369849e82ccc16a61f533644535a617b62e3d3360555a67c963d72b2b4cbe147ae65e68bcb4c28e445a9596985248226c15360b8b042585dac105629511d78579a6ad823540b734c319416a94e6984668237aecd30c1510b3559a6798235272334d22243fb17a69853882fe2b4d30a7106165a9a63cb2095920445c9a6185a0d89195e8386a84d3243d05995f1a6644e3e28ae34c2d8c1c0e0de717ac5d1a62c921f7b0f43820a41bca17d10bdc5a1a691c22c00a434c30ec6c5208fca834c24f41c0e16e7115582762bf537dd12dd45bea6e9520de516b95dea6715e0a30abd4c5f2cc5520b8b0b918b0f2b7530c010b2482de49e122c010b4b8265c172e1edb0bed828ec2d760bbb053d82f6c19f60c490424820a4b5524aa90634833c42c420a30af54c2dec3ef61edb0bed99aa2ad535aa9062459aa6180e1f170b7392e02b553296f0b245aaa6e222384ea554c5924414e0b71041458aa63c7a082b042582a6c754d6ca98bb282612995316e50f225d2a62c920b330fbd85d9c132e082913a4820f291530a7920545c2a610660c3305f989d2a81531e3d049e9e8a414ee40c9231482e5412aa2c011c2785a5c3d2e099706cb834f419fa09c51ef38805c3db60ddb0bed820ec180e16870b7387c1c11fa093d1d48822647a9608f70f4c9fc2414721783062182ee414c61776a314db0a4709d7a29be1482c2c58020997247085f6c121e2f8f2c785f0a6d852088b1c275b0a619fa08d939a499f24d0524fc91f7b827145bed68298f8a8f5e4a8920b5b0f8482e2c1a9616eb3be493f26119a080ebbe4c20d43dc209f4b3e4deb24a79217db04458fbdc5f1e73c984e2829daa7931f7b0bb38265c70c20a3d064e9e924141e17230b1a87f3414362bf9070d5a7261802093d05ed8381c3f8e16e7047e8ea943d860c0d0f3a8350c118217210bec5eb2616c27cc9040785a4414ee088b04e289ec4e0917cc9b8648b8f417b624f10bed87dec132e38613d24820d4141e088b10b85c32614ee7f4937a4903263e2a5448bfa4c2a242e2a1e88b7a4c5b2c13960dcb05c58212c1896089b0bcd827ac677d4b4984e290922e693164d30a4829dcda920a9104a68203ada93094d04078222c138a093d232485f6c3f8e16e7047e8ea941baa7048b0a4c2534101e16910445919242fb61fc717c797e24e091464985bc8fb3af493164936c482ccad4930b793ee89a3c2e49308290bf882302c4931e750460509264f62391717385712614ea1675047e822d411815449854a8f5e416b630b11c6d5612618020c110b8882302e09309132ac4830cac09317db2024c5b9c112e7188afc4c24f41baa16351d528283ccf1308fd23c4c592416660ce70b7387b6c2fb60d670fbd8265c70c20a3d36c4c7e742f3a246104145562676223708b2c4c328c2e714589860088d14b3131fe106888230293132e5115425c626127a76891b67834cc181a0a0d0f2185c0c11f976899342824f2ad131e3d0419830cc14a620c8ad44c20042ec20ce105c05ca26868208a319cb58a26127a0b33046985d4cd91308fd0449825cae9130a49054f8203c3c6e1f48bc44ccc44411d588984b6833b43e9d48898600824f416b20d592044ce6bc11f97f09849e82e642f3243d0a784d04c4ea12164d177085f6c17b61e7b062482124ba121649101382d547f4a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60e584e285b142d9e091f11c085f6c13761f7b23b259d962dca22d4a3b2c30042c926d51069885d441aa208290ff8837445f020848aeb2c2de4127a0b3331528208c144616230f118248c2ce60baf041f87fa49cca08250b678222cdccb3c67375253996111616492cd285b3cb74a0aef1caa961942db609db05ed87b6c1bb617db0b5d829ec19761f7b069891ce49e4a0c69041856196a0ca752504bf825b49549506586008592414f61e7b0f6d85f6c16f609bb0598834c48f4b175106a888802b74b3a6b0bed82f6c3cf665253a92928c412fd7da595c79769618020bdb070387f1c3fb20c0d050682584407d59a5a0d282f6c2fb66ea51caa8e9ac15dd41a5a7529fa9672aa6ea4af52c298411816ea5867692a929d4b164905778db0c76d616bb0f6d82dec150e7e24a552c30cce54b0a1304898f1aac54b164905999a2942e3a1f1d225295b143fba16552412512961aaa0a55241285f72d14b50a5052a98714538150a5849e9fb14c78a16550f6182f0ccf114f258bf48209410915725853d825ec3db6083b0b6d8339c104e6e44b992c25b4b1e15325a518825b4a44a08e2be92c7e742c795d258b24828f42cd22ca4ba92c2124984a0c48b292c592411c67a25053d879ec3db617db05bd82a1c2ece7e25a312858f4147a1f9d0414825a43cd217b8a312c2e5445a97a25842483124984a097f04b6948964f1e0833052d82e2c11360b5b30625309618020a091c178230416f60b350b109e3a2d04b5745257452096c20a1766b812c265ca38950258600824f4178e0827061387b6c10760a3b0b6d8339c12f60d070460821242cc23e1f0fec54f1690d208c0b1e2d0d14928a2c010b4b8265c3db617db05e385b9ccc8945c58bfa82f1c3f8e1edb0bed85a5ca38b2c0121225871616f65b450fbd5fb16928a64c4af62c2ccc2c5e16af0b378b1baad8b1649059985c743e3a16af047f82bfc1b7e083d05a68359c2ece1edb0bed85b6c19ce68c4aa62c5dd42fe964c5aba2909148f1217db3462c7f1cdc8948c584158be446db550c58471983165c621e3d047185e8c79096f45ac249cd129e8b094f04619ffe2ae8b0955160085a5c132e5b458f6d85f6c178e7804b9a2c7f1c8091534586ae82d74d6d1434585a691e24848a49450bed87f1ccc89554586ce824d416594545859985a2c19160972b4a2d8914928b0bdb127885f6c3ef609973d248e182bc8b1fc52b545b916127a62451f0f99912ac8b27110b4a599161802093d0506830341a6a0b353922d892411f95245b3428337ac48b5ff90600509163ef6176704cb913a470c14c45b02282d84a08a29510be582e2c2dd60a910faf823b415e9504584488253ac08b498505a182de4ed0a29510be587f2c18560b8b0bc58312c17560deb05658206c1b560aa329b4832742cc628171d038293411321e5d041e85d9c2fb60e07041c52616ad0a768514a885f2c14560b8b0b258366c11b64ff8bb42d7214129d56858b318b612cd0b0b7933828253c11225c850b36838741bda1f5f0b6f8230c564d5c858600859249e0a1f5f3782935a4cf326ac12f5485f6c10920c4904dd8319c2ece3fcf16979b702de0b08c32b8253c16119a7c692b9855c1695d27c18b382db4143ebe43051ebc82d6c171616eb047685d8c19e9430584769f416138a08c33f045b4163eea08cd04458271419da68052f0285b7c3dda3e4b3f02944166a8261058bed904163f8e7804bf02d662418015e05b39082d6c11b60b8b0b258352c2d960d2b0bb5837ac1b360a2b3e028278419863018be02c29241b12098904f88b72c3e920a290f865101616265a68bc02dd06465f958058f4e833cad00b0a9d0509980144c9217ccb002c228c153a170cbffcc38743ebd5ff9850887c4411814ff998478238aeff34269177055fe6b5120ad90b6c8200413120d8904d085f04170153f98400878f418323f8abefcc20043c7a51f90faa823542e3e09f50b7582e2c16b63d79053c8c23c761151f9b57c820bcb5f141f9a77c827143f1e3cff1f9e53be6457a3f8b0fc755be61802093d3b9c902e411815af9853c8d012d5f31fff3a7c87c3c3f3e0a792f2c50be6153a17130679573e63c7a0db5154399422e9f308d93a3c858942fae0af70f7b828bc3e3e179f052f8357c3fd20b79053c90de411164b78bbbcc78f42dd609eb05c58312c1136095b17d552de63c7a47990b758f76c3dd5437985b0878f413a6088b3f3c8d944138a0d8b052582e2c2c960d9b052d87a6c11c608330b91880d2fcf3164f04129a9e42d8a09ef233c837b46e0d4679be0c88e04b4f335f916005a9e6d8f20b8b06c58226cb8120c4b04f587faca1716c79869585dac40557479840082924f97217310f98822c419620ab104ab825dc2dee0bf7058782a3c1b1e0e010b80926e43e1240c90ff4829e43c7a4d991c27834f42e4617d504718366c2f360b8b04258226c3cb609c51e9b8f36c5a967c58a4dcc29dc2fd208250f1e8224491520ded04459f4e4121e0bd504fa833d43dc217b506a582d2c1716178b044d8386c86717cb9b65c970e2b97317d51e385b2e6b2720c951ebc94e6416b61f5b05c58212c2dd60deb054d942e63c7a3a1718a2502e63cb20bd1283487f642f061fb8bb9cc266412a216b8b39cc2e645901473986008592416620d3106e882184105217290bc450ce66e121ebcbe9cd3664162a6198b69cc262c123a4d69356097aa4d3827fd93b2c564e617aa0a79055194e649b3208e3067a8366c17360b8b0bc58226c13363056b31cc3004d4d2093cbd1cc7e0c12895a398f5c8c31ad4730ded04da82e7ae47308010f70899141701423985b19d74413455c39853c9bd62d87328090b5d530e617aa09f50b75827ac17160c4b06c585f2c1b964ed8b81cc5924166617250f9282d52ffb31649059985c743e3a0cb70b578377c11fe0aff041e8359c2ece1edb0bed85b6c7ae666c0beecc2624e3b20d88b6ecc30042c92084906248ff3cc6d145d985188a584cd8159d9842183582d3b316592654527661122) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x664d040091e341701614d84008260481924cb4af26c2004ac9a098120649fb52ac9b7a4d3326c222c129a7d04bd26d67d4b8e95a4d8400829243c7a09810f98822c481927f490b6582f2c6d960b8b0b258226c1ab62590bc26c2a5452a22ff93e46521361a9a74f8b826c5aec2ff60c070598827643fb2175106e185b0c46020858b3c6cd9448f1b0d8b0fc58292c1716084b0b258366c3eb61e9b2ec65f6362cb26d8caec6c2534594d6d8d8b72825129b1b0c251d575d636160e0a873baa59636129a399729fa5e636127a09bd04a182164140a1632a8c6c2e2c2f1616cb0fe592a52bd1b0b790612995a4798216e70f7385f6c14763541061d8f5ca951b095516009b0e41261628d84b083032851b29512bfc5f2363c9a6508ae46c7934b1e16c8d8b5a8340c2f19748dbe86895aaa91b6f0d0b6d82f6c18761edb0bed828ec178e09270b1387b9c434a0e0d12b55bc3618020b6304608db0c17a216bb04dd87b6c2fb60a87040b87f1c2f723aa504b15f4361a4e21210b1e5b43612f236c2a686c31c468e24aa4aa86c7af4ca1b089b054d82e2c109616cb04158dec2e21b16630bb75443674d617db2e34504361a9a7df8bf06c7d441b455e0d8b24858f46b620d670fb387b6c10760b7b06dd9a8361a620b3106e889542a41b17db3f2c588362c9216db05ed87b6c2fb609270fbd8589c1052440d8fce838345931580d840082924134216f1056c87d24400a0aaabffac23044f0216bab7fac5f6c9feb0bdb070385b9c6a4e3cc1331c87f62b7eb093d06a882e6459222708a9fac2534176a1ef4a1fad25147ae57df5840085ce41b820d38a6fac362c3f160b8b042585b2c10564a94acfac200414920a951ebc82d6c3eb608db05c58212c2c9616cb0fc5828ac4ea166f584e993354139a5cf5045b82c3c155e09df0fbf833fcb1ea08ceae7ada3d4104609b7054782ebc107e17ff0b67963d6138a5c74b47ad58d4c1ea637504379db52c1eb08010f1e87d5411aa1fdf0b1f85bd42dd609eb05c58312c16b6095b0619820cc142628d0b1bac2004fcea17b704c7982843d9e0a5b06ad8d1c41716164b063887ec41b1617cb05e58fb04cf6a0b80bf3ac78f4816a467506119cb54141e0d372e3a519d698ea3d7305ed85f6c132e7c750fdb8363c17fe5c74be3acb0048f695c7584009e1d414914c758400829243eae09770bd79e1d6e54a0c33343ac296c1ab6347105c58592c18e21fb106c585f2c17960b810fa499ed652a23bf8a3dac78f4166616db05ed925143db617db06638249c174e0d670bcb87dec2c4e0997058e9d2d4193a179d04b9837cc18464cb5044a82454a56a0c331ff88296c1ab61f6305c58592ca9320d8b0be582f2c71b64ed8a95ac284c15660b5b05c585bac129a6f98a65ad3b54954974b58b2482ccc187a0b5d06ae8383410520973164c85994472216b4a05ac273c109e0acf1eb99cb542db60bdb0ba787b6c2fb67025049382e9c1ace1f7b0b138265c163a2c01053c954d4f9aa0a4eaa9ac5f142c920b3326ea832743f3a179d0414825cc43de0df3055289e6416b64e3585c58296c954956358b2482ccc16c61f45058a82714129e09cf042787e3c159e1ecf1eb99cb542db609db05ed85d3c3db60ddb0bed9c094124e0ba706b38291c182e0a570fbd8589c132e0b1d16009375415ba1f9d0bce820a412e62a09058482b4c2e8a0d0b0b2c82d641ac54dd58b24830f416ba0e0d041482534732e2c9906ea827d2e3ab094d04da8e65c3de941d5b46c82622fdab4ed5041982534b8314ed584a68f19aedab0819055782ebc18de1f8f29fc90b547ae54ad584a695262e5ab090d06a695264e9f142d5ad3c82f6af9ab094d3f049b7a2d9ab343f0619533562cda0aed1c6385b3c139e08cf0427955a2d1ab0a910b4f5235614b60d5b16fe82e2c2c96176906c582f2c61d54f55854882cbaeeab0a3906dc55d5614920e1304d28228c19e61e9d113752d56184e0a3b068354d5618027595049e50d563c9a0d36beaacf2ac1c2609a506198296c2cb61e5b05c585e2c109617cb1cd55255610021e3d0fff82c4c18660a5b0b2d82e2c2f160b5b070d82b6ce0aa17550faa82b54146e17f704978227c13be0bdf041f878fc19be0c2d0ff48353416f20a710faf8253c90ab0a912aca5c1563ffe0b7922ca8283c1c1e1f2f059b82efc15be0c7f069b836fc133e1fbf0ff49f65416c208910ba7829c468e17d95a6ca95654129a0b3ea6cac37145ab57595858c8b222ab2b1f09070e938528b2b16a505518dbbc156637ab0b1a8ddc2a32b6f152782586563ffe76952c0a9a24412da08cd0b3f5da563ffe46953992859fa8d2b7295214a5ea562e7e4a9505a75aa56928a7e04a54aca54493117295ac0a9a2442d225888a14adb254992a732506875b256e64a1f36a64ad1c5472aa6ea525529a24412da5889065787b7c12fe0a7f05bf82e7c2fd20b79270a5bc562caa2c011f1482124484e1696a38ad6c54e64a1edead8ad2c54e64a0caea58ad1454862a096d0f3c87dba862b4aa5052d8796c1716084b044d82d6c2f3650c4a28ac7fa4822979158b2482ccc3ef6176714e085c743e3a17dca08ad7854e64a0b9eaf0ad1854e64a0b7ea70ac2094d04976158f1e8296ccb321e5aa30ada854942a732504bf5a856a64a0a7ea50acd5042fb61fc73a0a9a244b0297c15a1728edac6d867d251de35d056902a6815160095794e64a09beac0acf19c95496815ae7492f92902b60151600973a4a7c96015abf28238c2e4608a31e35833b4e7ca5888abf2c5e6c9462084b0f2d9ba94e7ca1f4ea5f2d4c943edd73e585e295c12a7cb1f6f25189942287cb0a1305d2896aabbcb0c01049e82834b8920c0caaf2c2434bdca79e4a2f2c2a342c7979e5b67282de42c920b330b9287c943c9e082518709e012bdcb56c52b72925142c4a6e64ab72db3942c4a6ea51caa825bcdc8a1e79067387b6c2d7636c2a172cdb0c799632271a885b39614f20b79059998a942ce60a5f0bff975943e8a60e50bf4827142d9d) (ReplayFast.packedGroup 6 0x93d252e87d14162a1f15256a9e5f4168217410b9885ac43d6209b10f7b87a3c2f1e0b793abe827142d8a1677067b9097414f6167b04bd87b6c1bb6083b06238339c3f0e09072ebe8cc9411f95d7d849e85e6467120838babec2d841122167704a69b972f2fb164905999f2f42c4a17250f92822943fae16f70b178327c3cbe175f04e4969f4138a08910f27569f6180251bd04e287b142d8a1e4f06f782de4a77a094d1ccb97ef41bda0b9f351c9c75419ea0c35391c82284549208c10bed8354479115fbd860088e042fb60abb04dd8db0c1a6208310630969743c8a3489279254ef6127a16db04ed830ec3db60ddb051d8301c2f0e0a470f739c6f411fa0b593d1c87f62e37b769d049e546f61802098b05bc9c0e41a8e17470fa387b6c2fb6083b0b6d822ec19ce0e0706dd8db0c1a62083106308eabaf97b093d0599942f42ce60bb706de821f4917a09d305bc9fcf47e2948bd84e2822442d9d50bdaf9e8363c1abe511cbf9ec5964a2195f3dac1e8255415161e8b359e858dc1bbe09c50b629ed72d67b0c010b2482cccd27a097304cb85f6c17b6553d05c885e449519553dac9e822447ae6793d84e28213ab27b7e9d3ece5a4f610020cb7058785abc2f3e09c50f6285b14119e089111c4837b414fe71d504da825349daa3997067a820d4186a22ef391c8374c18c60aa106e68284c2d5a0ab31ba885c6ab07b1649059998f742e3a1f1d065b85abc1bbe0c3d06b387d9c3db6083b0b6d836ecd7ba09c504675af76d1d20b791b6194f762cc608eeb1eec30042c920b3320ae87c24c1ba0d4105c885e443f2208510fc087b2416f20891049885aec3d7609bb06dd87b6c1bb617db041d82a1c2cce169705638349c3cf61f67326e93c94147a0e09066e94f441c1617b90b3185b5ac9bb0b33040e9b4742f3a097304f28598c78f216d6b06ec274c2d8a7b5d044895d7412ee0a2f3d4e55d76d4920ded040e96d72f6bb23cb0bf756d761122094d05bc97244136a495d04f79d574549217db1d35882c2eabb0c010bc0830241ab27b1d10e4837444051495d951b8e65cd5520835067a50576138a0a770b279ea72dcbb3997364e830d413e9565db8268d49c7982798d1180569761802086115085297695aa6c5d3a2e87bdc98b9425d8412822442f115c5d8b3c92a72d8bb17d7262ec29e4f239745d853c94172a8bb0d8b052582e2c2c960a5b0f4d830cc79b62730a82ed01742f3e791ca02ede4742c4a0af7051787c7c14be0d5f2dce908741122164eadcedce7412aa7d9d16005ce76843a164f230e82094d4917d9d8b2485a5c172e25090f6d828ec2d760cfb35065e6762d2e0b97128487b6c147616bb053d833ec8e717e9d8fd797b12bd3b0b6306c69f8341319769d8bcc8f7f41071669d8448982728d3b5a9d0f1e5ea76129a2a36ad4eca094b0b24058a54ec78f4129a39972c2c87bd481d22196ae4eda3a4765d6c9d8400878f4129a399732c6921648d321ef4ac4ec359c3ece1edb041d836ec9b59609d848899bd2813b791d059f8222ce9d96f1d9e15820e29e3b549906a6834daae3b094d276a8e65cc4b17b1d8ba882cc42d761ebb0f6d8376c144e0ac7069383834ea396d1d849e9b2341b19751d849e87e742ea26c8d164c5e47611164cb4ac8ec30cc106656890509947c2a23b094d1fbb584761b160a4b05c58592c14b61e9b0419830cc4a9632d0a30ec593cd8f20ded05c58222c1b3e089b1f1595a22843b088b0f1e82534f7da5fed05c58362c1136501d0f5e93e644f6209eb2aa68b9c2a03b1e3d069e836d4eef21ef4aff6c20042dd609f529fa89ec4186a445905c05efb63c7a365106c582e2c1b360a5b0471830cc3dfa4458aef6c222ca7f16ded8400937d493da0b8106f887ed42d5a0b1b28c685c6a93db0c71061a830b4e4d23fb1050d5fbb610020a490445982844c626874ab76c274c8a9a1f5f040785a7c3e7e0abf0f5f82cbc181e08df044582de4c9da4ced859f9d3b63c9a2bdb2552593b6139a64ad05b098eb4163a0c010b2482ccc8b5a0add0bce87e74a2da178106a889424166209730b5d87aec13761edb06ed85f6c16f609fb05138339c1a4e0e070414838342fca696d0bb785f449e99696dbeaa87fbc2f8a5bf4a8b6c30042c920b3337d687b6c2d760c07069882cc4151a5fad0414988342ef61f7b067d823046d860ddb0bed828ec10c20c61053085dbc1b4e0ca705cb85b3412e67d55053687fbc19a60dc5118082762bf5b17d138865beb618021649059985b6c16f609fb0b4b9e6b41182082904b983424724163ad85d385e9c3db617db04dd936b61a620b312ad6c35442ea279aca2d6da6b4e21979ad86008b71c2c9169ad86008592416662007157a8e9ac187a17db05ae8357417b616c704b98db0c2d761ebb0f6d8376c16f60a270b7d8349c3f2e082907069d2d42ea2792d164c592b61802164905999c434b85a782d10038abd474d617db05ed85b1c2dce36c30b5d87aec3db60ddb05bd827ec144e16fb069387e5c1c1a692d3a5a830f41aa20b5d06ae83634105209733c96c2c842cca1ea8b496c59243c7a093d059982b742f3a1f9d04b9820a417ca09a90be8835a415e20d0904d68d0c463ae32510f3182e2c11fa089b3266570b62e7e25bd14a89ea546b0a0bcb1be295a22f05b62cd33e68f5cc2db60bdb0f6d85f6c198e092706b385e5c3ef6162704cb9d2d2cf9b0c010b248354414420c213d6697734187a0b5d06ae9373410515dcd86b38f2c416cd4dcd8599907343db60a270b4b8383412e60d8d0b3285c9c3d52083b0f7d5073616660afb0493910343d521e270b32820ec1b2e0972bd66c2dec11f61edb041d8249c3c4e3710b166c592415ba179d0fce913342fa20829290687deac99b0cfd0f5e51336d19a3d732ce099d32d19b164906a8824c42d761edb05bd827ec10520de527a6c35a4135a0ba314a559d367ae616db05ed87b6c2fb616bb057d8331c124e1f7b0b838589cce320a3905d19d1a2aa9b0c4b0f7e88a928a9b5e4d0fb082b84c29a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c505bc92764169d583385999174c153e0cbf2f469674c3e9a0b7929b18204c167e0b4f3e4682b141b360b9b0ff782e2c2f167193064982d6c15b63d73337e85f6c132e097306f98d6ac156545d3846682de4c5d159d3854f832fcbd1a1f4d05bc94d8c167e0b4f3e4682b141b361fef05c59c64c16b63d73337e85f6c132e7cd30f198325c661e2ea0be69c2ccc2ea6097306319f7f2e9a71e3d057185b8c1166093f0b5f82334d6a61f45062a829e4aea60b613452821fc3c9a0aa3158355d4e11160dd32c09923542f8a0d1eb5a9c2de415225104b9a9c78f43ffe1f7533b18338c15c616e30f71822cc2f6e087704c782e3c14de0b5f049f833fc2ffe09ff0ff482de4bca758930fa287c5497260b6132299a94c138a7a930f675a94ee4a609c50f675c94e1bda0d7f06e98296c12b60b8b06258362c163609eb2ff15914e1802085516009aa4c17ba169704cb82e5c3db617db051d827142d8a16bb053d82f6c19f61ecf068f91ce4ce7208c0a5c9da64c138a1ecf048e8374c2d8a095b068f82244189609eb3ff1821fc3e9a7d231de85a64ed52609c533495c64e2db60bdb061d87b6c2fb60a3b0f8b8265c3dce3cc1240159a4e3d9e08913d49df744a6c64f08b549cb0042d2e099705cb87b6c2fb60a3b04e285b1414f60bdb067d87b3c1a3e08912f225624e10020a793b0982c2c2caa2c010b4b8265c3db617db0619829ec17b60a5b04ad82e2c18960d8b058d827acc2267913268987b3c68e2094d21715344ed1d26f1524708593445220d7ebc89c2f74fdda1ecf34749e674ffc6087eb089c2d844c621ecf2ff1835fc1bda48e0bb09d178c11160c33052d8256c17160c4b06c582c6c13d6681333f19b04c4c625812b609c2004129a53f504fa82e043f8234712c09c20943d9d6813bf7687b3c1bda0d7f2ff18253445217fe386a69b962bfc7080104a6826d419ea39d70b5659f8ed7c60b61131897ea43d9d6be38400825342cc653f504fa85bbc17021fd5043f87d3487ea55e38fa692514f82945e3861298d8c3d9e76e305b08ef449fea17db0f1c85c1c3d0e0a3905d199d92edc778e31de893fd42fb672e3043f83534154652e2b971c7d3474d552e3ae7182a54987142e384fa94fd472a15ce384008238c5ce23b0906cd87f54176a2e90bc71cf5cc2db60bdb061d87b6c2fb60a3b36f687c5c132e1ee706bf8f30413da4b68b3b1db58c19661eb70647829e4f5394b63869c9f7d42d31536385bc98d8e3e12091d044897a0cda716d638fff977f43dfe0dff055b85adc3e1e088f04d787e7c10be17df0bbf829e416f21fff22019ff0c111640233d3182fa4fc457a638fff9c98c3d2a42633f115c98ebc460b9520919098e3e1208d9323195c72d8c70c01049e85e64173253c4b231c20043ffe094d1ccb9e4741c2a16c50b0f98e8c177e7c8d06cd82e6c1716178b0bd5968e419de5cb9067a87a84b9f272390b918bb9ac747093d0fff8598c19de1659335187f6413b20e030f4c8f0ac3f0617833f518a9242fb617070f438f242fd470c0905e885d143f7216470bed87a1acd470c0106038281c120e1edb06ed820ec2db61e3b05bd82a1c188e1ec70b1d825ecbc8a4b2320518230418120bd1339185d141ac21ead06ba5028e19820d510bb89c8e43e420bb506ea833d2ce47093d060482f442e8a0a430fdc52c8e18020b990f4c8230417a2758cbe91ce9ac5342093d1d35859642fb61fd904ec824ec2dce2a4907018302417a259d9047e5048e3ffe7e23b7118333abc474e233711c2714f2394e238fff8333c3ffe791d0b628587cc046093d05b182d541a8e17470fa387b6c2fb6083b0b6d8311c19ce0de716408a924fe1217992444830245a221fc2b011c5b94a78540238fa29e472ff8743c3061295f0c97fa63c30fbd55f0e3ffe1663067793fd42fb6174704cb915146be953c38b31833bac78717db337e50f0e2c921fff0bca87e5410aa1e953b6182efc821a0d4d29cc8d944199e0bd51ccb833d4136a167f0bf697aa4df024c98bb61d8d0c2c921fff046c82534732e166306779730c3ea20c653d4c8ae34ef515cc3859987ffc9fea17db0b8387a1c12ce09970b2b828e4138a0ccf2f4185fb42cfe71d504da833d41baa0c35391c8228490860ba30bdc9d1a42fa216650fae8eaf2c6871fff288187c24a506164d1ccb967f4bd0617ed0b3f9c754136a0cf506ea830d4e47208a10f1c8598c19de6ff506008592416c61f7b0b8387a1c2c4e0b270ff3828e41c1a78430ba885aa42cca63830fc6823041b4616db14bc9d742f0871649041485f44b5f948438519878e43ffe166306779ee0c2db60c3b0f6d828ec180e1ee70b2c93632f7070c01046083544c90617db0fbd98e0e2c920b6304dd8589c164e1fe70518838342fa208290b54859943e521f8d06d19d7443f320a071a7887c82bd070c010b249a704bd526f813ee882124105217f10634823041aa245d8a941de20c3ffe688305198598c19de3a6b3a41c5f6ca9070bdb3241c381c2dce63fcbc41d3864be066883b4e099b04df020c49042485f6c13763474af81c30042c925e03060e82cc41a620d510ba89e6b43db60bbb053d85fec180e1f1738268318411820bdb061d85f6c14761f7b0f73820a4acba0c69067885e22a2071fff3f018333a820778030b245f80ecf1a7bfcaf01c24f4166616bb0f5d826ec3db60ddb0bed8339c128e0d270bf38245c1c0e08971e608d49c2c660a050f8185bcc71d65002a201c2d849ff978038f328e3ac2d52084ca401c24ccc5120d32a801c2d8c17260da30f16858b410996ffda2a282d529ffb1fff044891ff4199d67fd98a496bf28ffb09c53dfec2534732e485934fe52ff62c9209e90574820a2c7fb1fd9331c820e2fbfb0d730559577f63fd25efd0b2687d34a93274f9050787a7cf0b159fda34e97172d3fb08010f1e87bd413ea6c9d06da87f04aa195efdb97e93c74909a0a0f0f4f92bf2cdfb0bdb070385b9cacd15afd8b728f1e2d5fb0b61334e52bf614f2511cb97ec30042c92) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64ab058582e5410aa165504e295eacc4d6656b046091aacaed67cab0600859241a620b313cd68374414c20bd10f6d820a43dde0d3b0bc385dec18f20ad106ed899bc1b4e0b1f04369f5542eda0b7eabb5c3004f9560d3117679e6b414c20c610f6d85fd4177617fb060385e1c126a08f104ec955ae160a0858b2b5c30042c9217812335999ac166a0d510bfa82cc42d761edb05bd87b1c134e082917b785dd2ccd7726b063f519ae18020b430506824842e4234c6b935c29e4a4d70ced3a76589ae1802164905e385f1c3f8e1edb06ed85f6c16f616a70433826ec2ece0829069882cc4f35a1e690490835442c421fdd0f9685972af570c010b2482324d3560bc70fe387b6c2fb608bb05bd8269c2cce09bb0bb38e9d41a620b310418829841552086d36255a6ae180262ab046091aacf9560d31059882f442ea21eef063f8793418f27ea4a355c300416860c0d0530825841a623f310fec58aae3ca20b313e55d9e2c2d755cab850685c8410714cab8fce82cd41c1a3158b255c20041492164911208a2642fb60e0704238591c2d8e0dc70fe387a9c1b8a088b04e290d2c19da482b0464830a4644e594b3d15833043ca20b3106dd820ec3ece0a3d0b1e879742d520b55058282594163e7d33058982e0418660a5b246a82e2c15420ca10be5824ac52a22e66bd15c30041182422b069882cc414c2175116f7508ae2d760dbb0f6d820ec2cce1f67051e858f43f3a1eb50bfa9a0ae2cea0cdca415c30042c9272cb26e582304d79616bb06dd87b6c10760b7b0fb3820a4147a096906a25af2e18020d3105989e6b414c21edb0bfa8359c8bca1eb4a6e5dbb2ceb9716490b5d87aec1b761edb06ed820ec16f608670fb3820a4147a163d05ae9852add970c010598835442c421e21063f85c1414f2727324aa82c7ae5970c012aa2831fc89960d3105989d32c3e6a794aba65c300411820c6105a25132e1802164905b185aec3d760dbb0f6d8376c10760b7b05438205c10ce1f6704148258c147a163d05ae879a412d20b7f30a59152cb919434b860082d0cba970a0d060687f64107209610b90823028a97494b04605e52e2c421f2caca5c2e74534d694b8bb69723292970c790f77879643f71614b860085e042eea5e4b9e8485fd4166a165cbb25c2094e7160b9504aa8b9bce0960c4926259c92e68ea16bb04dd87b6c2fb60b7b12b75b12e19ba1fdca625c59242db60bdb0f6d85f6c2d761f7b0698937cc1661704b8b24829ec3cf61edb0bed826ec1a620b312d2e831a44c51678b8f6d8311c1a897b8b860082834181a09212f525ce2ec7160b79137358e2edd16498b06249862c18920b790b248d1d4644e0dbb0414820ec2cd222caa4c5c79ece31717db05bc88902c3170b7b0f6d85aec16f23474b745c5b6c56425d24bb45c5aec13761edb0bed85b6c16f61e7b1d9798652e5171fff04128333ac5171e79047750a2e1146440abe45c2264b1155c8b8b2482ccc3ffe171d0f8e85dfc3e7e08cd0fee5622e75226f1cb445d5be4f2d1488b849e82d8cb1e5508b8b269bc2c12aa2c0104a6917cade17094d05bc87934167e5b0b344851c2e5f6a0ab2bd85da02cd1215b0b85998c0ecb13a5e0d2985c28f42f3a3c18a185c2bb42eda173eae85c5954580235f92e985d42e1be60d5d0559820f411460e1319da5a42e119a510b04129ad4aa2171649330585f6c3ef6176704cb8b004147a53452c445982e17b61fc70b739ccccbbca5888a505c29243fca1f65047287d24b00a0ab2ae05d19a410716c0b870385b9c65fa733323345902ed9520ab2a205c2a744d21780b84aa977cc5801680b8b2a9a1a290170bdb2d3c975caa0174db305858595412aa2c01054587a2c2d2e099705cb87b6c2fb60a3b053d82f6c19f659f30b269f7ca87e716913c9e5f7ce9de66df2aef9df6746e956df3a9799d7ca9be7172915135d7ce7ae6574532f9dcd4c8be77d9d3cf9c7934167d59f3b0f9829bc127e73532a1985afac3e76ef30bd7830fce6a65132b779c29e4ade54ef3860096bcc127956f38600824f491e672f32d79c5b543daa735323595cbce85e652f3b9a998bce9eaa5ec4a179cf5cca9e61f0939a9983cc119a5194aa79de3cce6a668f305a75e3ce138a5814ac79c5e0c12c568f3846695d1291e70a2f0f8f9cd4cb26560f38597895bc169d7f739c1d979cabee70b4d22e25bdce2f960a2b2bd482e2c2c960d9b046d8b49ab6e77ed92fd45adce15460b38a5b9c5dac19d60b8b06258226c3f3650e8aeb9c59242db62ca5127887b6c2cd240e0a2b9c993c92e57973851782a7cdc8a1e9ea4b9c254c15657173b0f882002a2e709c5223985a2282e717db05ed9a9cabce717470bb38e184147a164905999dfe45dc2090b15ee5a9cec48a4104a539dccccbbc9727384459d85495496273860082f6c1c0e1fc70b739d06411827333314685f6288e716cb05e58db2c1716164b06ad830cc61a2274aa039c29243c7a0d8904c487ec42de21f490be582e2c14b63a7117d55aece193217f8a5d9c328c4ddd73b38600824f42daa1ed50bfa8237abb671e7905b75b6ce5d8a0dd8a6d9dcd4ce3660b2f27aa82de47d9e17db070383714640971b3af5982fdc101e41b3846683714d6a55eb38600824f4e9a64ab30b6a87b548d674e69046f82de415223498a559c3714c66572b385388cc7aa56708a304d28dbba85670c01049e8fb3c2fb60bdb070387f1c2dce73333c59c2834181a50b30b908220ce48950b3860095ccc17b20961046057cce62aa1e533c4453cce10021ec11f2255cce127a733305068303417b208b52599c350c11f973339f0f824f2a6670c793eaa58ccef8660a793f195f4ce3f163b212a2e5b4ce11360a9b05c58212c2d960aab041590a32b2675433054f5a4ce2ede0b3f04bc9578aa2675433065f584ce15460da51c0b5f8cea8660a9f065f8222c16f26a333d198d7ece2197a339eb9928cce2196a338fa6933b294670bdb0bed9dfe45dc20be5141e5f0ce162a1f15070a960ccc866543384669ad4ac867) (ReplayFast.packedGroup 6 0x6fc78b2a93f1e580209970bed9a1eacf8f0e1d059751f1ed78e0e1d06f685cfad78f0b4f0f7687d3ae78f164d2c0a54f1e17b66245360550f1e119a48550fc7827147f162c012e748b4c2cb8f1f75063197b1af38f0825115e5671e166616db05ed87b6c2fb60d4704cb8b00452195ec78fff99b1c175e083f2efe87bfacd8f5ac704a69ed1cce8d5ac78fff9831c15660b5b05c58366ce6a608190f1782abc3d5e64c7140c85cbac98f1f4d357e9f674580250c70fc782714a7f150c785e2894aac18f0ca305d2820043c7a7353060c83864129a2008b3a3c2004470e1e3cbda3c5bac42d21eeab5a3c5a441c3a5fa8b9a3c78dc3ebe1663332350d1e127a0bdb0f3d8381c2c8e16e715249451cb8160c0906ac87e0c752238b10bc45451e127a0bdb070385b9c54925c0b047e83564770156478f6085a62cc8f176f2dc382244bf52166d06f697244a64a0e150b628318cef0e08e306cd82e6c1716178b0f5582d6c199608ab0bd582b6c18720ab30b9c92d8cfbea42f905098a66aef0f1e3d065187c8c15665e190fad56e1e2c9a1e3d044897ea42cda0ded0b9f99a1cb23a409d052d8596ce5c60b8b0bc585f6c3d56089b05ad85eac3f460c630703830e43d7a0ab3067e82e94f91621c4b343c5b143fde7d233cf956a1e127a0e072a418ee04b8d1528785a18230c3e866707070e93d142d7e0cbf054f8db6c11360a9b05c58212c19b61f5b04488598c2ede54830bed9cb8c167e7707855190f944de9670784489441c2c9a73070b8f8257cdc0d7307b183961ec2d7d63078400878f4dc0e1f55046a8335415aa083706fb87f7c1a0208810faf90d1414f242faa883d79cc901617db3f03c381c2dce5c0ab703dd81cb0f6710cbb03c7ae4a90617db0b8387a1c2ece0997051c961ec101e1e37065f82a7c14f260bb1b6d8226c19360a9b0f4d82e2c2f16084b0b258352c3e560bab0bb58336c129609ab0fad8292c18720801052482cccd2660aa305d18318ce8d20ab30614835cc174a1f4904b99f7d496c60be505c0837842d8a750b05dc87b447d96173f062c831d417415efb84619c4eaddf752b3137a53bee11861f6d280555bee11464b62b37dc7f6410720b59363156bee11da5dfcb57dcf5ccb8154afb8600859242d620c490b3b50beea48a0cdf068a93112d9f754fb05ab859dcb0f554fb8bf485a441802164921bd82e442f226f7b04eb543ee3db60ddb060382b9ce6661fd8b7bdc24f416f216310b5d826ec3db617db06738381c65fa73330bcc8c29c3fb1437b860085924d6a616b104d88210419920cf706248ec9414f6167b04bd87b6c1bb6083b067382cec3f0e082739998d6bc141a65eb1f44519eed216500abd3dc339c2dce1ee70f6d85f6c147616bb0fbd830ec74e95c7b8ff48f92cfc094c7ba23d83124dbb272bb3b6c511ee14f655bb04bd561ee3fd25432b43dc2f6cd815487b86c58292c1716164b052d87a6cad115fbb84619b8eadf7709f1043453eeec2764e3b0466831fc2c9a1ebf046187db4e9f14bbb850985de4c81553bb8600824f42daa1ed506ef828fc15be5f73046f556ee3db6083b06738241ce97559bb8b6d830ec3db60a3b060387b9ce97541bb85d188b52fd771649067487ba410514ebb8b5285a5411ca0d6505598af2c19460e131c98837e2e5777bc13a5d8301c120e1edb041d85b6c12f62b2eba5dc24f4a14222ab041c512ee2ed60ceb05c58312c11360b5b0fcd94312c17717cb0415828ac1716084b0b258366c153608db1b6d94312f6771e3d0b7e82bf42ff14b3b8f389aecae6770c0106139409414760d210683820e2da774b730b4a534ee104a0b792fd4554ee3c720ad0b29dc24f416660a230f1182afc169a748cb89dc7adc2f6e5498b09dc7d349c75413b850a85d94aeaa0ab2b71dc2bb4cec54e3b849e82ccc19c60de305f185f8c3fc60c730fdb8363c18de0d5f0f1f82ffc177a0c7d0f5985eccb0761ebf04619e0ee3eda7352ac1dc5924ec9609cf2af597c6cf3b60bc70fe387b6c2fb608bb05bd826ec2ece4bdb3135820a412aa26a4a5edc30042c9208c93aed82184b4ba163104aa82aa42c7975db9314858c41662097904185e76e2c92625b3dad82324c1b60b79060085924448232270bed82f6c18f60847046085c243ca20b310b5d836ec3db6083b051387d9c147a163d2655836b42d520c7f0bfa879342e421f05058f829e4158a50db86769c9cac1b70c010bc082de4448232270bed82f6c2d8e1ea72ca59e8aaf6b716492ead831a42cd20a3d0fb3820ec1b760b7906985756e18021649041482dec2ef61f7b0f6d8376c2fb60d3b0b5d87e9c1ace087b05ed828f42c7a6a5b0bc08798410c25a5d0bfa858c41af265eab52dc30042e1208c106d69792ac4b71649058582e5410aa165504aa82714ab361edb0b5d8331c154e0d67069882cc4b4ba0c6933cd820a42ef60ddb065d8291cfb1a0830b3cdc30042c920aa90f2885d442e521fdd04609652c13b61eb506ed85fd410f60dad0b845566e180216490b6d82dec188e0a272d4d820a48d3608c11314932ac18fe0ced0f269c9cc18f27d8d0f7751a6e1802166104a256a6e2c920c69069887aec13760ddb0bed87e1c1c0e0909060082304fe360b0905bf85db4fb1a09450f7787b6418f27d55068282c7afe375cab060057c6e1802164905a19586c10aa165504aa90c6c11920c693135834c48d56466b3ffa50c6eb2360bc70fe387b6c2fb616db045d82dec13763a75103a5646e180246ab2335823042db64c4b1a9287b6c2ff60c070bc3955ac1071561b860085924e03608c9240d830343cc26c1b0f6d85aec1ace163d05549a06ad8371fbb131485c241b5a0a3d0fb3820ec1b76681b85bc82cc29037718b0fe35c06ec0360b7931355806e180216490506830343cc273eb0f6d8359c147a166906d6820a42e1222b10bbd5cfae180216490b6d82dec3d8e08c104149d72c12423610aaf5c2de48bd565eb854682b428bd77eeb04ed82f6c1bb617db052388904172a165506a25fbae1802))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8910b369f062961f08010f1e9a43c183209190437834bc1186650f04e282bb4bbd9650f8fc782244f832166d20fc5a43e3c7a4a0f04619d83c197a0ae30b7187b8c131e43212f295d83ec41e6a0f04a782244bf52166d32e35a83e15da7d04a507c5afc3ebe620ea907d7bec3c6d620fb0fb9803c7ae616db04ed82f6c3db60ddb0bed8351c2d0e1f7b0b83878e4147267fd38865803e127a1e390b3185dbc2cb216e52efb85f6c17b60e070b239520cb50e09d90fc192c8cfb1a1edb0ffc8a5cabbef1f7b0b8387a1c2e8e31493baa597dee68e0b4ea2fbc2714b3ed79f785d28859ab3ef6d3b05319c7da93ef09c537525c7de9416086313a5587de11865dfd0b3693beabdef0d470ba387b6c2fb616db06738381cd5f57af7a9e385f6c13761f7b0ba38319c12ce176704cb8a704d9ef164905999d5dc3f4a08650414825cc2eba68f78466961ec15220d3106e882cc4187a1fed0f7698f44956e5cb705468276c18761edb06ed828ec180e0bc704e387b9ce6661ff50fec82d642ee975778b2482d54ff8e1ee5041482174119a587b061e87bb4a7a16177a9439ad1a82ef60370fdf5f9de804e1f7aaf3bc9224180d6e778ba68e9aa9cef1f7b0ba38265cfd766ffca33bcf5cccdf97a778fff9fedc177d6a778fff949ac199e0b793c3b9ca2cf7824a7305e38209c3db6083b05bd825ecb93978778b6d87b6c14f6728b04249312c18916077852a879549f6d7fb786e282de4cf6e4fb7a08285f6c3ef64bfcb3dbd04142fb609bb255b972dc18761edb051d8301c178e1ee72edbc24f4e6660a0d060687f641a6a4b32a2dbca5442eda17cb05c58296c1866083304298294c6c957eb78fff82c4c12da17d30b528794c57960df906d8829c418920ccea55bc26ec3ef652b78600859241a6247a536a8572de1a6255ad36a8532dec96e5837044f912dac96f0c2f2c1b512deaa6e58370b2487f2415921e4f0bf48274c1116451705a182094ae4a0c49042482de41802093d399d9c99c141a0c0d0f6d824d43cc20c07155387f6410720d433631554de2c920b330f84960dc3f921725045282b241766443705858595412aa0d5504c59145c16865da50bed826ec5d9e0d3136a883544a2ce1edb0bfd8301c178e08390506824d41a6a4667042c510de3fd20b793133560de906e1e553152520dea06e56c52852540de12aa62a4b01bc24f416661fff04118288c2c461e230491859cc3ce609b7054782ebc14be083f0bff836f410fa09b30fd987bfc14f21fe92d8b85b3cf72e4c573a6b9ec5ca3ae17c323cb5475e1802164904458271416f258d72c4e889042c7a0a3d0bed87e7412d20bdb0b638371c3f8e0829338b82dec11821edb0b5d9af2ae9af0b0b05ca82554131609c52c6bc3004b13a09cd2e73833b488e66127308e8a544b24e71570bed82f6c127616470b8b90d5c11820b3506a882e3456626d50a1abc200411420b810b6085a2415e279570f69835642e8979578b3a835641ac20bd11f8a5c55e2c9209bb0fbd9cb8c5d9e6d51069882bbc18a2175106a8820a413521e691ee09545c3f620da5064e8f964165208e52b22878aa98af0b4323cb825546db6089b054d976941716084b0bed82eac3eb609bb39719b5441a620aef0ba88354462f279aca3cbc2de4fb497b978fa2831542caa09950bca9ec5cb52e0b43060088904b13a17db0b1e82f6c100e0e070b638371c3f8e1f9d338b82834181a08c135e582a3412c21ebb06ed8321c157217c5042c82f62b52f0c010b2488904b13a17db0b1e828f417b616c706e387f1c3f3a671704609af2c2d761edb05bd82a1cf35a08290bdc82d7415de097f06b68222ca66617c5048f59c5eeb960d5136a85ec5e1b3a653aad8bc2094862e0b79283282124e4960c48a18bc5b6c5e1e084906249ba2c12aa4c4aaa8bc7f741aaa17dca28bd585c2c4a0dd70f7b828bc3e3e442734a283554f22a17db05ed87f1c2dce7972ab0bd485c3fee0c9f054894eece7660d551c4c9e452a42f79e70fa2827142d8a4417240b9905c87e66cfaaa0bc5a4414ed64178b488793a882f0c010b2482d041b926cfaa40bd805cf27a17e929aa5805ed9f60c010b2482ccc2e4a1f2504528272410e61e4f06f795c942fd24f25062488e0418120e090bb885f6c118209670bb394ef412aa0cdd051e5e79ec3ce17b705c7829bc16be622722135879e2c920b33383385c943e4a08a5065282f5c2dee09f70b178597c159209c905d9821cc3fd268d505bc9d39ab9cf0ced223998474f44d74e7ab929899c2caa41050bed82aec137609670bb39b5441a620d5128b387b6c17760c070bc382f1ca6ce0d9d049a87f742fea548d3415820c2a6cf4d670f278312410920cf129de8d1d29acf1f090676911ccc23a612714a89649cb8ce0def38de9199aa2cf0c010b6d8339ce4ce08c139998309c18c20a3b068387f628ccf0bbb0bc38385c11e20d9305825c99e2db60ce737225899e1b8a7039163090412b8cf08010589829c4186616890b528596c1542178b05c0829ac96757067a7d387d5c16ee1fe92805833b4a6aa084ea7d3c30042c920a912913829042d921fe905bc94e9c580275a6a9d3c5a5c132e1edb0bed82f1c2dce733339935d69ef54e0ce7057385b9c3db60ddb0bed85aec180e0bc7065d8271c70c25827069882cc410620a8d06e294284a9897aa7849e9cccce64e0bc70be387f1c184e1edb06ed85f6c147608bb0b338251c1a4e09bb0ba385d9c70c258270683834c416622ecf051e85e743d1a0831054694f441b8a50a105aa820e411fa179920815cc9e127a0a0d0606834d411fa0d4306e287f641c0e17db04dd8e184151a0b30ac93c200414924d0d06c48cf44131161278be5820ac1716084b052d82a6c10660c3304898952c78d57a27840096a24da664d0d211382e02a44f1fe928525889e3fd26a94a113d01cc3ed2176914a8960342f96343105c58c942884f467b0f2a9a292b04f0b330bb38265ca6163860a813c2a2c3d165ec4a013c5f6ca78d7fc785998aebca78d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17db04dd87a1c142e0bb904b19222ca142561f13c08301ad17f413b391f522fe2c920b330b8e87c741bbe08ff057f87cfc198636db044d8326c1536169b0f4d82e2c2f16084b06258592c2d960a5b04b5820ac3eb6086b05258a544927e793f85488233416f24e3ea49fc59b43dda0a7f05f88794cbede5ddf25dd85f4a9c7f551706b385d9c3db617db0b6d91d7ab47f08cd05489d33cd1bd723f85248db6c11360c9b054d82e2c2f16084b0b6585dac14b6096b041587d6c2d2a2b810f5282acc4db61f48a01fc59241b8a53c70bed826ec3ef6174733efc319c12ce176704cb834c416622c01306f82324195236273fe35777e14920a71266f85a242d961ecb04e582e2c2f16084b0be5832ac3cd60a6b05758386c15b608eb22b998b7c3fca176505b29ecec15661f49295987c4c2d3a22eab16fdc5cc498a31dabe6fc7f64173217991e635337e14e216890b658272c1716084b04759c37ad1bf200717fd93d7ae1bf0d6515c08dbd2c1bf1649041487b943cd268f705aa53d7ea90617db04dd87decf99d475f860090d7c12795b5f8600824f4152235410bed82f6c86bf0e070fe385b9cf1656d5f8600824f43ffe1f41068c82c6419ae0b770b1785abc135e1faf0b37831042c821fbd0b3e95a7c1686719f0b2492b3c6db60b2f044d82a6c1716084b0b65820acab3e166d070e87fb43dda084f065792a5416c208cd0ff482de417b20c0705038381c1a0e1edb06ed85f6c14760b7b0f6385a5c158e09bb0bb38309c58020d31059885dd43fea1eb5054685d447f420c3caacfc2334ca3e0c55052a93d547d9e29a105ec5c67e3e8a793d2567827142d8a17e9059787f3c1c3a611eab4fdaa7c959e0b2f046683714ca3d6a9f8b369d47c11164acf308e911cc165e0e1d0f768213c195e45b712de87fa4e78e43af05b082de41b8a5027338f5827e10020bf128b9831c414e20b810bbc85a84be65671f86e28c814180e0e070f6d85f6c16f609bb0ba3834c49a3e31490b3182f3a9a3f2d5b0fe75d47ef27a4acf33e35947e923e09550f4582a2c959e62f2a48fdf87c3fd20b7937b75847e2d22386f0bec5f87e3fd20b7924775b87e181e0b793c775d87e2d220cceab0fc2cc41a623a2b25aa9ee2ab43f1f0935f78593419220be9280f8289416f248cf37f785f6c1892084904dd87dec132e232f0ff891514535e6dc0a80fdca2c16f26fef042483824c3296fef853d825ec3db6083b0b6d8339c120e73332e055afbecdde5eef31f785a44f4ed63ef841285a443c9a768b05bc937be16620d312cf78312410924c4b1a3a567be14f6097b0f6d820ec2db60ce704139ccccf7155eefbf5d87dec2fb60bdb2c24981dacddf0a252177835541b2a1f950f2a939dc2fb60bdb37a250bbe2d220b7920829a20c2fb6099722a2553be52a243aeb277c7ffc959e08bebc77c274cdedd58ef8427822448c5d48ef97d09fdbc165e6db305a1964bafedf17c336d957dbe83aa650cb7b7d96bc16c275af35b785c7c3e3e4acf2ed782a7ad6df08010445975bc1b021e2f2567976bc1a5d5d6f8f1e915bc197a093f2567976bc2d7d456f8f1e945bc3e7a0c3f2567976bc197d516f8548924bcacde6e6f3b378337adcdf4acf059f9d9be3e9a43f4ab37c2434e4dd666f840085a04959e1e36ad37c200413024acf04075c9be98de08370faf822441186094f05769043298df4acf0f1b8203c11223d7305a78276c17b609c506ed85f6c2d0e17072f39830c4ef5e0ced28055debe6db60a9b0425820ac52a20a793886878e41472632f04b2889f2875f176d20ea83622bb5f08cd3f028ccc4bce575af849792b3c9ea965afa4d7824bc959e0b2f04669fdca935f08012f57836043c5e4acf2c3d834babd5f512f249798abc2e3e1fdf0b1f87d7c111608c3295782bb414f265c6a957d34ec129d62af844592b3c197e1e37040785afc153e0a79388687ae4d266652f04e2879343c7260bb14a89ecbc12ca50db05a19520c2fb617070f43828e483757b2fb1978db6c897616950b529823c3fdd632f844d82a6c1716084b0bb587d6c2d2a552f85d289bd2ca5f602f05a7514be2fb60bdb3f03564be11da500ab497d422ca015492f8baa92b3c11bd512f8fba9f8bac25f0c012717824f2fc5f0c01049e961ec9c5f16d50f6a939a46931662f8486932da8c5f1e3d301787cf4117a17af061f82ffc13a65fa9044592b3c16860cc3065f985dc868a54830bed87dec2e8e0c670bb3966ec98f5602f840099f3c1b0208190f17831bc9e0a4acf069759f3ecd9e43cf0baa824bcabc64f05066f87d7c1a9a5c84a1e7c3004127a65cf058c92b3c165e08cd17d05973e939e69cf278292b3cd26569cfa56794eea939f090d2f6782364b6e6088b3f67c78e4a50d5ecf8600824f42daa1ed5256791acacd9f093d05be85df43f6e1e3f27dd52b3e3eea70ceb967c28acdee6164b046d8f5e2f99f164905988de341952598eba67c2e5458020a8b2ce38265c7ae67482b467c2b14fbb148cf85ed919dae19f08010f1e87ffc13a6088b04619e0ec10320c19048c85d5c11ae0d770417830bc3c5e0aaf0f57836bc175e086f063787fa4f29e1f8f0576829e416f265c6bca7d8c84f38d594fb8a79453ad29f16c537478293ae29f1f6d2efe5453e3c6e0b4f055f8303c165e08df0f5f85a7c126e0a9f0bf4829e416f2164921c795e3c2caa2c010b4b87a5c132e0b970f6d8376c2fb60a3b0b5d829ec19760bdb067d9a3a4c1e6166d05ee834c455ea47390418823246569578f841294e3cd71e166d044895c12d71f500b23e38f19cb239538f8b629ba3c3fdd438f8b269463c2cda658f041297ea4e5d25e72b2c7cb004f61672e904cb5663e2c923c2715de8d89c1051518f846c82094112265f31600997dadd1f164905999a23c2e3a1f1d05578277c3efe0cff2a4787cfc11865afb046785fa4bbfa08910b368d43c868d548fa9e385f6c2ece08cd0ff4830f2d11f7af704459483c3fd2608f8f1e92c3c2e7a1f3d045e8323c197e5fbb046182b3cf53a) (ReplayFast.packedGroup 6 0x5dfce190c24dc3dda0e1d0f9b82d5c111609c52c8e896f490f60d5b0b2582f2ca9de0b610ff4858c416f216bb0f6d82a1c14f20dc537bd96bf413ae7d550b6b6c4862c9ae1210466824dbc2431f750fa69d3e4166d8121a567a9f04126dbe21eb10858dc3fee0a3f069f8237cccfe0e1d6ce08353bac43e2210b988255c2dee0b0f05478363c101eaa21070eb670414edaa21fb609505c119a1fe92e3d9402c2eda090ef110c592411167615461082f243d1e0c0f6ce0859dd58430e1d0648bdb03184309d35a107d086143ad800da10f90843e7ed9c12ca779087b382cfc14c10823fc15feb821846783875b0019821f010859b41c3af9c10f2792a943e8a0a9105bcb3703c043d1c14fe085b3c2fd20c9104668371583819fc1bfffbdb04192209cee7e0c59242f920bb7063b82d5c1c3a0c915d6069f0618ee0a915d6061f06143a9bc0fde0c7ffc135e17df75e066f061522f6c0f5e0c222cc9de761524fb87ffc199ee3c10648a6703c783166d25528385507837c8d7e008318c17360ab30bc582b6c8515cdc1ece0a9704b29e0e1d25528273c9f8e694ed2e0c2874e9f23ef8c2e0c5f6cbbedf9c1870e85b3db38309c5286d66706c9de1f7554e0c7ffc3dfe0dff0bbfaeb04117dd1c18fff8217c3cbe175f40c0707062d9e431705bc8598c15deaec10beda3b035d8309bb0fbd8e9d31d8316591ca07db0616661fff5d60829cc18ee178f06ff823343fd24e3add60c7ffd4d02b2c10b1285f5c3dee1f9f243f906cb65831fff6160821dc171e607f04ff70b063ffe9cc106db85a3c84fe16fece60c222c16f20a79060085925e1820b910bc887e041b8ab8c15a2085f6c13761e30dc60c78c42d7609bb0f6d85f6c19cedd816bc07c3063ffede8154a087c3c111e1eaf042f82f7d830217db04dd87dec1b8a7fb70fff82efd2e820ccf3f5d937bb2e831fff04e292ff416620d312cf7b6504168636db044d85a6c17160c4b06358286c14b6086b060d8273419daad4105669f1fdea820dd522028587b5a831fff3f5b8587dea830c012b0f9f1fc2db609210f6d8301c198e08390bcc87ad3b2831fff353b9a52c2cfda941860085925c30216b10f58826c41b920d770bfb8210414820cc90b64b91041c1e0dc55b208b004132e17db5a206d90613a656171b6d8226c15360b8b042582eac13561f5b0ff4ad1042fb60abb04dd85d1c12ce17672c1382cc41a620a3d041883374a7a20c510f5c837cc16aa0c39055982a94cb11b441870387f1c2dce5db6f220c24343fd29041160085a5c3d2e1edb06ed834ec2d760cbb0598834c415a25d0b041864107ef021f450b628271419ee1677257d8fa242cf60ddb059d87e1c6b5e0ad0fbc0e5e043c9aa380ebc0dcccd1701978185a183715fb028b810bed82aec1376174706338e1841a6263d110bc62e06127a16c70fe38cbf4141a08830f5a68e06ec2ac5813752859dbfb03dd810beda5603bb03093d070387f1c2dce73330606828343fb217352599656062e7609bb2a9d82cc38b031f891f44829ec2cf61e7b0f6d8376c2fb608bb059d826ec15a20d316d40820c3c3038181243f90acb83030bdb4b40606062dee0c2f044fb6003bd031fff0f2b82f5c156e662f243f90d54e2760b432daf65a063f8e16e7740069a063ffe164d4d4082334111dba81af3b87f63b5030825680066a0614f21fff4540823343f3d8a818fffbd004119a16ff055b85adc3e1e1eaf042f82f7c2e9a088b05dfbf00529021f4504e285b14199ec1010b0f652076202d7011b6d8226c17160cdb377d6e2063ffe1663067783714a78e16590fec85f6c180e09970f6d8361c188e08f936c685e4c4dea0b330fff835cc1c2609730be982b4c2eda167eeb80c200414921e3d39448f19ce59e7c8d366a8366c17361f9b05c585e2c18961e4b0fd58216c14d60adb0675a240452a2176d102587f9482762bcb6480b500415667909070987a7417a60df90fa48354ce3b20c890be087ea417060d8305d082e03920317333b34624063ffe5a1f06676c4063ffe161f40808333c3f8ac10185bcb90030203b60114a892314f099de018fbd823eddc0317db041d85b9c65fa73333f846d80611b250db4b00c7d0c6db6089b054d82e2c10961f2b05d585dac105609ab2a97bc80314031fff29e17c8063ffe169529e187ae4187256fb0559833951801fc0185ad87d6c1716084b06cd82a6c6db67c8cc600d84cc6b81f4018fff8233413fdd401853585d6c8e15e4018b2494f1cdfde17db0fbd9faec6831d801d000931fc3e7de801b99991d7c141a0c553139822d4d391d0018624829ecab7e447ad000dfffcb2fe169ec000c330cb9cd7fff8445963fc2c9a08cd0ff49ddfc172a08550b2a825543d160a8b160085a5c3d2e099706cb82e5c3db60ddb0bed820ec14760a7b06038221c17ce1687060b82f6c2dce1f07067d9dbfc169e2e3d12b75dbfef1fe1f4d1eb982cfc84727c8d39679e1341b360b9b05c585e2c16b60adb2a7f82a8cf3ee45f6aa7fc5dbca906488b34455e3fe16866afaac7fda5fcb2fe09c52bbf82cfc3fd20b7924a28f5ccfb3a2c013bbfc3714dc3d577f8ff482de49afe0b4306e29b87c5802169704cb87b6c2fb60c0705ed85b9cd5f54d7fa80590c2c7c963d7334979d854dd49597f8b319fefad2ff617f052a85fa4e0fe0b4eb0bfd06cc169e0825370f8224416f2431717149bc52ccff0c01049e87ffc2daa1ed5064f8377c2fbe627f8ff491aca84ff165f30df5f1fe141a561f13c082f1a98ff1649059985c743e3a1fe904669e4fceb7e1fdca43fc2954e0ff1e5520b997afac0ff0b5f067f986faff7f67bf064f8377cbb660a910ff4984bacf7f6ebf054892efaf77f0bdb0b739ccccc9054bbf8b2482ccc8b7e171d0f8e98a2ccb7e5c8b3c9f9d6fe1ace55bf9cc79cccacb7f08cd2252516fe83660a550f2a8a7043ef617db046690412c37f1fe920d9506feca1a1fb1164257afe1aaa7914b75fc592416661f250652821cc12de1e79346a87fa4119a0b6306e294f1c2cb2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86e177488226c1536169b05c58212c18960dc5046582eac18d6176b066d820ac13561f5b04358d1e452a287910bf775d474002166d4370bba441686089b054d85a6c3d360b8b04258312c2c9616cb05d5831ac2ed60a5b066d820ac3eb6086b05258a5441b8a0b795f28b09443fdef2512f7b82d849d76176f2a41859642dca17db0fec8265c180e2c010f6d82d541b0e0c470552823e4db1a28db34ec85e4c15e217d30b7c85a237ca317c56128bc94416c29a510bb7914bc1376099716009a43c2c9a0d3105988b9e43db61e4d2ad682cfb34a354830b2c9d33c7ffa16e542e07c9461002650d04c487ec418e226793a44709461522bb90c128c5924166617250f9282294193e169f68e0859b415220b790466a1b85dd220b43044d82a6c2d360b8b04258312c11960bab063585dac19b6082b04d587d6c10d6295143c8837bc2f8a53c729de85f6c13760b311d158301c140e1edb06ed8311c58520d592d2e879130f23f09141c88af2b77231fff68c8bd6450dc2ee9105a18226c15360b8b04258296c3eb68d915c408587b072368bf391f87f941aca1765061c82acc1c262d9ac6c8c7bb59e21f5918400878f43eaa0ad506808220417de0a710589830b414360e1b05c585e2c2f960b4b0f658a544ea31d1918fff833e5bc02cda157488a5441056084b054da3a45dd2336db43706ba463ffef6914748ebc4417bdf691c3708db6c1536084b0fad87ffca78e17db5788a2804dcee960105df7aa46127a0b3305f187f8c3f6e0d8f06af878fc139e088b04e2a1b8416861f431b6d8226c15360b8b042585dac19b6082b0fad8a54571221eef6248fe24511221694fc48c7f953121b891bec68596575019891acb48239415660a1325d962246174a2a70f848c29c45c69b0918fffb82443fd20dfef048c7ffd01221fe90bbf602463ffedf110ff48217bbe237e7725fe67c47bc02cda15788f3b85eb41cf118466a3c462c9253c72f7b85f6c13761f7b33ef69c463ffe1f094988bac4410461f7f48f085bfbd6231fff4188820dc1bee171f05ef820fd1bc193118fff833fc2ffe91e104ff60c4616661fff6c88b8445da219d11867cac443da231fff7308bdb042cda0e1d05f682adc3f3e085f0b3f8222dcfc20cf97770b7843b2230b330fff831cc3f6e0d8f06afa37841bfdb111859987ffdbc22e1118b39826dc151e0a5f0f7f83875c041de118fffb7805cc22f6c1070e8217ca78e6fef0bed826ed0c21e611845b82c3c2f3ef6e0c308c7ffded820e1d05f682adc3f3e167f0445b40441c2a1fff6a08b704417ea73330f73828ec187652b77608770463ffeac117608e0f04177dac118ba6972dc8e721edb060399beba82336db0fa18226c15360b8b042587cac175609ab0b3187ffc19de0c39373b92d8c15460bbee808c7ffd6fc236db044d82a6c1716084b066d87d6c2cc60cef3ddf85f6cdcee770705df6df863ffe4a315f3094f0bcfc31fff0b0f85b14162616a505f48598c19decbe12518af98397c336db044d82a6c1716084b046582eac14b60cdb04d587d6c2fa60c39042982acc194643e516cd637874bc20e1d70f0bc785ed8209df40f069786139e08cf0f278353c16ae16777b6087bb43fd208cd4350627862d2216cef8f0c59242f920b5748f0c3875ed81e1e18b1b87fdc1a7edee0c0f0c2bfdedc1fee185899e9a37dc31f7543e077b86ccfe0e1d06a77bb863caade013f5d73b8612aacda116007db863ffe170f5c1085dfb2dc31fff3b0f79b863caade0114e071b862cda9bc0c370c271505c1fae1c570bd08375c316910b3b76b863fd208cd0f7682a4416f2403ec570c2874ccfdf2e18fff822fc11be0abf0f9f8303c3d7e8ca0c170c274c11164acf4eb0ab3843d7efca0d670c24f41666b0e105be82f8c3fc60a73054887fa4119a0b7906e28598c3dde7d8d05238591c1bb617db04edabb0361c30c01049ea3d84193e1e410bde829f4e78e0a910ff482de41b8a347916ad85fbb1ec3a0010f768592416660b79054887fa4119aeba10f9282294194a09c9043983714a78e17db04dd87a1c142e0d3161b08598c12ddc3618b2c82ee417a2488b1cbc8dbe33ac31fff06ff8217c2fbe64ef6ab0938d41135d56185bc82a455382e86144b085e6c10961e5b0619820cc3c7a3fd504898c12b12c309cd06e2a858416b60b8b052d9ba9342c31fff4a30859fd3cc2be61bddf85f6d4f419e618600824f43ffe0cef129094ccc2c9a161f6d3085f6c17b60e070b738cbf4e6667cdeed30c30043c7a09bb0698abe842db60c3b0f6d828ec180e0bc70f739cccc3fb20839063082264d8c60c83053a87af43fea09130f91837547ae194618656bee841a3a165b0bd385e2c2fb617ab06e2a0183d0c31fff052a92ff43ef6de010bed8587c2dce7d5539999520c19dd80618fffa9e8419de25210b26a3e855f431fff255ba1e831f4316db061d87b6c14761ee739998b9e34f431fff373ba1e86f91a0bbefdd0c30cc1066254b155e66e86176ed720f5d0c222c138a4473308e9849c52a2592705b082de5db42165516009f6759b422d5b6ad08207bdb4395a10be2baa839b43099777008365beb4353c71a30a3a83ab431e4d286d656874b424d95060f69686149216492c8e8296c1716092b06e294f1c2fb609bb0fbd85d1c18ce1767069882cc4c1be16d10554832a41852af2105aa87d243cba096537dd63a86a78e17db04dd85d1c18ce0967367b69a86f4f673332d1f61a8616f20a9137e3a8a842cc60c4ef550d4f1dbc0217db04dd85d1c18ce09670bb38265cd9eda2a1bd3d9cccc1b8a68defe50d77f411be0abf0f9f82cbc3c6e0a794650e80052942164d0fa6bbc832943166d42508317cbbfa0a9ec250c29e4e6a6080f046f85a7c165e0cbf0f1bbdc843e121fe904e282de4adda2c0104cb85f6c17b63d7322f99f675de43e221059f6bc863ef6176714e0830f3ee433ef904459653bae430c010b2487ffc12820d410f4882e442f221f9104ab85f5c2d6e0db7043b831dd0242166d5890b0c843eea) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x607f0b36838743dda1ecf06bf827142fa60a5b06ad82e2c2c9617cb05e592a5416c2f4010ff482de41b8a8f1139999e9ec77a18e898400aea2419021681061b92b3c3c6e09d30445a4ec5d9e1ba898f1eb0a243e7a0c8f061fb4a24159e4acf5610832fba5134acf065fbc824143a597ee144e12242dee089f064fb282529121f09256785a7df5c2088b066182715e9a194898f2792b3c2d3e0e1d68e06122751121f752d3792b3c2eaa08c35f046a22610020a494b84826043e6208b105fb838042e02080f6504bbc2414ee0e1d2a0bbdb03de1308d97b8482e2c113636dafb84c352c2d96c6e16f6865c27f6121755046fbeb841116d7b0fd84e84241686f9090fafa800526121f09046c8222c13a609c5496864c26169e17e91b6d8222c19860825044d82a6c1716084b05d587d6c11220b793f678b00417ba1697157a87b6c5cf2176efc84f6425b5c2a000ec84e6f042cda0e1d27a28271411160cc37ac887fa416f217c561286842794121f5f0445bc0257761be098faf8274c1116b209780485b143e8a094f05f785fa5d4120b9504aa82a2c580259c704cb8b8f42fb64346f504c2de4129a608ee504f482544118a098445a2fc3e413088b49d86c8261116c570e904c59242f9208d74dd06882611161fff6a0485cc417ee0b0f0f8782a3c959e080f0466ab084e792c6f0ea04c30042c921fff580485d0417921e5706bb8223c3d1e4acf0607ab0842ceef00984e2b15c36013093d059987ffd0fe21e7d04be859cc175e1eff0ff492b3c157e08cd637887d14138a1ec50b6285b3d13c2091f05bca74430fe31fff69f8822dc155e0ddf0bbf82bfc959e8bf18f9facec5e84293b0e9f8c7ffd83e2c6f10fa2ab7c43c5e1eaf2567834bd584209c50fc76b7c733e2e5f1061b92b543c6eac2104e28355bcbe3c5f12567bcb838be31f755cf8617c616f20a914f886e7c613a693b15dd8667c63ffe0dff0bef993bc3eea09d349d887b14199e0a9105bcbb44383e31fff0b269c4edade2cef1327785d35f7820bbee778c23343e9a4acf5f1082cfbade31fff0f5792b3c119a0d2ee378c7ffda5e2acf10f3b878bc3d5e0baf2567834bd584209d349d887e3ba5e308010fff83204186e0ab704db8274c959e93b13337bb3c758420d56d678e33c417eec570c678c200414921fff66b8859b4e6a644737cb8b15c42dee1f0f05478363c1c021e4979e887fa41c3a090f053b8e36cb23a5a4d068a8296c2cb60b6105c585e2c3d560b5b066585ead5ae2090d0b288f19cf01616630bbb830e412f22af510038bfedbae236c30b5d87b6c16f60dc505999663d7ae2086504b9996241be638c0deb8cb56c11eddd7185ed85f6ce5c63630d6b8e0f04141dcd718fffb15c42dee1f0f05478363c959eaa217cb8715c613a6d970c2b8c7dd58dc1f97184e9969bdb2e31fff733885d542fee089f04ef82f7c107e1e3f0ff4bf9c43eea1f6d04a69f823fce31f5f561082335e7a2094f0b6f85db411b20b79054890acc1b8ac250f338c24f416661fff2567b5ec411b2a8710f3e8588c124616730f3987a3c3dfe0abf7e3882a442d9e082505bca9c43f8e30a910ff48233416f2b47104bf87bb482ee1e4d6ce06d1c62eda74ed0fdf8fc5548e36e770b72859642fb60bb905ed82a1c76626d0cd438c7ffda0e20c0f045f87cfdf761d0718600859256f621eb104d885e3c16f20a9106e2abec42cc61f76d7d8c5964d3b20c47287d8291b6f6393b16dd875ec63ffe1ff70bef828fc11be93b170f07eec72762514eddd8c2a451bc1dbb18fff8236415228de106678209416f28310d9d8c2bfdcc221f3ec9d8c20042c920b330fff87c24138ae3310b8e82274116e0aaf06ef85dfc3efe0aff06d987cfdb002166d0f76829fd000284b1308e96474e78e447322db928c4c24e54ef052d8596c16c20b8b0bc587fa416f2092b0f5587eac16b608ab0bd59827c57960dc529e385f6c13760b270ff382cc41a620c510b68bcac594620a71279982a84a2e5f2b18400829243c7ac4b17a5893ccd26620aa106fe85a242e721fb10ff282e943e92ea3104347d2c6a7baeb3105e1837d4f91a5e9d06df712c62cc60c38c258c2d0c3e8636db245f8226c1536169b20df82e2c10960c4b05b0837143e560bab063585dac19b6082b04d587d6c10d6295115e5bc2443fd208cd05bc94f1c2fb609bb05988314526629b316248830e3366353dd7598c59643fb20c070f6d85b6cda1a6b7306df64cc6ac8e0800f198cdb45466308010f1e87ffd48620c19048c85d5c185e1e2f0f57831bc1a5ea9314de0859b45b7a17cf0be28b4c43cf253c70bed87dec538243c6d498c2d0dfc62e13114a885f2c17160c6b7f70784c73782166d0f76b28c4115dfe318be785f15ec620a912c3d859b43ddafa3104577d8c616d2166305bc82a44b0f608cd06e787bb54d41fa31e51885f3c2f8ae6e155187a8c612ba0ab2d518c2de59e21ca318524bfb8414e20b130635829ac2cd60b8b0bc58592c2f960b5b0f658596c1a3616890be9827c410a60aad0fa482acc2d3a082cd218c7ffd17a20dff055b8217c2fbe08bf046cbaf446db6089b054d87a6c1716084b0b2585b2c10560a4b14a8bdf4416c2f6c10b3682de41b8ab0915dc87df47afa2abd1346775f463ffe161f0be282de41522f6c16f00b36856122166d57487af470dc2abd18b3682a4553818bd1846cb4f43e7a31eed2e3dbdb03a7a308010524a4b4413220d9105eb830dc3f6e0a010580878dc3fd208cd05bc82a448566166d0f7685cdd3da20d1506e2b07441136169b05c58312c3e560bab06358296c10d6591d596887d0c19f236b6e0e8cdb6c2cc60ad7535096ba3bda309e13fa467b461b8abad11b6d95a2488e6095b062587d2c13c20d890b31829c415aea6a10f6b6eb461136169b05c58312c18d6086b37e3baa8565a31ed722e8bc24325a3093d0599bd34416fa0a730f5f87fa4119a0b790548938ec2cda0dc575487d3463fd282510600824f5aea21e410bde829f411be667f273482a442cda) (ReplayFast.packedGroup 5 0x1fe90466829e50f2209d70be29bdebea530c010b2487ffda45217410f58826c43cae17f7044785a3c3d1e0b8f0bc7ac8a41c3a1eed0b3b8343c111609c5053cb28246db61f43044d82a6c2d3641bf05c58212c18960b61046582eac18d6176b066d820ac13561f5b04358a5450f220cf705bc85f155f62c4910fbb6c8a6959e0c0ee914e88a411fe0a794bc4688a63ffedc290bef828fc1a7ef548ee14c7ffd17928c290671bd52413fd8c298fffbff242dfe0dff05ef87ffc11b2e749045fb60a416f2b028ec14c7ffc3e8a082506128333c11160a7971986c0a613a6088b053c87ffd27620ccf4b70bb443ff93ad494fe487eddea919fc9d7e485d7dea91afc9ede492b3c14f2fb890f5f8273c143af208f3e4d73a4400e2ffb3d3d8b004e6664f5eede4c3874959e0cbf0f5f829e52e118bc9849e82ccc3ffe1e7d04118588c12461e7304db820fc2ffe1eff0ff4a37241c3aeec97e50637262d9e0a79650492b3c157e08cd04458330c3e8636db04e28226c15360a9105bc82e2c10961f2b05d585dac19b6082b04d587d6c52a2c4910577a91c565921fbef764c387411860abee764c24f56a9282c904be835f410460bb70f47820fc2ffefb490b6792b3c157e0c91046c8209416f20a7941886cb2618720aa3063182acc174a52b325b160b263ffeb4c9065b85c3c2d5e09df06ef85dfc15fe4c7f70a46d3263ffe90c9066b82ddc2c5e092f04d7829bd4092fb49043c831e4109e0bcf0ff482094112250272c77643261802ef490ba085fdc171efb4925678303d75c2f6c0f7a4c7ffd769209ff05ef85f7df6920ccf53a4b9d263eea64eed3a4c7ffd53820c91045f7ed263e12b148dda4c3005a6920d41051b821dd66924acf5610824db6693c54905ab74d261802093d4ea485d542daa1ed5064f834fc959e627ecea4fc5259a92ad498f1fbd5239a93f549256787afbea930a797dc46d5263eae0c37045b826dde292666ee2a4c7ffd62920a370bfb824bc13be0bdf041f878fc14f2ba88f8a4c7dd53781b14986e2a4523a2930a7950246452614f2a148f0a4d2b3c3e7da1498fffa81259c92ee490411836dc2d1e8048f724f282416868e48e724c23fd2f118e498600b59242e82c048eb24c24f416661fff6224825f42c4609230f3982edc3dfe4acf055fa8924119abf89054882de5b892333111206892612aa0d55046682a45a892dc4986009587c137617db070387f1c3fb27f1b19807512613b60ddb0b4399d947e29c44984e987ffd509216b7044592b3c138aa330d424c300411164acf04e28330da7a2093706a0a9f03409317af36af701263d1eb788c024c2ffda51216fedfc4c30043caa5ebf0bed82f6c1c0e1fc731229752b6f134acf4de08303b2f131fff065b85c3c2efe0aff7dc4ece24116e0b0f05578277c1bbe1f7f067f92b3d1411b3898400bb6241b021e770f17821bc959e0d2f561087e3d7dc2f208f6c4c78f51d120cbd057185b8c2f6e098f05af824fd0b124acf0b5f616261116))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x166d0f7687e3dcf9208af65188b9cbc3530a490fffb3aa42e620b4904ab825dc3e1e0a8f06c7bd5239d531fff5c54858941bae17d70f7b828bc2e3e1f1f0bcf87e7c18be0a5f04af8357d15524acf054f62aa63eeaac210b2787fa41116c2a91b6dad2a38553089b05c5831ac3fd209c505bc82a45195217c54f88632a613de0a712f906d2a70ae2500b070e8593c138af8a90be2a17c3f15372b304f76e2a79d92166d445487d5c125e0a6f68a4622a6180216490fffbd4a41a821e9105c885e442f920a370b5b836dc176e0877063bb5c856e524acf049b6dca61c3a1eed05ab87cdc111609c51b6d8226c1536169b20df82e2c10960c4b05b08232c17560c6b0bb58336c105609ab0fad821ac52a2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe1a906c082064183209190bab8235c3cee0d770417830bc3c5e0aaf0f57836bc175e086f063792b3c1a5efb89043c831e4112a0c95058a8373d3782ac210548b5bc43fd2) (ReplayFast.packedGroup 0 0x400878f43ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b72 : f 72 = true) (b84 : f 84 = true) (b91 : f 91 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 79, 85, 90, 111, 113, 121, 123, 145, 169, 183, 193, 206] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 183 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h183 : (2 ^ 183 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h65, h79, h85, h90, h111, h113, h121, h123, h145, h169, h183, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 183/2=91 by decide, show 183%2=1 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem Packed33Bank.L0Proof : Packed33Bank.R2.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b39 b42 b45 b55 b56 b60 b61 b72 b84 b91 b96 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x64e024e8227401383e3a0f1d81c706c74163a031c1d1dc1a380a3a091d008e0f0e83876061c1a1d050e808707077830701074003a1fec0fed03f6c37d817da03ed0ef606f6e05ec19ed04f6807b07bb60eec06ed0d7682bb00bb7c39d819da04ed0476007687db60f6c076d0db682db00db70eb606b6815b412d802da1e6d839b019b434da0a6c026de1c6c0c6d0236821b001b43f5b07d603d686eb41758075b876b036b40b5a09ac01ad87ab03ab40d5a1aac0aadf80ab01ff4395a0cac08ad0056c3e581e5a072d0d960596e032c1d2d0696814b024b4025b0f160716818b43458145bc0458385a0c2d02160416800b61fcc0fcd03e686f302f3701e60ee6837340b98139b00e60f6683b340d98359be0acc02cd0e66833301334119b00660fa683d340e98369b82d300d343a9a0d4c054d8253005343c9a0e4c064de1a4c0a4d0126871303134089b0426002687e341f180f1b86e302e34071a1d8c0d8d816302634031a1e8c0e8dfc0d18351a0a8d01460e4683236048c088d004687c303c3703860d8682c3406183a1a0d0d814302434021a1e0c0e0de060c1a0d0506808307034181b02060406800343fe81feb81fd06fd417ea03f41df5837d017d433ea09f401f5f077a037a86ff435e815ea02f5873d033d409ea08f400f5c3ee81eea07750dba05bac17f806ea1d7506ba02baf04ba00ba879d41ce80cea1a75829d009d438ea0c740475c10e800ea1fb507da03dac3768176a03b50eda06dafc0b68136a01b50f5a075a80ff606b41ab5055a80ad072d7065a025a822d401683e6a0f3581cd06cd4166a03341d35e0d340535049a804d078d41c6b031a0d1a828d40468386b830d010d4106a00341dfd87f503f540faa1bd40bd5f01ea0eea837540ba813aa01d587b503b540daa1ad40ad5c05a839aa0cd5026a046ac01a83eaa0f5503aa0daaf05aa01aa875541bf81aaa05fd81550255402aa1e540e55c0ca834aa0a55012a0e2ac18a808aa0855002a0fcaff07ca03ca867f43728172a03958765036540b2a09940195c3d281d2a06950d4a054a80a561c940c95024a82250025787c503c540e2a1b140b15018ac13f803fa1d15068a028ae1efc0915008a87850385606141a15050a808507057c1828082a0815000a0ff283bf60fe407e50df282f900f970ef2037e8379435f815fb02f20cf28279403c83dcbc1dc80dca02fd0e7e067e86b9604fc02e50e728339023f7007e0fbe8139411c801cb07be03be87d941ec80ecbf0db205b280d943ac81aca05658259005943cca0e641b7dc16f80cca037d0ebe06be815f6097c1a65053287190319781190219402fa1e7c00650fd2c1f480f4a1ba505d201d2e1da40da502d2806907a960ea406a50d5282a900a97c39481cfa04a50452005287c960f240725059280c907497069202928249402483c4b07120312868940448184bc0848104a00250fe207e281f161bc40bc501e2819f069f7053e06e2809f41388038b0f620e3e81b143588158bf80b107314198a04c408c50062c3e881e8a0c7d03a20da2e0b4403450ea2835101514128b00a20f22839140c8808fbc10f8348a0a4501220e228311604441f8507c281e106e1705c201c2801f43f781f7b03de0dde876141b080b0be0984018505de87a101a14150b01420e42832140908110b802107c141e0a07041b0582c100c143a0a0d040505e090401050f02838101814340b05020102870141808080b8201000143ff20ff807f986fe02fe407f21df803bdf876f036f40b7a09bc0df900dec33f013f201f90f7c0f5ee04f808f9075e803e07de41ef303bc0dbc82de406f03af3c1af00af2097900bc0f3c81af61abc0abd033c869e029e7013c0e3c831e408f010f3003c0fdc83ee40f703773e0bb803b90edc836e016e4057b04dc00dc87ae41d700d73872f032f435720ab804b9822e002e43e720f380739e1b380b39019c874e034e40a73049c025e804e43c701c73818e068e4147202381c39830e010e4107200381fd9ff07ec03ec86f6417b007b21dd983760176413b201d81ed9c1db00db21ad9056c016c873660cd804d9045e802f07cf783cf01cf4367a0b3c08d9006cc3eb01eb207590dac05ace03581d5906ac81560256601581e59072c819606967c04b038b20c59019e0e9e811660d3c053d042c801607e6707cc03cc86e64173007330ecc06cc8166413300333c3d301d32093d034c0d4c82a6602981c99064c8126002670f8c038c86c6406303a33068c028c8246402303c33f070c030c86864143004321c19830601064103200181fe9c1fd00fd20be9009e0f1e838f603e8063d0ef4837a017a7867a027a403d21ee81ae90574c05d039d20ce902740474e1a3c00e90fb483da01da61b680b6901b4875a035a7c0ad012d201690f34051e808f61c3c0c3d021e820f069a701340e34831a408d010d300340fd4800f43fb80f53c3750175203a907ee0ed481f760da805a90dee826a006a70f54075481aa43550155301540e54832a409501153f82f7002a43e520f2807290d94c165006521d29069401eee052809290094878a038a40c530d140eee828a404503853c18500852082900140fe483f2607c81bc905e480f20772706e402e48272403903d930764036486b2415900593e1cc80cc902648232003243e9307a403a486d241690069383520152402921e480e49819206924149202481c49e0c4804490424801207e241f1303c40dc482e2407103b13836201624131201881e8983a201a2435120a880289f872203224091200881f090784c0e101bba1b0905840184e1d080d0902848242004243c13070403048682414100413c38100812080900040ff883fc607f005dd0df882fc00fc70ef806f8827740be033e304f800f887bc41de00de3e0af002f10e78833c013c411e300780fb883dc40ee036e382dc00dc43ae20d700571825c005c43ce206701a71e01dc0a710138871c031c408e30438003887ec41f600f6386ec02ec407621db00db1816c006c43d620eb006b1fe1ab00ab10158872c07b741dbb036e0d6e82b7419600963822c00b7401621f300f310398c3660166203310e6e066ef026e046e874c41a600a620931804c078c41c6206301a31c146004621c3106180218c106000621fd107e803e8f86f402f4407a200dc1dd10faec1eb80eba1b5d06e802e8e0b5c035d04e8807407b460ed006d10d6882b40757780b4073441aba0cd004d10468c01a03ea20f5103a80da8e0b5003510ea8835401546095001510f28839401947e1a500a51012887140314408a304280028815743f201f2381e406e4412ba0b90015d01c8c3cb81cba1d9106c802c8f04c800c887a441d200d221a9182a400a440cba1c900c91c0920112200910d2e052ec3e201e2207110d880588f80c4009743a220d1005110488c02203c220e1103080d08e0a101c5d0108831707046045c0c11020882040004787f803f8410ba07e01be105f0c07c03bc20de102f0002ee19e009e100f087e707b860ee006e10d7082b800b87f0e700670813841f3811c200e181e707d841ec207601b61c16c0373a036105ce0eb0835860560096100b087980398781980698414c202601c610630c08c010c200610fd007d0e07a01ba105d080e8076860da005a104d0806807a87c0d4035420aa101500e5080e761d9c0d9d0450802807c870790039086c84164006430e9006908148412400b3bc133802421e210710031086886019c0a210f4e808807087061002108208400403f8307e003e086f0417800783f0ee006e081704138003821ec181b006b041d3a02c01cc1c0980118200c10fa007a081d061b400b4101a08750035078150025040282069c1e410d4ec15381c8206410d200520e02401c41062081100210600401f8107c081e006e07c170007021d8106c002c080a76098001810f4083a001a070d40054080a043900190302400440802043e00393bc1e000e021b0105800180874060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bc913188cf24739215810ed08df26141a37d1068d4ef263c962bc984a589722679325c904a5878ac77622fd104c4497262bb60be29ce4c932479922ec904a58246c52612ec98524878ac77620ac904b4825547ae2081a9e64c2fa413622fd10ac4493262f2a20c90be68304a61930d4b059d48326100215db0eed82f6c12960d4b0ba5821ac2cd60c2b04dc8562413821e789ca4c200414921ebd0fbe87d6c19b616db04a585d2c19961fcb06958232c776226311224c26242b1228498ed882b2419e217b10ac04be2679e22f7119188b62277131e1518c44ae2614c60be299c4c57e411a61dd89ec4cff443d792d8984008292472120a910b488d22263131ebd04fc825ac2ad6094b06a58576c187608db181848a262d6617030fbe4b22616a216289a44c7af44a121f7d1f848c22677e216b29044c7d4c11153f098f5e85c0c152633091d84c59cc56133c09069d4cc263c2a0be304fc8b4262bb6350984a5825aa4a133c090fad4e42610020a4911f882cc42e62160104a485a242f2a3bf10b598b0247813094b16384b0263d7a1f5b0fbe85c0c15060be30eed8352c1796166b0528855e277e3163b15f8c5d2c17b6347091f8c200414921ebd1dd8898c41312158915788252c3eb60d3b0fbe8d5c44ee21ebc9578c2004123637709178c2cec2ce53cf18f5e878ac1a56094b0ba58576c18760cdb18184fdc610f209f897b8c91c44d613771953889cc24ee316b30b818320c17c60bdb1eb8c5d2c1a3629309ab8c28ec2c761e3b06a585d2c3e960abb040d82c6c71620ac91538c33c42b0217c114984f1c62f9a0acc9638c576c68e317cd0409491c63f960c2b0b158252c2e960ccb069d82f6c127631b09dd8c292417d21de9056448ec63c560b2b04a58332c2bb60c3b045d8c6c617c621b1855985acc2ea636b185f9859ca4d631ebd0fe58ae443d7a162b17e88332c2e06093b0b594e2c6149217290f94825543c2a167305498b7824e631ebd0fe58246c187616b3189885d2c19b61f7d06418a4c62f9a1e0c9898c29241a560ac905f48d8c63b6215889318c20043ec20ce10ac04c8c63d7a1e4b04658252c199615db061d85b6c606316b30fbe8ff462e060be297e8c30ac6fa3174b05ed82f8a77a30a930b394af4614921ebd0fe5830ec131216b305f48264c15921f7d06958fb462e960cda9768c25541856174b040d4eb463baa35511328825642cb217e49668c252c2e960d3b05ed8cc8251a309bd0fc189d4241a30a2b0fa582c6a5ea31f7d1ba8c264c2d65275186218242a76a31f3905fc875e42b7123518b498302a7aa31d630bac85de26aa309bd0f5c85b0c3e712951840082d2c3f5639210ac04b9461036174b0b1d499463b660d5d0b058233264a31f5b0fbe48946137a3f910f0187f643e7216b90b2c8230c2b7217f89fc8c26f43f6a0b590ba68260c3d712b918fbe8252c3eb523918f0a859ca7b230be316c8cd0442c7535918b4985aca4b23168d05a64e6463b261fb10ad64c6461a961fea90c8cda4414753e91861d8252c13d5369186a58216a4d2315fb12f0831ec1aba2291858b85af279230c6104244b2463f761f070b14492463ed20c309c48c31843fa128918fdd8781a612309bd06618230c3b152f118fd0878c26e231db305838321c2b76167b06938785c3dae1dd50b5e82af41aba34e09888c59243dd224e10eea83574114e16bd0b3d85c5a6423160d1108c2f6c2e960d1a9608c318c182534118ba582f6a482330c10b144e0462c921db30f8385c9c1a2e0ad719b0858a4157a1ee90fee877543c1615f296f0c218c181535e19e70877524bc316490ed985bec2bf615bb063d82c1c11ae0b170b14857cc3fba0abc9170c7eec13f53ce1864a857ca59c30bbb04b34d3862b1615f29270c59243b661fdd0f74857cc3baa08d70add8349a4ec31fbb0b934ed863f760d1695b0c7f742be53361868b82b5c7ac32c010b5e4b5862dd216289ab0c3004137a1699059b8203c2d5e0a6f066782c141a2233410f9c8c9863f761e469130c292411520ca906054d1863bb216f89230c2054164a16c49430c3004137a0d570bab856ec18f609bb0f8b8251c3c0636c1061c85ae46b4315e1060887d02734334c115108304a634334c10b39486861a96156b0b7c4ba8619b636a18ba585cea4d4315bb0f0b4ea863d7a1e4b1a508c88245431ebd0f158e0846943094b0b518c102714309bd04c185e0c2b6520a18f0a85be27e43161b0f0d8252c1a9615db059d8cc8669822e209190c2a5413d13d2184008d0041491352184c682a324a430a8d0b664e48615b20d389490c2eec122d312185dd85f1a424315bb04dd87d025c431ebd0bf18204c2d462a218fc5859ca64431e4b05a58252c2e9615db0b9d8df0270431e2b05958252c199615db045d8df06698216730fc58204a57830a4905af82b2247831649060c878642c5135c19560829224b830a070f03856ec3f7608d7068b8bb0658020abc9b60c26f42e4609230f014ab0618e60ac89960c2924119216729e60c7e2c10c60c129a60c5e2c102524c18ab887d0271830d4b0eed4a3063da215809860c56ec160d20c18fbe856042db60ccb046549d0612421eb89da0c56a42d792b41869185ae266830ad71600899027a830c010f038791c62820c49049087ce262830c010bdd8781c5c831f410404821224c8309fb0f838345c648309310f1885924157a16bd0b7482ea42c5128418add826ea608315db0bf14810617061f389fc0c23941a4a09549bc0c30042f761e0704248312410123d8184b887d025b03164905238251c2b760c7b05838241c2c5217f104244da06140a0af89340c78542bf13a818f3182b942af132818600826f42f761e470fe38325c3e721eb90b618780c2b06174504b889c0610721f409d80c30042c9209bd04ac835643c061f17064b82a5c2b761fbb0b3d85bec3e0e0a7b0f188e8062c5215d10fa04c80614c615789100c7c143d093c018b02829e2580330010ed94d0062b020ac905a585d2c1a55300186258292c2be5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96b05648e754618a0be319e482f6c3cd20af10ba589a0413f21dd90fd58e95273ab0a491a6a825541036174b061587eac2c7609890559879a4671209f90fdc82ce269ab087904e8827e271ab0a490b59830ec2c76093b12b28252c2e960ccb0f15825ac10360bdb0b15826243b620ac90b0a879a412aa3f7105f14b95615920af1132ac5bc457c93a558bdc82ce254ab1fcb1b184c95610023aa10ac04f1563d7a15bd0ede82ef42f7a1fbd173289ac4646209890ac48e25410020a490680827c43de239150b948ca542d660c3b051d858ec12960d4b0ba5834ec1576081b1c584ca563d7a0a930b8188794618a2be505594e25610020a490ac082a442d223b8904c985acc1876163b04a585d2c1a760bdb1a8ac59cc10c60be29c8ac20041a020cf1187248456137617bb0add87eec3c2e0ad717604a8562eca0984990acc6a42ce5221596f282a4c43ca0ab315f282f8c2bb60bdb04a585d2c2b56096b0fd582ce467112be58b398274c16760d4b041d4b796100216b31b72824ec17820ccb1db2487962c76174b05ed8f6226dcb16b30f41828ec1a961eda9972c29243e92161504e88ce242ce524e58fff87edc2c5a1d769872c292479e20ac89fb2c7f3418c637658f068884418253b658b158562256cb0d4b054d4cd961876375091b2ce16463113d659750859ca5acb096b04fc4d596129615da92b2c30ec1276094b0665878ac2c5624649732c200414921681059885cc411920a4f06a789fa258cb23b1123889196776215889c32c7af419061f031032c5acc7f4b2d9106094be9618760cad0b5949e967e4a34249dd2c2acc3e860c3b04a58276a7b4b0c0119b087eec2f761f4104a8824c42df615fb0add831ec11ae0b171eb04aa96177608069952c56ec17760c6704b389642694b08450b12492962f761f409c52c7bc4614928a584e982aca614b09f104e94829612961fca9f92c292410ca0c650b32822bc133e1d5f046f82bbc7c4a392517124949664c209fa9c92cefc43d7a16b305418bb627c4b0a631712cf0244c49362584d085be24c4b1ebd04b587d6c3efa16f905a18efc415653425840087af43ffe3ad905ea85f543faa0c350bbe856dc176e1f0f06478767c3fbe0c3f0b1f878fc167e173f048087c042f7a0a7d0f7782c647d0a254511a28f9143cc63c090f15834ec77623fb90b394c3163c2a0be30aed85f6c12961f4b0f158306c668b3bb104aa48d16149208791a9c8d51619ca0ac892a2c21a43bd216151522821e47c8b0be305ed85d2c1a3617cd04064a91612aa17eb040d8306c1296174b0fa5856ac12d60d3b068d858ec2fb60a0d055982b84160a3d8505f148e163d2616729ec2c59243f461e631ebc859cc16a233891102858a27d0b0a4917dc87e8c54f208690f24877a42c2a2d0504aa85fac1036094b0ba5856ac12d60d3b068d858ec3cc60a0d0559859cc15c208d31a304b4162c920b650405890142ce60b3b06a5855ac43721eb11e7c827e42c520b051102c2b44160e1e311a02c56ec2df5240586858f7e43d623ff906a58efe27ff30a490415855ac625216889dfcc7ffc10b60b5b11fcc59742d593df98b24876cc79f2162905838221c190e15bb063d859ec3cce16670f6b8abe62be60d5d0b468353279f30b5105ae87ea4119a1e87063d8759a61f31db305838321c2b76167b04eb87b5c580215f306ae8242a7af31649049885bec3df615bb05dd82c1c12ce162905ae823326cf308d305598fa4448c12a79852489b641a96092b059d8eec415921e630b39833947f712079967087bea7f731e15131c4bee66b72179505f48eec43c56094b0ee5829ac14a209789adcc29246c723539119c87924657121b98415820ec14761689055982bc42de209d2995cc292466720d4b05e5826ac2cd60b3b052882b943cf217650b398316466120ae10f348cf2266731ddb05f148ce6149225390b9482b226a732bc90f15494e643b20a4904958216c15920aa90b564b8e65b2216b29b1cc88e44c730955060d87d2c2fb63470911cc58543c2a0815176c8c7647bb226d906a5826ac3ed616eb059d831643e0a16730f498561247b31fbb0bdd4f76643b22dd98524824ac13560ac90ad88316263b30ae11be4487661a9626d89f6ccb0043ba92ed9936c8db661a963958936cc776c68e13ad9840087af46cb20899064c834bc12de176f1df885acc5612235905f18576c1296096b0b7c8ad663c2a33598b49859ca46b30bf30b39878542df23c0904b54e5662cd6167894acc29242c2a1695056487ca41815365984008292445522699054885a442e6e0af717c4891667b3238598f5e82acc2d660b430ba987be412d6156b04a58352c4b920b3b1b584f6661876163b04a585d2c12d60d3b05ed827e417c61e151b4cc798c2ce5269985248c864423221291e8c898c42e923bf10f5e87ffc15660cd30ba98350c58e2094b0b8d87a6c2eb60a8d0eee8f1c27a331e4b05a58252c2e960c3b12e485cec436121198f5e8584c1a9e16b31318830ec12961e4a990cc7af453d2281910948584c1a9e3be90b594a06610020a490f5e831f46bd20b3113f4cbdc43d113be9861d824ec12960ccb0f15858ac73d135e991d8891c473d33bb104c44a7a610020a490f5e85cc44cd2212915348fda412961fcb048d830ec156616b306a188ec4141a3bb10656856227ed31e2b069d85aec776224710ac4886c41492163b0ba58206c3b620ac904b4855a412aa080b1734c59cc2ea6088a9334c7af42c2630889534c2924425229a912e48252c3c563bb105f1891c417b617db0ac485d2c3e96163b060d876c42d660ac90bf98b6a612d209549ad4c76c44b531581067882b22535321a905f14c6a612960d3a90d4c576c17b6094b0ba5834ec2c7616730ba982aca45530a490f5e85a8c13461777052785fbc17c615db05ed8252c2e961e4b0f15825ac185626311dd8826242b121db10564825a462531e6904fc484a65f12173706078e524445230889d14c56042de209b10564488a610021ebd0b818320c1506) (ReplayFast.packedGroup 6 0x1ee30f2387a5c19461eb90b5c8e28e3b320cd913408828e750216729f91c5d2c5e47163b05594dc8e2c921db30f71824c42df61efb04fd857ec2b760bbb0fdd831ec160e08d704b385f9c2b2e1e070f9382c5c2c522c010b8a85fc43baa17890f72857943ae215f30fb187f742e9a0cdd065e4ef0e3b66167104f28cd0c2bda0a9d058e8277c2fbe084b05118930c126216fb0f7d857ec2b760bbb063d8235c2d0e1f2716008e00a49870b510eef85814618709630fe6834d41826374385ed85d2c1a362b438f3a8203266870c4911a1ca24466813d438fb1835325a87167b054b4d50e1802164904dd82c1c62871f410b28858a27c870c010edd85f1c3e8216210510859126487164904de858a4160e17070add82eec140e0a47061385e243e7216b904228ec0457070cc30b124ce0e137a1e310b7d827ec2b761fbb04bd87a9c3c8e1d610b5c82b0c13e9368385298558c12153a838600859242df609fb0add87eec13760b070f0387d042ca20a211ffe4fc0e3baa2f038f8a857ca6e0709930fbe49c0e180216490ed9824c42df61efb04fd857ec2b760bbb0fdd831ec13760b07046b85a1c3c0e1f270fa08b00412e217890bf8858a413ca38038eea87ea460071f151001c5d742be53ffd8bc48bff62fe216289bfec258c3f9a0d3506098c95417b60b750ba58346c101925fd8b2482f44162a162910fec27943ba93efd862d85d2c2d3536fd8f4187b6c1a963338957ec3004137a1ee30bdd8781c3c8e1fc70f4b87d0412b209710f5c8d5443e721789065182f1466fb158306a248df62c921db30ace87674107e1f1f0f9e8269476c237809f3ec30042c920cb1055887e24160a1e070fdd8f1f613f60930963ec2e946ac1347d8503891f62b7608269c3ec30045b0208490f9c8281c12b221209bdec28244f7b25c104244eef64b7a080095dec20043d7a096b0fad87df4134625bd9b12827e2737b1ebd0b5182f8a637b15cd05e682a327d7b099304d64baf66aa21e029b5ecc844182526bd8f5c8d544557b1f230f014caf63e3a0bb505864f2f62bf60cbd1a5ec31ec162d24bd85ae89a42717b0c01046b82b5c2b761fbb0b7d85eec12623b3d84a887d02567b0801052489e742bd215951c2e8e8f415020a910b4885ddc5aca094b061d88d924c7b0d230f014e8f677621e2b0495834ac1656094b06a585d2c1996091b0aed830ec13360cdb045d82acc2d663d89040087af43ffe0be30b5182fcc2ce60d0b0ba98d30416161f530fbe8773417be17d50fea820d43b3e1fdf061f878fc2e7e0a0d0f6f834746eb93f5d855e85f742c51375d8ed98258c2bbe15cd056882c142e221e310b7d857ec2b760c7b046b82c5c580215f306ae85af24cbb16490ed985c543e2a16290af98321c2cf61ed6922ec56ec11ad385d840087af411320c990f1b8eec44342092a93cec20043d7a359d0f0085c043f7a167d1e664d6763d7a2e1d198e8e274443a09a30ede821f417c62cad0aed82f6c1296174b0615826242b1209b112564e27610020a49054885a442eee0a0106808f154799a3d911c2c4cc7610020a490f5e85a8c443a0a910b48828041a023c55122c8f3325c3b08010f5e824043e0217bd053e883d2443b080105248bdc4131215891576826c42b620b290b948f154595a3d190ac0856843b423ba50ba98a7b454aa094b069d8da6253db0be30eed82f6c1a96174b04d58a54418b238ec9576c8eb44cda20ed1e7a8c3142ce616931f964e3b62af20be31876ce3042cd520ed8400829243d7a169505728d4e453523bc905648e4543cd20af10b78856042f7217c1110a87df417c635650fad499b614c60879052487af479ea3dad04a5878ac12d61f5b0b5d82b243efa16150f34855a43cc615f90b3982d0c111523ad94d68d2b27b5b17eb061d825542d661e151b584a6b610021ebd12568252c187616b30b8185ec4595a3d191c2c87a842b012cad94968b9d2695b2bc91256c29243c56096b05648585462513f2d8b59830ec1476163b04a58352c2e961e2b055d8206c52b209549296c20043d022e649496c20043d7a17010f808c0b42d461fb305f18576c17b6094b0ba587f6c1856163b04c48e2941565302d840087af43efa2f710fad8236c1312094b06a58568413e21ef10f50830ec2ad6083b13408a292439b344d06094fb362d660c3b051d8252c1a960d3b055d88b36181616729e66c200414921ebd0fff883d43e320899064c878dc1a6e1ff70657831bc2cde096f0ab787dbc7b1a278d157a878544c9a094b0fe5829ac2b120b291e00499361a7616731e2685acc3b6225649e26c2fcc17c6344d9b6c8776a489b0bc70be3856ec17760b07046b82c9c47823ed893c6c29242d2a17290ac48cc343f953d8d85248ca342d660c3b049d8252c19961e2b04b5858ac159209890b0a879a415f1328d85248324c7e1a15890fe58252c3c56096b0564858542df13f0d8f5885a4c6dea0b650b4a8f434661b094b04b585be27a1b0a490fe58576c1312320d0b3982cec11760d4b0665855ac16560af90f3482b22641b0a490b24876cc1a160be30b7c87e8c12c6156b05d78352c61f2092b11e082b2410d2162905ae82d443f520a8704c3856ec2cf608d705eb8b004121615f29b7acf3d42ce61e15157ac25542df235090bf54f3d614920d3b045d8252c199617eb0595896d241eb0801052487af47cea0a81054885a442eee1f7d1dc487d6c19b6094b0ba5830ec2e76217599ac85aca7ceb3c75173ac20043d7a15810f258c8c4129616a312e44f1d610021ebd0fea820d42c7e38d51ada85a4c54aa094b069d859cc3c2a23b5067282552476b081b0ba5830ac6c6135b58b498a6d24b6b0ac90b0a82552536b0a49165a859cc1a7608bb04a58332c3f960c3b0595826245caa0ab2965ac78541492243504a587f2c2f5617eb0aed830ec1312095505f182acc161608d30fa9831e410f20b39171a85d2c1a561d6b1f1acd35415912e35852485f2c17561df10eec879a42df20b6b06658766c2b9924358524878ac2b56))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x287b8578830541589207b8b398feee3cc6167897ddc5cec493537bb85238791c128e15bb0fdd831ec11ae0d1719b085d5c467539bb8f5e8250c2bb131bb84a58298c64a13ebb84de829ec7a76167b05918788c152e1e02915dc20042b021ee11a5dc792c129616ca9c5dc78ac159128bb8b24826ec2f7615bb0fdd8281c3e0e336106248ccee2b521628919dcc64c15793d3b84dd85eec422a15bb0fdd8355c15ae319319b04f8ee48760800971dc7d6c7fb6094b152a4e8ee137a0c9d0b5e82af463262c3b8f1182c8c3c05243b8f258aef42b01283b84c4856242de2351a9fedc29243eb60cdb04a585d2c3f960d2b1e6d48f6e3eb60cdb04a585d2c2bb6173b1a608da64734121db8bd8822d47a352edb8eea8349c3e4e15bb063d8d50c2bf609309e6dc2b24776216f104c44936e2cba15ac9c6dc22d42b0128db8600826f42d321e990f9c4bd6e1a6a289b0f068ed6e493631a9048d4cd6e12961e2a91adc5d746ab53d5b9ab2878aa5ab716510fd44d56e187a08bc92adc7d043eb2174494adc33c41311315b84a58352c1a761ddb124d8304a4cb71fbb056b4e96e199e167106248c16c62421606962dc5a74193a0bce922dc7fec104e0b0904124c16e180209bd0b4c856642c89379b8600826f43ffe0bd5051a858d43c6a16030edb8223c3d5e159f05cf828fc127e0d3f0f9f822fc108216410b7e877f465a61dcf05198c46a4937178b15104e26e129616ba944dc7f3412c60d351bb24fc6e2d7215bb05234dc6e2b762b1a938dc7754162a1fd0958dc5bec148e23aa918dc33c42b013d1b8f06883442b11351b84f885ec47a41391b85ec82fe2523715750ac04c46e2c92084b0552878e4160a396b052585d5411aa0c4b16008913411ae0cd70b6b87b5c2b760bbb063d859ec2df61dfb0ed38215c19f616c7061385e5c3cae1f470643878c412622d6b17b5858a417a21f6904f7828144c6609df1f19834743e3a170d06198254c16e21e250b9c85d125ed716490f7185b241aa215b90fe882f6415c617f896b5c7f0c1446170d04ef4e5ae3d7a29ab04f78281451961fc305118308c104609df0fbe85c343eb608db066d85e9c10ce094b06a585d2c3f76167b0535855ac2e7609fb06a388eae3c6209310b5c87ae415a217911c514a6ae2c921db30f7182c5417b22e2b0b64827943baa0d270b9387c9c114e2c330add87eec18f6167b05a382b1c182e1e470f4b857ec2e2e16b90f9c824c419460a5905d4834742b720cbd0bfc8262c18792e2b8b248e0ac3baa0d270f93856ec18f60b070afd8d0ae2c520bd10f184e0ae67960bd10f1885bec13f615bb0fdd82d1c158e1e471da84cf2e2c921ee30b148bb2c160e35d30add83474148e16971f65c328c2d712ecb8b24858a4160e17070add82eec148e0807061387ce41612178504124a32e13de263304ef8f8cc2bda1f1d068e8b74c5ee217df18a5885cc160e17070add82eec2df625b298a5c59243b6608690b6485c5470160b650f72857944116398b1bc582eec16f60cd711c5857cc19a21fdd1e5e824c26f1716490f7d8245c3c6216e9065e48e2e3dc609670acb8f50a6b170931103c82d32731708010fce8e82c7a161e8d069d822ec6a16094b0665833042d961dcb059587b8414a23bb10650876c42d11208b8f0a87d4c15660c3b0b1d8252c2e961e2b040d8cd127a1716730f318e6ca6a170a49069d822ec12960ccb0b9582cac15923bb10ed885aa274170cdd0bf38205c17760c7b0f7d87dec19a209309c05c59243b661ee30eea891341a4e0b270f938229c2b760bbb063d859ec172e08d70beb82dec17f617e7062b857ec2e2e0b710f18824c42dd21791065e85b8c61e61751052c83374141617449879c76cc19a20d5d0af98254c1a161d8b0ba282d4c3b320ab3061d828ec12960d4b069d859ac414521738b24876cc2c521e2904f28c6cc2b7616fb06938785c132e09d70f18824c43baa0ad105a882ea41aa21fe50f8a8777c197a0add14d9857cc19ae0bbb12d9c33ec726539b38b498fb3253671df314594c6ce3b6608fb060b8235c5a661dd50f8a857cc2eba39330afd831ec162e24b3861e832f271670b5105a64a2ce3dc61e8d04b18238c5352090b1e788c39419263bb10b788a4cc2d652d338f93831ec2bf639338fe8878c252670c3b0bb48252c11553e3399a082c346c671fbb0bd3498ce3c3a2dd3067087d844c623d19173a4b0ce1a4e1f270453856ec18f6167b0583857ec2e2e32409be9c59242d920bd10f18857ec4bc20c7b15314b74e567a09ee9ae9c76cc160e0c870add859ec1a4e1e170f6b87754157a15e51569c2f742be532d385828e34a45a70c490424859c45ff934d38fe68934e12c60c129c69c59243dc63bc31b9185e4475260a090bf885f7c2c520b070643856ec2cf61d7b0b7d8291c1a4e1da70b4b8355c3dae1e31160082b441096305319a182a742d3a279304ef4914e2f9a1e7516718204a60a71ee30ec482c3413be3b9313c9c328c50253b9396c9877544cba1fc5042987aca5b271db30af2829142be615d30f594c64e3b6615b304d98282c2d1615f29349c5aa415913a938425859244a2633430bc4857b4153a0b1d05038781c13be17df0add87eec14460b0704fd858a43c620bd10568827bc6a270a051df14944e3dc61eb11471856ec3af616fb05038291c2d2e1e31042482b44153a169d058e8277c194617df1409c288c5dc5301384a585d2c1a760bdb1bf1c59cc3cc60c129df1c5f343cea34710aed82f6c1296174b0b8d87a6c1a3616cd0406834d415192ee38f5c8296419a217cd0f3a858143d1a34711671c576c1296171b0f4d8948251c7164905838561c104e08d70b148b00410d2171518b185ba44f7a0a9d0b4e8277c2f9a0a2311314c58e3b661e3104f4857ec3fba0c7b0af98a98e3e4e15e50eea4898e14921649056882f442dd209ef050288a8468e20ac90aed8776c12960d4b04b5834ec3e56166b195187eec2e4e0d170eea832f416ca1f850fce85aa4104a1595066c857e26547) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd91ea082c545b021fbb0f8385d1c3d8e17270b14877542fe23b510be88e1f27f5f1649058e82a74167a163d049e87ebc455e32af045285cbc17b20b151b578905c2b760b07108b858a26d5f1649040485fc459222afc9957cef9c102522af95178dcbc5e5e17890f0387eec2e4e3b770b97827944aed2f2f84048acba6e5f08a50b9782794551d2b2f86008ef9c18262a4f0b9782794162a1dd5069388484164e0bbb0b438258c3f521f5105d74a8be3d6216710b978229470ed2c2f9a6789b3c53ae302f1bfb88f3a605f16490b648a2ec468637cf86008212418920809053887d02479f0c011c0887eec2f761e0704248312410121f4104b885cbc114a300e9367c57b4659e37f71f7b4cb3e2c9216c9145d88d0c6a9d34cf8b24876cc711e16c910a7857b45176354f05038781c2b761fbb046b85c9c66c22c0113274d53e180208490624829c46eee1f4090a7cd9dc689e172f04528a93a4c9f17a90bae8d782549f1d930b59828ec1a9616eb150a4d13e2ce209e5154782c543baa0d27059385c9c2b760bbb0fdd826ec168e0ac7063385a1c12ce1e07062482c743f5e3be7060987e8c12c60baf05ae8beda551f0b150eea85c9c3f761e071bc082a74536d388f9bfb8fbdc441e2d0f0fdd85eec3c0e390f060087d0412e20c49054e8abf25a1f164904fd87c1c6855390f8b24820243ba21e310b7d856ec160e1587046b858a4112a31629107c59242e5e08a51dbb8ae9c701f0d27043489042601f38110fdd8781c5fef277706244dfde2c922c01046b87b5c2b76167b05038321c2c520869184b857b47d2d31f78eea857942be53ef78600826f42bda38110fdd85eec3c0e17a7064b82124189237770fa083484183a15af06468afec5579377786048da5a4eef1eb11c3b4edde3b2616b3051d8352c2dd6098505b2895de162a1dd49cbbc7a4c7bae20770b59485de1a363e778ba582f6c102536779600899de11ae0ad70f6b856ec3f76167b0b7d85eec190e36b69c3bc764c50ef16b30ec2881de14760d4b0b754bede180225b70fd485e243ea208d10fa0856e43cc235b7863082fe24b6f16490f548bc1a536f08a50b97859c455fa08090bc44dade180216490f18824c43ba20bd118a14f2de1a5e26970ee68e4dc580208d7056b856ec3f7616fb050385eec53ae0849062488cde18021e3104988318414421f409c9bc592473ae08690b0a8a75c632e094b05758df5c2c523811058385c1c3f7615bb05dd8781c2df60cfb04248ff5e180238910f184df5e66861eb10b3885cbc114a1d930ec24f75e114a1e930472826124baf094b18cb4e75e43ae29d7854e8c75e2f9a15ae90ebc29247aae2f570564878a470221fbb0f03831243d6228d70b398828461ae096a946bc34ec61af094b05758de047b2d2f57849582cac1a960ccb0ab5822ec46af20a10b394f55e176621570b978a55c2ce2334294abce0443f76378090abc2924114a1e9304728261415d616eb04a58352c3c5609eb0fed828ec159216b30f99878a470221fbb0f038212411e22397040a82b12472f0bed04e94f65e2e5e08a50fb287a124b2f175104984e65e2bf634bd0b5e4c65e12d609d11b404fa5e10921ff11b4bc2fb43f5d269784098576c3bb6094b06a5825ac1a76166b0b7c85a543c2a207a984bcb00411ae0ad70add87eec140e17bb118b8945c574d2317858e82a74113a0b3d16334945e18020849062482fc47b01211784de876cc5fce0bd90bf88905c2b7608270b2b8789415161ec306194905e140e0a47069385e243e720c450eea4bf9e17b23de69bf3c764c2eca15849df3c2f6c5ece174b0fa98bc8a7bcf3d67157e87eec2e8e1ec70b9385fe446ce1dd49f73cba843ef92ee78600826f42f76157b0f238325c3e820bf10be88f59c2fb21d610b5c87ce413860b830f014bd9e2bb60bdb04a585d2c1a76163b10ba48d9e3dca15b89eb3c2fc42fb217d104f4820142f0e0c7b04e34859e180217bb0f2387d04107216b89d33c76cc2e4e0d170eea8782c19792c6785c58292c2eaa08d50b6a8275418960d3d0f1e8e29a6f4f1e7513fd49e9e3e421f409dd3c2f642ff12ba78400829243d7a1f19054c82fdc115e172f04528764c2d660c3b051d8252c1a961e2b0b7582b2410e21d849e53c30ec59a2163a9a53c5c942da60ab29c53c30042c921db31d238c09c118225270af98235c2b7616fb0503878c412621f691a7d4949e137a1db30ad182e8c3eee164f0ab782d7c3c7e17ff0ebf856fc1446160512138dff418fd242784a887d3440f209309813c26f4738e1ffd040182a8c3eee1e3f0ebf856fc5b0e0a23056882f446a261fee9ce3c30042c9209bd0ed9857cc489a08d7056b856ec3f7616fb0efd8281c3b4e08570bdd878c415a215d10fb482f442f121f7116a387d042d3215990f7e8254c3c892d478600826f417aa0a350b1a876dc127e09ef04ef85f7c5ad635129d23c26f43b660c0305018284c19e616f705a787dbc19be173f05ff82bf42efe0bbf05118ba1c5b0e0ad105e88d44c183d2d878600878c42df615bb04dd8561c3e820bf104f44ba1e118216050f718dc1c6ffa167f04a8824c42df61efb0add82eec18ce09670acb87d8c5e0f168d0fa64dc1e55f61e510b7d87bec2b760bbb0ac382d1c198e240705e885fc413d131078b248e0443f761e070424833a411d22a07855e877542e2e167b04534b01e3e4e0c7b0afd4901e3b72165905bc4a01e149a17209803c26f4191a2bfb04c18780a6ff70ce9055e49fee101a2bf1068d4afee137a0b0d0561832327bf71e3b0b594b7ee17da0abe9afdcf464646125fb8b24826ec2f7615bb0fdd8281c3c2e1f0706248ccec2d792afb8f28824c265f70c4914488cd8279f70c3915c185ae269f70a210bc4493ee2c421f389c7dc5924137617bb0add87eec2df61f070498835442c512b7b8b24876cc2f7621150fdd82f743e0e0ad719b08800c2c51217b852482194109609549b3dc332c1275267b8ed385e9c3f4e15bb0fdd831ec3e2e08d7068b85d5c7475) (ReplayFast.packedGroup 6 0x98904b487d141a2953e18be685c442b5d43e18524829ac2cd6094b06a5877ac10561feb051d8262412aa6ce1055952786c9c21df33e708e0444bc21fbb0bdd8798cb5c20bcd05d785f342b5e171135e056b86e9c20c1305ed85d2c2c7616b305f988732f9c31dcd3a709c482d9c30cc504b483452e9c3080b0bf988192c9c30a490b2498d8416ca4b610ee69f98412961e2b058a877541a4e15bb0583858a410d23544b3b0c292454aa098905648a1ec4ca94b61a01082ebc179a5a20b1b0d0e84e2c23bb10f158252c2bb60813058a877343baa4021161982ebc2e223b9eb8b0d2484bcc151618b85985861566416196c88204afcc315db0409579861492402105d799e84f8c2094b0fe585fac1876098904aa82acc12d20cc50b8598002f8c30a490b24878ac1a761673058a877541a4e08a70add859ec160e17170b1482af410d217dd056487ebc3b621f5312b282acacf430b612f1087f3461fe2c330ba58775410361fe504aa50e862c9209bd0ed987b8c1aaa49211c0887eec3b8e0a272d908eec4b142094b069d859cc1a16283f0b9787b942bca15f3046b8335c2dae1ed70add82eec18f6167b0f0b85b1c2f2e1f47064382af42b7216290b7487fe417f215c30571562863f9617eb061d8255415660b532b9082d849e42088531e053c862bca25e125e055c8614922a5504c4825a415915b218b24878ac1656094b0665830ec11760ab30b3982d4c3ea61faf05ec830943c4a088504848d74c2c5149218ee694482e2431e6310e65448698820a2d05d7504863f962fa50ac45788670221fbb0bdd9df0480420baf262082b94b4430a490b248258c2eca0ce5060985cbc2bb60bdb04a585d2c3c560d3b0b1d82b242ce60ab3043487d4c162a16291ae987eba804316491b88858a4112a311115035df0616ca5e810af28978498820baf35e0db60418014bc18535829e42f220930b1e0c2f64184943c186978957c776256c105b295d048382172f0af289784439a1e6331a08252c2bb634c12b005070672ee63411b7a8252c2b620aeb0f4255b06e5820a2d05d79f5043baa08130ff291d02e5830a490b249ed04175e37110b14821a462220ac9055e833942e2e21cd0b3d8798c114e63410eea8252c3fca17eb04aa57d0647fe74412ca0834bcae830a2d3da082eba8e832d090b7c5ed069882096305728304c2bb6094b31a0c25ac1a762356bea0c29242c920d270add82c1c2c52086905648339498815941858a830042c920a2d05d79f1042b760b070b1482f44d8821dd5059387c9c17760c7b05bd857ecbd0208313e00930042c420cd0be20c349c3baa6c4185b29310612c621ccba20c30042c927181168787eec2f761e4733c0822542c520b070add85bec3c6209310ee8877e449f61f40b3c0c3004bd026f010af282d94439a1e6304b182ebcab0215bb0b7d9b6063c6209310ee88ecf2ab031db3046b857cc1a1659818b399a6061a7649819ab28204ae3030d2f159e8957c77626e812f40ca0fc2e5d6e818b2494404de021fe52c40821a42c520b070add85bec3c620931056885e4415f2096b0ab58252c1a960a6b0aed82cec750231a0ac40c292415923eff06728873412aa3fb90f318c8542fd56f01860085924137a1dd512268349c2e4e1f270add87eec18f609bb058387c5c3c8e15fb0b14878c4126215d10fa085884144235510f5c85d142b061e02a880c292416ca21cd0f318dbd43c923eff1fdc8ec22ac0309310bc8829e414d6166b04a58352c1a761ddb1bf158806567a0d2ea100cb94412a97c018f7282964162a4c018eea85c9c3f761e4705ec87ce2f00315830f225600614920c3b12b28252c2b6238bab000c59cc1a760b3b04a58352c2fd60beb068a8255267ff2f7f04de48ffe2c921dcd1cbf834bc567a277f0b14821a42f9a3eff8524856bc1a3a1faf101f82b2419ca208b187f85d2c3cd6173b053c832a47a1530ff84e587eac12721ee097bfc791c192e26bc93bfc2c1c2b7616fb19bfc78c412620ad10bc885f345bbe15ae9cbfc30042c922d0f0fdd85eec192e393f183f858a4160e15bb0b7d878c412621dd10fa082f3412a20bae983fc30042c9209bd0ed9821a4112a0bd1161f878c42df61efb0afd856ec17760c7b0ac382d1c158e0c67046b8259c2fce0b170adc82fe43ff215c30f01894fc574e31630af2833a43cc215f3065e87d041a160cdd0fda825445ece168d05f187e8c2e99253f8f8e8c75a727f1649151f85bec2b760b070b14821a4587e1ee515d34a8fe18021e31157d877443e812c3f844a82f443baa2c070f184a0fe3b261fb1143b480fe3c560b2b04a58332c187608bb15efc5acc15661693106f4f77e3b1615f296efc34743f5e32df105082be42d2a0a790535859ac12960d4b069d828ec42e932df84b5855ac12960d4b0535830ec16763a8105598837e3ea616729fafcd97c1a2237f70b0288d7c3b9a0b051bcf48d7e160a3d5f9e5b8e23c7f5e201e92afc78ac5eae094b18afc576c18760c1305f985aca6cbf279f04ea8b00411ae0ad70add87eec140e17bb102f8e17e1802161105f087d0240bf37cf059e858146f3f2c2f1e5b49e7e160a3d9e9dcfc7f342b5d2b9f84a58798c2bb60c129ecfc867c1a5e0a0506888f2da733f0ad714cfc800c66c1319f9f4f85922433f0d11114f4fa7e137617bb0add87eec1a4e3361194fc5ea43ba9229f984f8e27c2c0a3faf16174927e2d0e1fa89c4fc77342c0a2c2e984fce87c2c921db3058a87754135217a905f28779418920a070f03856ec3f760b4705638235c1a2e15b90af9822f413163ba69d0fc349c2e4e15bb0fdd826ec3c0e37ce9a0fc59243b6617a905f28ab4c1179201f8b24885bc7dde172f1af782124140e15bb0583858a410d22ba69af7c59242fe216290583856ec140e2ff69f77c30042c9228ef040485fc42c520b070f83856ec3f760a070bdd8f604189128ef8b24876cc10920a070f03856ec3f760b070ac38235c2e4e1629044a877542bca15f30fee82f4413d1216f8b24822942e5e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e48b714c7af4137a1db30fad834ec3efa16730f21886a453520d0b040987e8c179a17cf201487eec2f760c9735e08780c2df61efb04da856ec17760c67046b8259c55f1402984fd8b43cbf930b5104985bf263d7a5bc916388252c3eb61f7d10d48d1c2b793159318445af265ee253c8a5e4c598ce793085d060554f263c725dc8b1e4c5dac2dd6081b3e645772610020a492d648220415221691050083404146e2b3d376498724a393094b37c45872612d60d3b0b398785413f16ec98f4985acc2c761e3b0ba587d2c17b67f88ad64d6324d5931e930b59858ec2e960bdb0f3182f8af9930a491dd882554102a16152a64c7c14159215b10ac25e3263cb21e02ac64dbfc484124a4938a49b92414921ebd061d858ec1296174b0f15825ac3eb60d3b0b5d8206c17b61f7d0b398204c17c61e150ba98222c199a15dd0bb28b5942bf20ac904aa87ee42db2092911005c5262b2616b330a4c58ec2e960bdb15c4579269c926e498ec985aca9c930c3b0b1d8252c2e961e2b069d8206c77627e08a524c200414921ebd0f9885804160215f71296994242f2a490923c482a0cdf12094b0fad95e243efa1e3b10d487d2cff1334710ae587b82df1316cb0aed8d1c43dc157898fad834ec97e1478984008292416621f310ac252e262d6620770ac254e262bf61e30b1c4c56a4732e0930bec4c20043d7a1f19044c8326415321e3705fb859f46f3d59898b1d85d2c1556081b25445462618021eb90b5c858844e015e8985d98ea0414d6166b04a58352c14760ab304598208ca2114a89852487ffc18ca0b490fa485fa442f55c898524829943e094c898ee7834446f355489852487ffc3e520ac90632885ec3e1217e8b844c292418d22da8b044c7ffc3b1a165cbf84c7af4ee12094b0fad8dc0aee131fff0b6585eac3f360d5b0aed824e410261ee10ffa87f3447f14309858b82af2fa136bc10f7d89a4417760b5d05a88927aca130801052482cc42e621688b484c2f34131d49098bca822243d0951098f5e87d6c1a7659f0bf04c59cc3c2a41f0b704c20043d7a1f7d046d8352c3b5609d90eec82a8452594a0984008292416621f310f425082615d616eb04a58352c3eb60d3b051d92fc2c8131593143b510262b4a160ebc04c5694116d58098f5e834ec2e76094b0ba5830ec19b616b33f7882acadfe3176b0475833ac1296174b0fa5830ec2e760adb25f8da7c42ce573f185f982f8aa7e31db3046b85f5c7bbd7df195bd85f7442296df18f5e834ac1656174b06658336c117659f19de887df2d3e31ebd0b5982acc2b2661f18ba987df283e3176504aa5fbc62b260ad30fbe5bbc610021ebd0b8c8226419320a990f1b82fdc3d5e096f0f0085c043f7a167d3ce8878a43d4a7c312a785d3c62eba090aaa78d7a0413ca16050600929c4b4e20d2f36b8859cca9220d3b045d82d8412960ccb0bf5830ec16560ab31dd882d4c12aa1fe50eea9300417b20d27052c82564f4616d718524876cc1a160b150eea8349c164e15bb05dd826ec104e08d70aeb857cc2eba533104a5878ac77620ac9048a82f64840250b0ad38cbd5c776236f4a538c5e542d2a4d3106859cec4d762094b0aed82f8c10260b1504b1877341a5e3ccd05d782d8416ba1db32bd894cc42be608d70add85bec3c2e5bb0abd8c575c17761efb048b96ec666fe16bcb5d8c2c54c6820d2eb9d8c2924137a1db30eea8349c164e08a70add82eec2cf609bb05a382b1c104e1f17046b8575c2e2e15f30bae94cc412961e2b045598d0415920d2f05ec942c42c76174b05ed82ee42b720bf90bfc82b4417c608130fd18773412160cbd052982b743c0617690f61823c43c4950b1860085acc15660c9305a987d4c12161e250fd787e8c11e20d0919e487d0416c20959260054cc62bb60c3b0b598324c12166d318fd182f8a9a630c010b39952441a760b3b05b08252c1a960c3b0ab582acc17720b530b7c834bc162a0bd926008775412b20d273d18c56ec13760b4705638209c3e8215b91adb87892f8630bb30ef98e5dc2e5e09e5057282924137a1db30b029534412961e2b0ef58eec4159245d104aa87f942c2a1dd506978349c17b215bb05a382b1c3e2e08d70af99d74414b20d590adc8780c19c617f8bae8d300416c26fe11ac851746b9a21feabce8c581493a159d19ad083002d3a30d270eea527463d4a41d0b8e8c7a142b620ac8b0e8c56942e5d41d1852491e441a5e2b3d05b097d04c9a242d10b4a85b94101617f31a9c85acc159225d7061d50b466b220a3b2e68c352c2cd63fbaa668c57cc152a1dd4aa68c29ac7f7564d18600826f45eae63411dd88252c3f9617eb0aed830ec2d660ab3064982d4c87821dcd1c0887eec2f761e4705138325cbca2095520e08dbd43fca172f0ed885a2411e21e25041c830e43e821e0304ac8cffc3d7215af0ec187f344f4a0baeaf28c2d942d2a7c510b3982cec2e760d4b0ba5855ac6d020ad1187f878c43f9a269105d75f1462c920d0b105087d4c3ad60be30fd785d2c3f467f910eea85c542c5230f905d787f3461fd7f918b248349c114e15bb0b3d82c1c2e2e3f5ca3c8c30042c920cf924f097d0416c268112a489d24416ca5a91055982d4c3ea61faf058a83474123a1dd50693856ec160e08270f5385d9c2dce16290696824242fba1e2504f6821842c7215f4ad48c29242c920c3b12b28252c2e521e2b058a82b24701e1dd4a648c90441a4d7491b78898842a9231673069d82cec1176094b06a58332c3f960c3b0af582cac15663bb133b05bc46fa22094b0ee5829ac2fd60c3b055985c2c2e2209550ad782fa43f9a0a51053c5f44614921e2b1dd8904441476163b12b28352c2e96166b040d82554122a0ac90594829e2822316b3055985c2c3ea609550fd78206c476a0d1d0ba5856bc1856158904c4832b45d916211ac088eec4fcc2094b069d859cca2c2541184aa8306c3e9617db04095604693021e2ab408c2ecca7c274e118af8252c3c563bb121f08feeadfc30a490b1d824ec2e960ccb040d858ac12aa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d95055283294114a16e10f658352c1356166b3c02550163d7a48052c029d2e2f00b0c59053c56016f5721f351bb252016b6f20c130aed82f6c1296174b0f4d8272c2c765bf939fc82acc16161eccbdfcdd2e43d795bf98552832942dc14bf98b31859cae7f340b9325c54fe610021ebd295c8c88410261e0d0b068576c2aea094b0ac087d6c196a1f7cb4fcc7af489f216a30f518268c2fc6084b0aed8776c17b6094b06a585d2c3c96166b068d98be43c1a160d3d3c82002c5f308013a7c85a842b020cc10b60879e2e9f30801040687b04c67144f98425969e4aaf240f92dbc523e6114a1e63229c543e619421ec10ac0503e610020975295c8204c101a15db0f608252cc672171b1a9056de63d7a081318dd8576ae6f30c0129f88762c2b761fd70b7d82eec12621dbb1d9e555e6f572797922bcd4ae42c1979798400985e42eea52b919108e36c3c196179840087af43efa1f5b0b6d8252c1996091b046587834f4f308b5148d569e6af720c130aed8776c17b6094b06a585d2c2e361f5b0f6d8346ce7726479a83c820341a6a08b5054698ce290f316730b4985ccaa0f308010f5e85fd42d4215810b6092ee413261e82abdcc792c1696094b0ba58576c5f760c12a5dcc25d43ef973b9840087af410960c131b5e8dd942bb61ddb05ed8252c1a96174b0f2587d6c2cd6163b20dc87df4c3730cb5148d506e610021ebd0bba8350c2b020ab30ee087f043b2a1578bd5cc7af43e0652b90f0652ae6a57272b984ba85832a573091b068d8252c2e960d3b05ed8df0299730c630bf15d2e63efa49810fad592e63d7a167318af8252c3eb651090fbe85acc5b223cc0a05cc7af41a76173b04a585d2c2bb60c3b066d88a2418257b39866085b042af16b3993208a2441091733985318e3b2a673166b0abc58ce6100208130aed8252c3c961e9b0ac0822842d9965398bb482b228a7321a904095e4e62e4a0ab2ac9cc26f43b660b130f8987eb2a27309bd0f01823646aa17e398600877ec148e27410fb85d8e618721e02ab1cc30042f761e0704248312417e224c0a51cdd0e42bbd72399b6087ae2a4733b410624588e62c921ea905d4831242d7a3b610f035d0e61a6a5838aa1cc76cc3ce6175d12595e0e63ed21628ac1cc79d4807168398b2487aa4c71170398ed9899dc79c25958a01cdf7646f4d7fd98add85bec466d6fd98b248cd0c109209a9119b91f663b6615fb12f0831ec3c162290b9ecc20046f4e2453045a8a302fbb33b5b04065776613760b071d00537663c060a390fa0557662cf209790ecc85e44b3b31eb91292824c293b31e1d0ff687f3aa3b3080104b1834d451360c130aed8776c17b6094b06a585d2c10d6166b04e58346ceab2080d0b6085a842dc17cd98bea87f5410196cd98f5e8258c439a0c1305418ae442bb578d9b86c829fc10fe2f6704095c3661a6a09632bac9ad64182637430abf5bd6614be085f04258c30aaeb31ebd0b098784c1966084b1fd25ad6610962f6706095cd6610021ebd0f8c83264175e17cd04258288c988175598400829242af216790648826e2b2b32c3f0eea8bb6c3e4e1dd1063d94e2282b31e17142097aa2bcb30a173b2c82eec3b757659860b8285c2b760bbb0b7d85c1c6d6d6a5999a08b0ccc2321fbb0bdd8791c3ece0ae7064b859243b666319314c857cc192a1dd52dcc9de64122e0b1705dd831ec3c4e15fb0bf2876a4126177998b2485af4157a17a90fee94c62b7330c010b24826f43b6637d304f2858a44bc20b070b838d74c126215bb05dd82cb43af60be70f0b85b1c2d7a0abd04c59da6419ba6bc10f4c826642ff176998600826f43cba0cd10fc0828843c42162104368794c5d7962998600876ccfe3228db2f5485af43c166d290bae87754160e15bb0ebd85bec3c6209310efc893ec19a17f198b24835742d7a1e17058b856ec18f60b070afd878c412620bd116445cc661aa61eb2a98cd98642c516319aa8c8a36cbd522a3f0b5e85bec61826d28aa8cc76cc2be60c950eea877944bc228db151f5c4663f761e47146d5846611ae1ed70add859ec2df61e1706438c902ac3315f104e259866160e17e50add8589ab4335c190f5e5a86611a60af1045985a24150a16c4a10cc7af4d3e25c1986118208c3ef94c19b284857dae8330a4904aa920642ce60a15048a87c14e3a148198f498f75c116608c50f8250066148e28dabff4daf24d59263e8b7f4c798c12f216790bcc99fa644c20a50a3f4c20043f620b850ad685b042d6973e98ba882d442fc963e98ed99bfc4841270a923549e2a4d3d20bcd0be6857ccd2d20d0b190a5a7a6149278a905e685f34d2d2094b0f15834ecaf121673051d858ec3c76093b06a585d2c3e960ccb042d82d6c10360bdb0ae5858ac17c61fa321b49ada4126e1db706a4828dc18ee60892014835743f7617bb35e085bec3df615bb05dd8319c12ce168d06a6824d473216b69bc948eec42eca09550ec998ca286d30801052482cc42e621f310b0082c042bee65090f44989a4921169698400829242d961fcb053585fac187616b305598564c2eca4269243482cc42e6216010580857dc94121e893134c2e643dc1426984008292419221691049b876dc3f6e0c77053c900a43b321fbb19ff521a614921ebd3c94956a42ce60b3b0b9d87cec1176580906a585d2c3e960ccb04cd8336c11360b2b0fbe82a3477620d4304aa9800416d21d690ae6556a6d3e2170b066d825542e960d2b1dd8526a61002256504c4960041762231abf54c2eec2bad5ea98f0b82c5c2b760c7b0583857ec6d6d46a98b248235c15ae1ed70add87eec2cf616fb0bdd8321c3c62093105e8858a416a268a905e69e2a6930241612bc45a2a62f5e1ddf1b5b5c2a6159e173706079bca281531eb50f2e83532be531e170b5e5bca63b2616b3061d858ec1296174b0f15834ec10363bb10b39907c4c6530a490b4a82854122a54c8b694c59243b66175d0f058b0fc2c51452985f29d3c2f2531dcf066782b3cdf920bcf2f148252caf1261493714578a61876) (ReplayFast.packedGroup 6 0x162906969acd62fba0aeca59ac79c41aa57335a3ea994d4c60a15bf3dfc8334c3afe0a0904249c5143c0d653584008300414921ebd0baa9efe416860cd30ba98204c3afe16730aed8776c1412094b06a5821243c56096b04d5859ac15760a070add826ec2b8e08270f1282894110a0c8505728798cd6b21e9504998329417b208390ff787d042bf208c10ac0831642da21579113082b228fab0a9d058e856fc9f2a1d7ea5ead2e542eaa08d53c2a859243b66322138ea87674173a5d153dfc8334c3cfe0a0904249b61415d971d58600826f43ffe46d50f4c856643cde2c01066b82eec184e0c24a36ad855489aa2c01356ac235c15ae1ed70add87eec2cf60a0706439b356189264d504245d3564a2e16710b1459356a2aa1648a26ac7af4e9720c0104de876cc3ffe1e43066985d4c12fe16730504877cc10920a070b03856ec177609bb0ae38209c2ece16e70f8b8235c2f8e0a250f128780c2be60885064582bb43dda0d2d0ab08794c3ae2255aa8aad2c94628161558f5e9efe41a860cd30ba98204ca57216730aed8776c12960d4b0b8d87d6c3db64c55054e82c74157e16770f31969e298ab1fff0ebb825fc2e3a6b150f5f5e156137a1db30fff8224c2dee1dff2bca82a74163a0bbf0bbf93e56b4f21f531b4c55e56f7f20cd30bbf82824b72b08491a3e82892972b1ebd04de876cc3ffe7495044982bcc2dee1dff364a9d2e4149216490f5e82d0c102615db04a5878ac12d60cd30bbf8282410920a070add82c1c104e0a250ff285c54162a1629060f878a42bf2429584e882b22f92b0a590f7287912d92b0a9d318282efae92b59150fff8c884e62a1d770f5e87ffcf7f20d4306698204ca572097f0aed8776c2e3a094b06a587afc2e361f5b0f6d9ac562c1a40f9323c5cc563d7a0a9d058e98c14ca2a0abeae8ac7af43ffe1f7f058e879fcca2b1f5306699d2942ce559158b24876cc3ffe4a150ace8767414de1f7f045e8345c3f761e070424828246f021e7f0f8f82294f6894a158600826f4ffca1e990acc9b052f82b0ac9060a8fe02d82b601505049e05410dd54158af98235c2b764018bc0aded14114a1f2f146d9c0565b0209e51d2d580561092347d0b125ff96137a1fff2cb2875dc64424de504248281c120e15bb063d826ec3e2e09472ef29efe43c8663a4aef2c7ffc8bca1ebea6f2c7ffc1412097f06699efe28bcb080106008592410920a070b038781c2b760bbb0fdd826ec160e15c7041387c5c11ae1e7b0b939fd942c527bf931529f3942b020a7113d35f39610020c010f5e826f43c860d4331528780ca572080d0ac0824d43e4235430fa082d642e417f658f5e876cc2e2a0a250eea822142bca15f30685859cc3cc60c130aed8776c17b6094b06a585d2c2e361f5b0f6d8346c3efa0d43323c85832b2cb1ebd37329d2e292cb1fbb0b9382b5c7e0561658ed9879cc46b57e658f72829642c896e658f219d9929ccb0b590fa05d996c60a09bd066985d4c2ce61df33ad295e94c4ca47a5042458996180216492232820242fe21f410490829c4592233fea232c76cc137617bb0add87eec1a4e1f07056b857cc2c9217f10f8a858a413521dd4abd2c26f4189247a585038241c2b760c7b04dd87c5c128e63a58f01830043e461eb90b5c82d644e0175a58600876cc157e0a0904248281c2b7608270f5385b9c11ae15f305ee87c543dda1e250ab0857d2ad4b1fbb0bdd88cda8d4b36c10b5c5ea963b661727068b82b5c3baa34e1045e58a9610021ebd06a194ae4101a1ec10b065d2963efa2b9f0fad592961892732504245e2966d8209b2ac52c318417e216290f54820c2a14b09bd05038341c2b76167b0f8b87d5cb709772584de826ec14f615bb0b3d8355c152e5b84a592c5fc4b849732586008592418124224a192c562c18797d258b24876cc189208490ab8829c42c5208e9067487754117a49258f0583372e24b1f750ab6544962c5a3340b092c30b44b2d412585ab99e143c4609b2b712c30042c9208d7056b87b5c2b761fbb0b3d8281c2f760c87062482124844b1f410ff89709614e21628b612c30041aae17570fab856ec18f6167b04dd87c5c128e0d070fa09c8e412420c48bfe2c292411ca3f810bc982314182a1585043882b22f78b0801052487ffc16621731045885fdc2f1e084f0b2782d3c2c020b010ba4906142d1e76c52e6282494f7f2081305ed85d2c2c7616a50b07914e43d2616b2bb62c3474153a1d8f0afb82a94f7f245393da28ef9c15660c13051d8da44c7095cc5b5a28b00411ae0ad70add87eec140e5f45042494314f7f240c530b054316114a37810b075031619a60a090ec757d162bee0aa520b082accf7f217532bc28204af68b0cd30fa99cfe2d68b1ebd04098576c17b6094b0ba587a6c2cb6175b0fad834ec2d76163b0fbe9d114c28a15f7055282acae28b162d28a2c7eec4c8161458b16921e4176646450ec7914e43d2a088b056e8def28c8b0c0105b6875b42cea0add055e897041a2e0c490fdd85e9c62820d2105865d1163d7a1fff06a193e142c5a17530669859cc3bba1df304e682b443c623343341c897829f0b15f70ba995e16154a2f66b3c2c26f4192e0b572dc2c780c136615830f595ce162b761f16a9c2c59ccc70b1ff305f987ab2fb0b15c50f4a87b12db0b16e726c2c56ec140d758584de9c8e46d820a430ad95e6162e460d59063d8251c3d7171859db0822f2a30b1e950aca93062830b72853dfc93a14f60a4538a742c2a94194a52b9040982f6c2e9609cb04ba85b842c1972858f5e8304c2bb60bdb04a585d2c3eb609cb0fbe95c14154a0ca50b70825d46d7968858685859ca910b1f3505318304c6eca0bdb0b7085d2c13956f05ab829efe4ee0b41611ba855c168a720bb335ac9ec1617e61ff30b59828ec1a96085b0f5658c1610020a490f5e9a7e419220a910b4887a442eee0a0106808212ca80a15bd23028304c3bb60bdb06a585d2c2cd6163b33028765412f166059ac8914e28c0b4ab93902914e417e64a05a0b085acae40b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbbb063d8339c2bae09472c0e8780c19860bc30b5c5fc7618021db3050482124140e16070f038241c2b760bbb0fdd831ec137615c7046b85a1c108e17c705538339c2bae09fb04a387d04d23a15f2ac8ec58b4af69691d8fff92074deda0c010bae9d8743f521e7127b6859841061761d860085924137a1ea906a8930749eda1ef50ab08780cc02a088505298242c10861744a60ed6074a272165306368242c3c9a0874ac0eca34418a60c6ca40ec2bd42e5a4f6ca80ec7f645681601d8f5e8584c3c261f32aff6c292410ca0a65050f8764c2b0967ed840087af43faa083505665afb6137a28d10f868560c13064528a1f6c30742b5d7ded860e876fabbdb0c1d0bcf5b7b6183a09bea6f6c76cc3d160c010ed99b3b410920a070f03856ec3f7609bb0bb385b9c13f6172705b38345c3e821dd50ac582bb43dda0d2d0b3082bd4c5da095d045e58bb63dc608310f1882d443c596ced86008592418121f4104dd876ec2b760bbb0b7d8281c1a4e0cfb0624877543d520c9522b65bdb6183a1ebea7b6c3004137617670b7387d041a5a0c090b765adb63e2e0c97054b856ec3f76167b050387c1c14f664a4a6b6c30043e826c252c36595b6d8da712ca2b6c7f441061796d8b6e93ad2b2db1f41045e89a841375716d84dd829ec2b76167b05238355cc0d96e6d8524878ac1a7616bb0564859cc182a09dd04455a9b61802087b04a387d04147216b8a136c7eecf8db1e47064b9e6b2d8db406d0eea9d1b61a4e17270add87eec3e2e45acac36c26ec14f615bb0b3d8291cc0db0a973a96501b6180216493596829c42ce215a90f3887aa4875a1f17054b856ec2cf616fb0503829ecdb5943ada356966b43ba675acb6d6c7d0479220830bad6cdb0418025ead04d9516b63c8e79ad85ab9d4b2b35b09bd0f0187e4cfd5a38a1048596cb43bad7ead860097ab61aae1f570add859ec13760d07172051ab6ce5a0c0104de876cc3d1650ad047e9e6d43f7609fb04189a2b410920c610fa0826ec2b76085706ab9cc62d15b0d073496859ec3ead50ad860099e14a14a77250fdd821243e8209fb0630820c2ce5b1db30af982b5cb65b1fbb18a05acb618924b2d85038241c1a0e15bb063d859ec3e2e09470fab9d4b6137a36c13ac2826cc2d720bc30f015a4b63b661e8b3c525c4b610020c010f5e826f43b661fff2b0683124140e16070f038241c2b760bbb0fdd831ec13761f17046b85a1c2f8e15d704fd85c9c128e1dd5342687e543b2a08a53d6687bfc2bfe1d770427859bc12be0c3f044f87c542be651cd11ed927343b320d5904ac8780c3e821e43061c87c843efa16b9192a8298c1a460c130f5f8776ce7720d4b066094ce2939b1f390ee285912a39b09bd0fff87734dc1a0bcd0f5f87efcab1a1fa91b41898f4a3117acdabda877343d7a0ca5045294d343f52179130669a3342c261e130b99858ec145a174b053f82f6c49a568cd8f5e98934ae9a097d3c46583361492166505168217c12c60c131876825e2ae9b08010f5e98d342faa1fd5041a9d434fa1a15dea9a6cc00c3b65634d860087ea42f220a2d3b2698c14e29a1f410b16832fc12c608390f9c8766471d9714d8600826f43b021621372689af41a3d6e4d9f21877143e71764d8400826f42c020b013de28240ca3121e030691922142d1d624d840087af43e320899064c82a643c6e0bf70457825bc2cfa372f1e5b5a13610021ebd0fff96e343e320899064c82a643c6e0bf70457859bc12de176f0b3e8fd7ab71b1fff34c687bfc2bfe095f061f858148b1a0bcd0fdf9563416a21fa8aac6c76cc11ba2f02a2c6c76cc3e2a770d0af95a636af6a1dcd0b02820043d7a668d0bea87f54106a099f0b1f82cfcce19668db54695d6412c60a2d053f5aa36891a0a49043285994f91a0a2d042f5f23682c216b306498764c143e17450ecc93102891b488d3c46c293cc60a512504df522363d7a1db3278685d742be60d0b39fc856f4ace94f0dbd529dc363be677053bda59c363b66750d0aef98c342eba15f306858258cd6b1630d8fd485e44fa1b096306098213456ca1ddaba86c20b4aa1b1edf295c820328a1b1ebd0fad834ec2d762e690fbe5c4363d2615933bda584362d660ab30ac99d2d2bc1b15b50fa05b8363ffe1fcd2fe487efaac1b0a490f5e87ffc3d621671337a87bfc2bfe1d770427859bc12be0c3f044f822943b2616b3061d828ec2c76094b06a585d2c3c56176b04f585c6c3d361f5b0b758216c16b6081b05ed82b2493ea59f50fbe858142eca0a490f5e85614e1121f05060a82b4c12aa09c50534859a42e8631bcacfac5d943f320b84a4fac7ffcddea160506098e19479820c63126d5bbd63d7a1f7d0b02923e4182566f5840087af4eaea5d75045296dd499ea79750bea830d43b2616b310c8826b299eb1ebd0fff8584c12260d130bd985acc1476163b06a585d2c2dd6085b05ad82f6c2b0a09ad0f5682e542cba158d05c68304ab6eb1ebd0b518764c2d66163b0ba582f6cf8ea1de2aebac5a7c193e1e1f3cba5d5d610021ebd0f8c82a64545d7975be3a9a0e42c5a5e750fca82294143e160f31828347abceb46753b3a85814ee0976758b02959d6f78a74b530b0519d61492086505328287c3b264b88b93ad8c14157e0cbf1df38b042f8eb1dcd341c571d6149208130aed8252c3c560d3b0b5d82b24fd6a1672b43ac204c9d6a32150aed541d63e46263cb03ac22946f020d1ebfdac76cc1a2e0ad715b0822f2ef6b45393dfc55ed63b660a070f03897042b761fbb0ac58235c533d53b58b2485c9c114e1fbb0b3d8781c2e2e5238badac5924135217a9197d516d614ea0b0cbcdac781c14ae0b57062492cd43d6551b58ed985c9c15ae4cd0bf5ac2454bd6b15dd04455bad62f2673c8a75ac204c1116389b0aed59ad614921e6306098576c3bb6094b06a5878ac15760ac93e5ac317418155cb584dd82c1c4a2e1628ba5ac26f43b661fff05a982e94d3024bd50bfe8200c3de61f7704ff8c884e6695f358b2482124140e15bb058385d9c2dce) (ReplayFast.packedGroup 6 0x72a38f0194a8e2c921db30f8b8325c2b761fbb0f0b87c1c15ae3361055e9e28e16ba0d5d15b0858a2914721911f5e5c28e3cc60978a851c30047d7640a38ef0828443e815f239b188a0eade4709bd3591904942b66088d06468770c18861e02b591cb0ec13794b238f5e82acc2d660cd31b8150c8e10021761047085602da4709bd0ed98774c2ba61e030fc9857caf2470a490bcf85a3c3f6e0ac8b891cfa44fb09512385f6858743f9d41238600826f4187208392711d39943c05762384de825641ab24afca311d300c80461dcd1c0887eec2f761e07062482124a846164937ec87754620e4c90aa11c592411d246430b145e08e149215db0eed8252c1a961e2b0f9589a4a8047084b0b969b70abf8715db0eed8252c1a960d3b055d859cc2cc655dcade1c20043d7a17d50fea8267c2c7e550ca1e1c2c2c2ce57dc38b558306c95116dc3840087af4fa067cc30ebe82df42c261e13048982bdc3b7e7ded0b99830ec14761e3b04a58352c3e961e4b042d82c6c92860a7f069a826b4101a1e0d0b5082b042b017cc3840087af4db0650c30f8c8226419320a990f1b822bc12de167d21f68fd7aa18716052fa15830e3ea63d64a061c3284154209c4afa1c20043d7a52433d219c8f4f28617d50fea858fc3dbe0bdf04068ef9c12360b1b06098252c3e960d3b0f1d85acc15660bf3106f5e50e9c7a49433f215a50ef68a6160a4a1c28b470226b3919a189a44ad497e43b182826fc197e3be7393a8304c2cc677b4a321dff64160d7a43b921856ec140e0a0904245c90ea8861648a921c59242f3e5ded23c19e10c10920a070add9510e160e15873441858a2f0870c010b2487fc418121629058387c1c2b761fbb050385eec18921f410f58825c48ce94783ab9e8e044d67233430fdd87ac42f761e07233a88cdc680a7efcb6c1c59243f2a08a53f4197a0c143e37810fdd87c1c2e4e1fe71c08858a42e2a6482bf41c85bc8df95e83840087af4f50617d50fea87b7c183a27fabd41c592496061fbb0f8382e1c2e4e1fe71c08858a4d106723d318285c541a3e64838eea85794ff6a0a2d357e5a20e180209bd0ff885f7410925f350503856ec3d4e17670b73834b419da1dc33581859842be96b038b8a827a296071e07042490c0c1412723ca181d8c14c0e97d038400829242d021e810598822c411920a4f06a7858041602168f060e9780c3f2a0ca5244290612bc07160537825b80e2c92162d28928cd0cd6721fbb0bdd8781c466e6fd90b7d8c41c4821620384de8791c192e33ff280e9e3229807162d1c0887eec2f7617fb0f0385a9c2b4e17a7062482124fffa4bfca001c2fb477cd7ffd8600859242ae256390fa0858a412c20b070586856ec175a5f28a5fec30042c9255fd34fe87d043ee20bf10b148dc44188a33feaafeda7f4180209bd0fa082584efb969fd8600876041a422bfb0586828243be97efdae5a85922bdfb39bd064f98f743b262e38ab7ec598c181566fda192876ca8dfb1e3704578212cd2796afda492876ca95fb6a6d0f015cbf62c9216c90f148212ce9f97cfd84de8260c10861eb8a67ec7d14b91174fd8b24876ccf47a0b6504d48279417ca1da906248281c3c0e15bb0fdd8235c13f60d170af98342ca77a160535be8773412616b7daabe9f9f43ffe095f050f8d07c114a0a5f20b08764c17da16b2aabec7ffc2bfe169f3ada8d07c105a0b7f053f8258c114a0bed2bac5f9f6dcfa162d3ada5b9f63ffe1eff044f87ffcb4fa1fbf3d3ec30b412615a7d84b18304c2bb61ddb04a58352c1a760abb375a859cad8fb0801052487af47e4222a105648204c2c2a09d10aed85f6c12961f4b04b587a6c1a760c1b0afc859cc12aa1e930b3487ccc139a0b430b3682e8411e953bd8fff9a6f4683e1eff0aff859bc12be0c3f044f87afc2c0a66bd060e9eaf2d37b1fff315e87bfc2bfe166f04af830fc12fe089f0f5f858148d7a66bd8ee69b8328d7b1ded3d5ec7af4114a73f90ade9ad643cc677b4b15edd6d43b9a723d0b0282004149248bd279e8220419020cc9057b98c143f6d48bd840087af42faa099f0b1f82cfc17be58390f6f53cf6ce7a179f2b9ec28b4deb1673d8516974f4d67a73590ad75acf6fa7a69f904df8347c82c208a530865f4f6149e753cae9ec76fc2d3e08a53c6c5d4f610020a490598822c42c1e08a537825a4f610021ebd0f8c8226419320a9905fb825bc2cfa3cb6a71ec7ebc157e0a5f05bf8763cc6097a3db2b69b774fbba423d391ed88f4183a0abeb11ec7fb45bf5423d8b24960f42b520c4905038781c2b761fbb046b85c9cffb9583d8b1694ed42d7a1dd50f0b856ec11ae5fdcbfeec7754bfbb591d0624829c48fb977dd844682c343b060a74a3eec76cc62821f150fdd857cc2c2e0d1730b258f7617da157ea1eec2fb43b1d7ddd8fff82fb412fd6dddb5b692174141265dcaaeec7a4c181565dd8ed982124140e16070f038241c2b760bbb0fdd831ec2ece16e7060b85a1c19ce15d70b938345c128e1dd50ff292d74af6a1dcd2c6e933742be67f1d0bae9bd7299bb1db30f398562cf54a0aed04ae834b2b1bb1db305a987a2c2be61df30bae822f415ba4f5d37aec29c45ab54f5db2ce977b4dbda7ded058a9ad74140a6874b5aec30742bdd4b5d8fff87bfc2bfe1d7704278257cdeda7a5d2aae937b4fe39555d8ed9829c4d2ba1eed0ac5820f2d2bb09bd0ed9833d43c066e5d0ac582bb42e5a0d2cb72ec76cc2be6083d0576834b43eba581cbd2ec76cc3ffe0b530f45857cc3be67f9d05389e1743f5208dd0fdf82f34b8ea0b15050282fbaf0bb0c010b1085f143e71485d846b9b8942b760c09202ec281c10917f9d8600826f41412084905038581c2b760bbb04dd85d9c2dce0c17067387d0415ea083d0676834b43ce21f5d2c0e820cc3c05659d8bae9b274e33a08490b039faa48339719d86008302411da596ca0cec3004137a0a070b038241caf6a15bb05dd831ec105a09bb055387e9c3e820af535f68780c14ea0cc30f865b276137a1e7106248581c120e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1905d287af41a224513058e8212c81e61d8f069a87834101a16e10eba85b2c3d96094b06a587d6c10b660f2a805d5fccdce5600b840082cd42e6a3e3b24b987b64114215f8abf9dedcc2caa249b1910834ec1676173b13188252c1a96174b048d8576c13360cdb3af9c20043d7a4cb90fbe825d4101a17e30b9a8263492e608a134a9507ce2fb21dd120c985ae411860804bb79c29243bc615db04a5878ac11566538b579c59643ca208f8b979c2564650152f386008592412621e310ae8831842c521ea90bc4553ce3d7a15db0eed8252c1a960b9b0fad8216c125a60f39f5e87df281e752b90fca942cabee7164b0b4e9894ce8da509338b6971ccd1657b73869a8581412c63221295c8304c101a15db0eed8252c1a961f5b0f6d941e2aae70c012ac9826f28ae70cc306125e5ce19f251d8acb9c2c743cea165ea4b9c20042dc234bb0ac0585ce3dc67cfd0bb15f9ce2cb21e5105bc5b9ce2c0a79b2a739c91742df57673869a8783412360b1b04a587d2c3c961e2b051590ecaa4e716490ed98799412ca1dd4ae39c59243b66159d0ece855dc14de083f067f85bfc117a1e17068b856ec3f7609bb2ce89f1b2bf6709893dd9856229f67083111709f1b2af670ac30eb059ece17b26512a3d9c34449d257bb38400829242b620bb112d45cecec4a6716d2849962ca87674db304c45f6ce10020a4904f88e8a29b6708010524856243b6221db12d45e6ce10021ebd191096acc49360d3b0b9d8252c2e96091b066d878342c1a0b350b9a87df42eea1580ad59c20043d7a52b90f0685834166a17350ac085dd43efa1f5b04a58576c49a564b38bdd96742896752b932995e2ce1a6a1e0cac59dd1b4d1671fbb0ff38345cc16550b3b89987af2c1670c010b248e17caa6672fd04249f494874557338b06825d4a7f14733b599857dc154a6ea2b599c34448a260b1d39198763ac667160534fc50cce644226313699574ce82421e0cb699c20043c1a61b90b06554ce2d3a4b2cb299c20043d7a1e0d0b0682cd42e6a4a32b899c246c1a360b1b04a585d2c3e961f5b069d82f6c3c760ab3351985d4c97f21de2b519de44c3ef94a338aba948cae4670d3515a1548ce12ea20c0b119c200414921fff044083204150208910664820dc126e16b70edb825dc3aee1f770b7b85814d7a540338f7085622ffa709bd0ed987d342e9a0d5d25d18760c2be61e03064a8c242d7a70b193da98212ccba615ed318287edc153a0d1d051b859dc154a6942b2e9ddb4c17ea71d305d2828dc3c3a5f52b8e9d3b4c146e0b0505199ab5458026ed3b97e9008a9da71e1d31825db4ecda61fb6ab69db34c137966d384de9534c2daa09d516008235c15ae15bb0fdd8769c67fe24e53669d5d8c3e46164306465534e160a24e5289287eeceea65f5338a98cffcaec6170905528356492a55f5384929e0249ea7710d25025dd4e8ea60ba50b0e828da8ea7161d38a95ed4e16c2084b26a998d4c3c3a0d11051b58d4e1a220a3705529754ec4c675533dfc5354e2e221fb6baa9c7af4a57208130b0682f6c1a863f22b4a9c25d42d994953bff4822dae2a70a3728a9dcbf4980561538fdd85eecd4a57e53a851899eced462640a729c300415ae26770fdd828443bc224a4ad29d2e8c15796a5386008278410221f40a929d164c2c5162538bdd8e17cf8d97c53bef896742b8a73d3b2ce89c14a98a715b91dd35d14e14921f5b066d8252c2e9617eb06958eec44b697053a1368cd02a0a7162d04ef5814e14921f5b046d8336c12960d4b0ba585fac2bb6156b0695825547c6a1fe2a5c9c26542e165c74a9c9cdb04e4724393a09185ae2fb270a552c088eec2db271fb10ec25364e3f6209acbac9c258c3fc555938bec87f649c4545939ccf876caf327683919a15664e3dc61e470f4b8fb2ae327485d16005464e14f62d430f015064e137a1e47064b9e3243e714e93b97e95a4aed2708c10ac055a4e1802164905829188c580208d7056b87b5c2b761fbb0b3d85bec3bf60a070bdd8321c189208490b1491c4cb6261f690fb88288410615093858387c1c2b761fbb3b8957c4e698235652e8953c4e8e260c48bb89c291c1aae0c973a9651c4ee9aa1648bd89d0f74f7895b138b24958e43ce21628b989c7af42bba5eb504e88350c13995d13840087af411320c9931a05544e142a16c4b289c2c54104945138b029244af2271ebd0b5985c0c3bc549138f5e826f4dbc615f735319778c2eaa09d516009ef1411ae0cd7056b85b5c2b7a09030552902e4c97215bb05dd87eec18f6386505d98291c2d8e0c970fa38780c3c7209bd1aa887664c812160f052c9d88c2b7208c3069185b0c14c617f90b478304c6eca36e506078576c6cf2094b0ad587764fe115de3a8f19c78adbc769e305c58b00415ae485d0fdd8763ca18a6942b4f1d478c109671e385829ef12a3c709030f1c9098cb9c656e331719bc14154a4884ab71c3154493649a3069d85c24129616cb048d90b8cc5c7162d0b4750b8e3e6a16e10f065738e9ac678e30fdd8212cde0a50c52271c2a942bed78e38f838345c15ae3361055e87e749746098f063182ad42d5a1f9b18ad8216aaec70c0104de85eec3c8e17a7064b8780c57f60d23044685bd42f861f41059082ae29ac70b6124b185a3c3e2215f7042582a9470ca6ea2a4b1d198c70be17bb108a87eec3e0e0ad719b092e8c3e6a098f04258fd928cc715f725319498cd4c70c5524d15298e151208550f445498e7cee0c2ab131c2a94db4542638ee697e8c2bee54630b8885f342d1d54638be685a3c10960aa504de9ae8c3f7617a7064b8780c57f60935375157e8e2f9a168f0f888212cd7461fbb0bd3943148d466ea2b5d1c2c14a2494ba38b249e28c3b6553a385829cbf4928543a38b1482fc43e815da38b7a87d02db4738653d5c8dd92eb470bb30f318bd9c17c545a3867a82bd43c0617b50fa05268e3caa249b069d88294983141a3860085f843c221f40b751c264c914616b2bb51c7eec192e0b57379151a8e137a0935055a8afec131e) (ReplayFast.packedGroup 6 0xc3b049d8578c12960ccb31198792c3c56162b260c90eca83b716930b39834ec1296091b0be6974caadb73bf122ad59b6e2c921db3065e85f7417ba168d0b14857cc71660be51468831d2b9b7092f0667828bcb3a2499b04dd85eec2f9e15bb0fdd9ceac3cce15e70f0b87c1c14ce0ad704ce8b0042c0a475b20cd85b3a8eb715a50b24876cccf361f9d05ae835742c5215f328da8342c16ca3d0b069d8252c1876455b8be6939aaf2b716490ed987b8c124a1f9505528573c125e0ccf0467828bc3c5e59d124cd826ec3b7617bb0be7856ec17761fbb39d58799c2bce1e17061385e5c3fae1f07053382b5c133a2c0133cd828f416ba0d5d0b14857cc4cba09090fe9878943b160bd9061c85b8acf371649065e85f742d1a16290be694ae4716609350f0650e6e2f9a1e7522bc5766efb660988b6cdc5f34baa54d9b8b8c831bc2ade1f6f04679b12cc33659d0b4cdc5f34c465499b8f4687f34c4666d8ab0cddb22c2f75419b8be696f0c9ea55e9bb88685acadd3715ed0f0e927642c5e092f04178333cf8a55a9b8b8887e7ad5370c3b049d9600412960ccb0ef48792c2c5649a8b64dc5c443b5d4c9b8adc82fe2e9370a490f49823942cc60c0b052e9f052d13708670b3d8351ae1370c0137f5826f2c1370bcd063b5026ebc921e93047285acc18760a3b0b1d8252c1a96174b0f1598f22d63708010f5e87ffc3b2616b3051d858ec1a96174b042d82f6cd4360bd50bea830d4176e0c8f04d78767c3fbe0c3f0f1f85cfc2bbe09ad058c87f34160a1fb10f6f8573cb437171127f55a86e3ffe0b052bf58263c2b1e17af053b87efc3bbe167f063b85efc18be0c7f058c9806c16c20d110be787ec44ac9601baff593fac2f9a0cbeaff5c7a94ffd16feb8f4c8b1f29fd71709054e9e3aaafd7096305f159fae1a76239122865efaee5d65acaadf5c7ffc87d650eb391e82fb42c5a097ea1f5c7ffcdbd677ab04bf5b7ae8bd669eaa6f5c2afccbd60bceaaf5db8ac819565eb9dd897c8a8bd750eb391e87c44a24569eba8f5987acef560b8ea8f5ddeac3ced61eb9e539b9ac9cd6723d05f69448c10de17df0ebf879fc2efe165f068c82c14f1d572eb8b6a8b004668608493fec8235ab9d716490ed987c1c1a2e23c10ace876742e7978eb85d29aeaab1d7576b2f549af04cf5647d8a875d05849cd560eb8b4982b94e7917f6b8600826f4191a45a304465ddae2c9a16bcabb5daf04fa12683913485edae162a3ba6adb5c212cd6d74161373552dae1802164905038781c2b761fbb0583827ec12621e312ab5c2d4412a23a00a2b5d4514f2d70c010bdd8791c2f4e16b90446832342ac25e0cbf35cf29cdcd55e6b8b3087d02dcd7161d2735c5acc2d2609933bda599ae2c921db33635856743b3a426b225587cf42daa4baaa135c575415aa4bab0b9e5b1aea8d60ad5315588f02a8d709bd3e55986ac2daa0d230f919ca8a90d70d1905d282122a0d70a070483856ec18f609bb0f8b87e9cb45577ab85f69a50aaf574003040959eae16ba16bca3d5c5924157a0ce912fd5aeaefa565152a5d5d432c1a2d73ab856b94aaaa7570c0104de8769c3f4e08670add831ec2cf609bb0f8b8241c1a8e1f41042487984a0ea16b8a8d5d464c3e8161abac959b8ac580208d7056b856ec3f761da7064b948aa8d570b0d0ed385e9c2b761fbb046b94aae5802642ab155c2c1cea561f06be55db8acf6555cab869594cac45414cab8ed985abc14de0cef2a0a512ae2c921db30ace8767414de0cff0b7f85efc117a082d0f0b8345c2b761fbb04dd87c5ce655472b8efa82c32f6577d2b321594a8c3f76732b8bd3968aaa6573ed12d0c58cae2b9e0a2333255f4ae13aa2c01046b82b5cea5715bb0fdd8769c8a95452b85ee85f74a4a5592b841694a8cc8566e2b0fdd85e9ca455412b8f2e87ad42f595e2baa159b8ae2f7621150fdd87c1c15ae4ba319b05e8ae3b4a4f12ad15c26f4a856507529155c8ae63220954a915c3004137a0c8d0446826d42b6a4c2baed18780ae85773cb0aef550ae8c960c00b215c7c1c1a2e0ad72d298cd82d05757cb05b09df2c77621e2b04a58246c2e221edf050e83032ef970d110ae755f2e160a4bcb1dd8878ac129615db3ac952f2e8b9615ceb9e5c2c14a59615cf06889172c2bda0a9d058e87b7c17be0a23251c5172e180216492d6587b7cf59662532a999d1b4a1261fbb04248312413f61fe7068b9f494b14a4d6cbd65c288c95955acb8b169e64cdc054acba8a99bb4ae59749810f4d54b2eb9961edf050e9f32e14465bc2ae65c2fd42c5a084b055285874b2967f4b05ef83474fbe240cb3865ccd04a1971fbb3065c5e9c8a9540cba05183002fe97514b069d822ec12960ccb0b6587f2c195617eb064d8576c1656434b0f708588c49a5434b852485624131216f12a4482b2416521f8cb2a5c764c9b25454bab698cffaf2970a5d06055652e10ba16933b258fbf41559514b8b3987d4c2dba67ed04b68566c2e96095abb25c598c10ba178cb325c2a743dbd464b8ff0824443e815a4ba2c98e042d4974323069c82ce4100209890ac48568417821580b625c20043d7a1f1937785512e10021ebd382585f54133e1e0d0b0294ae2e0975b8b04579ee2ac0976f8b05528233cc49a3d5eb7c5cfd7cdde208cebbc5c3004137a6af320f987d02f717160517ad56e2e3ffe6d8b04278257c2c0a44b2b1c5c217417260c0abec5c7af412ea74b8b6c5c78e4a1161fa50f5b8243c161e0aaf0acf8797c16be0cdf058c82c142c0a4e8b0425885dcca654e8b85b0828cc10965a8b1318926043c955a8b8f6782e94991608a5050f9f22c163a6f58be45dbb4c6f026c8b932d8b0029917488b04a587a6c3eb67dc30fa582c6c2fb675f2a445c32ac2fd64a88a845c20041492500b069882cc42e621f310458830dc2fee0d0f044785e3c2c9e0b4f0b0082c0412927a0b0b849a98c16320b050b0287af48cc652b905b09ef142b7a0c63059a8304c2bb60bdb04a585d2c3eb6163b05529cfe48432440923995e82e2bee))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbbb0fdd826ec160e0bfb0f0387d042c521f7105f885e22f82f09bd33fd82d32d82f09bd05ae82d44cff638b2b20bc212cadb544178b5982acc9646169330615205e2f9a6304b80bc7b3c91160b1d04a58212c14be1f5b2cc492c8aefcf084b0f5e85f34ebce7e6104a58792c3eb66de70fbe9b4cc70ca0b1b21438dd92dbcf097510bb85832ebcf0ae10fb0833844c6251c90f255679e10966c4ab4f3c2c14dde149e7856e875b2e3cf0a332e4387b7c2d1e1f9f0b5f856fc177e1daf0f478277c10960b0539739ab9e197e4ae785e6943aae5cf172d3fb354b9e2c921e310b7d857ec2b760c7b05838561c182e08d70f9382c5c197a50e70b1499bf443f950e78b2487ba419d23162bfb3d671c16c24aa704ce830042c9209bd0ed99d29c147a0d5d05ae9719c3b0209511c5e824c42be616fb0f7d827ec1a1615bb05dd87eec5ece0b070ac38319c3e2e09670f23858a42d1a0a953133857bc17a209e90bb694fc419c60be30f0187e8c3f6a174cb133d026c1a3e15a528bd5719e180216490ed99069c2b7616fb0523878c41262164d2ad3858a4b6f617070f838321c3e826bc105dd87eec2cf60c610530859842bde1ee70fb387b5c1a5a15f3204d827b41a3e17d30f528ec043e7155a786008574417a21f411c5e857bceb46409b2883856941a3d41a78600859243b6609bb05838561c11ae7a270fa0858a42be61e09119052a9e2bce1de70add87eec13f67ca78f18824c4d94f095105a89e89ae94f08010600859243b660a6d2813857bc6bf6409b068f85694d44e1e3104988254416a27a270add8291c194e1e670f0b8275c197a17dd05ee858a42e0e0887064382eec18f6167b067d8599c3dae1fd10b46857cc3e420a610af2856043e7236830bd887b0476020c750f2183534a9e66d30bd13c3004bbb21648b513c5bec3df609fb0afd856ec17761fbb063d82c1c18ce1f17046b82a9c12ce15d70f2382c5c2d1a517b336d5409e180216490ed9905644cee4029065e87eec2fba0bdd0bdd85a9c2be66bc10b7d87bec2b760bbb05838319c2d0e09670aeb858a42d1a66db05a89231c716559c78600859243b6644fb3aa39251c82b22677201487eec2f7616a7064b9af042df61efb0add82eec160e1587063385a1c12ce15d70b469431ccdb60cbd04a885f7417ba0b4d0b14857cc918f0d2105f287ea2a18f16490f5e826f43b660a3d06ae82d742be61629064a821a417a209e90478878242eda35e939bc8af4419c6094b0f0187d6cb30d7547855f880fc77624deb171d858ac6cf64b22a4a3d761cb48e59d104dd85eec2b761fbb06538799c3c2e09d70f838299c15ae66daad23c30042c920951061082084970e7447065e85f7417ba64470b145d11e3c2e32a5048b5911e3b666f870add8319c11ae168d0af982d3417ca1d670fd4831ec3d0d6f878ed982a1c3cce6d7b0fd48599c17ca0c7b0b6b857ca970f0b070443856ec18f61e670b3389642bb0f1649051e8357416ba698705e8858a4f6f61f06acc3c240c3ef969878b24876ccb3a21dbb0bdd82eec3f761d870f8382b5c2c5215f30434822541a1609e904789d68c6bd2167318d48af42850f1f4b0b818f7eab90f48870fb083384f10e7f0704009141c2b017887840087a04d4c656daa443c2004810e1e8135319b66a810f5f073f83c5f34f9955f07a33d94ceade0f0801052487af43d020b310b989a98c94c61fcb0b15891c412960ccb0fad824ec5ea15d0785a187762da0f1e551dd88f56ceff555078fe69b62aca0f0bd93c835141e2f9a3220bc83c2c541849590785a382b1c993549078be694ae4bcf551078b24876cc13761dbb0bdd856ec17761fbb0b7d8349c19f609310fe885e4410d216e905748de2c74ce1dd50fce857cc16ca350b34425501e160a17a52e298db04192e0a970fdd859ec66820a7b2ce85001e13aa2c012739858c2dff71561044653fee77626a4abbfdc2f34102557fb85e69a50acff70c750fc187d32f7f776fb205456feecbf609bb0bdd829ec2b761fbb0b3d8769c3cce0a67054b8c01c2d1a40a8b2fdc30043dc61f4135e0877442df609fb0add87eec158e0b970bd387fe457f60ae2bb7dc259c524216bcb37dc2414d78146fb8bd889594b9f652fab57dc5aa412aa0c5d11c854bee3d7a16b304c98b1943ef95cfb8fad8336c1296174b0fe5834ac48c944fb959e857baf1f71fcd2a25563ee2ea21f62b47ddb8acb3a270fb8b2485af47b4a1e17058b856ec18f60b070afd95dee3c6209310ae88b222f6f71fbb325956dee2c9209bb0bdd856ec3f761e670f838299c2c526d7b85ae85a347165757b8400829242b420cf1069c82b2466b617aaa4bdc7d04508216faa8bdc26f412a209591fc88baf2bcf717cd0aba858329cf76e2b2ce85d9ee100209790ae0859e28cf7080105248795449360d3b0b9d822ec1296174b066587f2c16960b2b12245d1ee50920988aa3dc28ccdd36172d3fdd825dc2f1e0c6f0fef823fc15fe7bbb04175feeeb7760aa30fbb8593c2ade1e3f0bff858bcf7770aa5259d56eeef2b653bb2b5d85dbc9b3553bb8400829243d7a17d50fea820d42b6e1f0f0ae78283412360b1b04a587d2c3c561e9b05158eec42b1209890ed882b243cd215690ae655aee100244bb057b8353cc03a1e2f061d824ec4aca094b066585ec43b621e4b0f15858ac6b824e3b0ac0512eeb9b66f3b205d85ddc149e087f0fe69f64cece540bba4cd8263c18ee4b3ab79dd0cecb3a217bb0fdd82b5ce67616f705a782ffc96771605299d5ccee5802723aa99dc2004aa760a48a19dc2004149209370bfb875bc2c0a553bbb1d85acc1876093b12b28252c199617b10ed88792c3c56162b0ac082b249c773bb114ad5d8ee10020a4904c98e5247a322c6511d88a1246bd1723b8f5e876cc137617bb3715856ec3f760ca70f338579c3c2e09d70f838299c15ae099d336d87e741aba15f3068590f6c2d461777052785f34fb261de30aed82f6c1296174b0f25878ac185643b2a1edd5b6c14aa0b9520ed85acc7d9a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6131979bcbc154a47cf0f175bcbeee5e0aa50f175dcbe163a0b7f0b99830ec3c76094b0fa58792c2cb60b1b38e758cbe180208d5160096f3c167a08d7056b87b5c2b761fbb0b3d82a94114a16fb050385eec190e1e2f0b4f94bcce5e61f40a717d60bc154a1e2f058e85a7416fe17330452830ec3c76169f06888252c3e961e4b058d9273c14fe0a2d20a78207c2f9a73d8ac17d6f3c154a57cea417c26ec2f760a7b0add87eec2cf60d57056b82a5c6d82458eabe7c78bc1a2247cfb97e92b3c8c455bcf96008235c15ae1ed70add87eec2cf60aa504528281c2f760c870f1785a7c1a227a2abce7c581410963088b4e7c2e943c5d49cf8fe69e2cae39f08010be6879d4101a50f905b657b3e145a6e2b2c7553b3e145a4028bb67df33c14e61777052785814b32d5acf8b3c9d9ec18b14acf858285c242d3a0d1127c797dcaf99f1fff3f47875dc109e095f0b028212c909e170924675633e15a608d328845233e3c725f4f324b5433e180209bd06ac82564a3555f4f840087ffc2f9a52b9320b87a543b2a594f0fdf9dfec2bb61ddb04a58352c12d6166b3cb982fbcc016080d0b509f62c92e60c633d9c5653e3d1a5e4eb4a7c300412b20a590fa087744b20d414fa0148c984c49d5e4f840087af468e215db0eed8252c1a96171b0fad859ac151a74f904ba9813ac49f09bd201482f643f7616b90f9c855ec192e2afd05c1820243ba257b30f015213e3ffe0c2f05529905ac09f16a10fbe925cc2d820cc1190053e3e1802164938b69424c965a72fd0424858a417e21f690fa0825449f65438f8fdd9f63e2f765d8f8f238325ca31d4d8f8b2485f94e7d217a904665163e13666d230ad95663e4bfa7c8eb4c7c59242c3208190b145463e2d7255730f5c5063e3be61672bf47c2c64f51e1dcd0516988ccdb16098f042f98ccaf51f4c8f3a4b9541c131e085f364754a3e2f761e47064b94e4af91f0b151c8d5723e16c27996b647c5814902d4c8f860085924137a1e8d2eeb824943f2a0c550f4a87654d3366e0f06a082d041a620cb1055885ac4161e094f0fa782c14c21e0aa50452877dc3c1e55d705038581c120e15bb05dd831ec104e1f170be38251c921e3cfb0f015243e137a0d5919be87ae2c21f0b610688877dc2f9a73d6b707c59243b6668f70fd28799412ca156504db8343c2d5e0b9f0faf85b7c17924c0f055283444139d4c0f860091bdc154a0ca504528273c2c3e0b0522fb85f34a5724bf7058e8597cb2e6439b0406822d492e61f21157e87d043f7609511e3e52fde180237810fdd82bec13f66bc10f1887f4414c243d704128d1f490d545f784de826ec3b760a7b0add82eec2cf60a4705e38309c152e66f70f01830e48ae616b8b37bd965c137946f786008592c160a5273069385c9c3e4e15bb0fdd831ec137608fb0f8b8791c2bf66bc10f1887f4414c246a4b47bd6ddc2c9e0b5f040087af42f9a52b91a388576c1296171b0fad82a34e6ee72b934cb56dde9aee0b4f066f9205ae6ef74f90b50825d464aa1f7d066085b04e6714d77a5db8275418960a4b38bb85edc107e0aa50452970dae2ef0c010b24876cce4ee15f3056b87eec2f76467704c885644800d4677a53b83444b3a26a7785528333a94ef6d9735cb5c9de100215770bc7829bc3cbe0aa5065282294105e0d1111be82c743cfe439b0f3a85f3477e252b9040687cd4116a74b524b985cccf2da0ca1045685a4c16da167318648796a976f16490ed990adc2b3a1d9d0abb85e3c14de1e5f041f85f24197a1e17068b82c5c2b761fbb063d826ec11f61e070afd93adc154a082ea75bda94c160a1e3135e085f343fa21def191090f5ce7b2486b058e879fa856f0c010b24876ccb7ae17093d1b82504132215910ec882e44186e1eb705c087724160a0d110b1885bec3df609fb0afd856ec17761fbb063d82b1c182e08d705538259c3c0e0b17389b921ac157a0a09061e99bf43cee17cd04c58c8843ff273d90f9b5c4de3b660b1d044e879dcf82e0d5d0af987c542f9a322139ec8e46c3e6d7a378452970dc1a2262370bfb82abcb32d6237a9d182c74113a6c36ae1bd3224123d6c37868885f34160a4e3d0f3a95f5c143e603713818ea0c3c620ad11229580de18021d810404820e4f12e33830ae88c90aafaf69f9295c9ec4c3e6a080cadebc2a942bee1ecf2ccb5cf5ea5724697045a8783287af0c0106308bc42bbaf699b22eb9675c161e79d6aaebc2e941a221788a2ebc7adcf3af1605320b5675e2c0a4456b4ebc5924137a1db30ba8824c4ad2e16fb0f7d827ec2bf615bb05dd87eec18f60b070ac382d1c158e0c670f8b879ec17f6168706638789c12ce1e470f9385a34b4ae6d5706ae82d743cba4ba30edc857cc2c520a952eab859647aa27e730bbc8780c3eaa0a4d1d6856d5e3c9608cb04a58332c187616db0b599086447095d57bd139195adaaf16490ed985d44b4ae0d5d05ae87974974615f30b148325417a209e9232b889442cb21f5505c48569411f2177114035195e834e2d8704ce5695e180216490ed982d34197a1f4d05b1857cc3fba16290ef287ea41a421dad3c4b5115eb0ae1e5f320b5615ec82e1fa5048782abc2b3e0b5f066f93e5cefce0d110f6753e5ecf2e09d535cb8b002cf2f77e70f679c05c174a53a2b5cbc592411ae1ed71c5e856ec2cf616fb064395deadb2f0b6f26555365e3dc60b4d2c7d83532cb2f0d593c0087ae2f32f0d11264b5665e2f9a69f8b4cbc7af4754253f936998fb9c49354197b52999292fd2f1ebd0531855e4618a0a83116655a5e126224bd387d51a5e10021ebd0be694ae4920e4333291985832c52f1e17058b856ec18f615fb3e535325e1822547aba4bd88cc3f9a0c76b24bc5f34a5725732bc4bc2d44126216fb0f7d856ec17760c6705538259c2d1a6c16b78bc30042c921db3308b9e89c2b7616fb0b138349c3c2e0931065e85ba42c5217070f8382eec3f760a170bdd830f4cdfa1f410f398775414c20c61120b9cfa2c22f0c010b24878c4a5ce16fb0f7d827ec2b76) (ReplayFast.packedGroup 6 0xf001860087d0414c21624c800c30042c921ee30b7d87bec2bf615bb05dd831ec160e0ac705cb85f9c162e1629057182af42d7a17dd0b7487ba42efe6eff24ff95fea9bff0c010fe1957fe191a088d0b5c87ae42ac20b210fa0527fe83fe1f40b8ffc288410d951ff84ae964e2c3ff081d2bfd507fe140a0c1f0bec82012ddff0c010ec0877d4adff32bd0586856d419b97aff85d29f5fc2eaa09d52dca9fdfc189244ff3e7fc8cdc2df609fb0add87eec160e6cd4b27fc30f43e7944ff8b24826ec2f7615bb0fdd85bec3e0e1e3129ef824c2feff164905038781c2b761fbb04fd878c4126243d70fb48d50ad6ff15bb041382892e6ff0c010646822343c425e6abebfdb5fc160a6b38b6bfd99fc82fe0c49373f83124160a1649119b9a0e42bf61629063d833a48611417f8f039f9fe3f760b0513205b9fe160e15bb0b7d82c14466d667f84dd89a848f557a7f86008592413760b0721d15c9fe2df609fb0add87eec13760b070f0399294b7d5747f8fff82e94185d647f85718201288ff1e050ef75e1fe3ea6796cac3fc598cb87d687f84248251c18f60906a83fc59243b661fff0ace876743efe16bf0b1687cf2af7f778b262959efe137a1ee32a6f5eefe3b9a53bf04ea8b0042f9a5ddea9dfc5f34160a0bcd065f9d6fce4796dbf9eeb859ca9b7f743f391e5d6fe3b666119314b9c3ecf37f0abd06ae8ab4ad37f1e1d040e82afae37f3bb1306f546fe2daa2c01132d9880afd7f162d275f82e94fd5d4ebf8b249cafc3f761f07068b82b5c58020abd22959448ae57f17bb0bd38325cd83e7f6b2891572fe149260df2c5f9dcfc102a095504fc83394852958bfaf9f87cccba7e0955057285ee481de0ab51b7e57cfe3c66453f15ac82552ee7f1ebd2c9f878cc8a7e6cd9262082554ecf609790ade831643c2a0c51363e574fe149216950b0a878541592794b0b39514fe2fe60ce52e3a564fe14921f33209f85a542c2a1e15312f504fe3d7a3bbd2e8385be2dc7f09630bb28c314470a7cc8b31fd0e4c3d71463f8f238325c67fe6c1f21c9528fe13aa4ddf1600548fe182634c10b3196602f87f55130b39570fe10ba2350b61fc275497be2c00ba1fc5b54e325543f8bdd9b22c9cbd443fb64f82e2c2daa09d516008312c149608d7056b87b5c2b761fbb0b3d8281c2f760c872aef87734d7bd5bdf8f889a9dad7bf41df39ef52f7ed72e6908b9efd6b7cc7bd53df8f549e0e2c7bf59d13e959f77edd5e5ddfb5cb9b77e179a0cbea6efdae5c179a0a7eaaefda77c11de1f3f375791dbc3b7d69dfb0ef875bc127e6eaf3bf75877e2c0a5edea0efc3004adbe09bcaf6fc3004137a44df3d6f95b7e146a1635375799c7af5bf4adf2d6fdbabcd5bf6c9b265552b7eb3a25cdf0b849babcd1be162d3df55737ee9be6eaf326f82f3ae9bf0aa528755537e11860ae2b26fc58b4fa5544df85578567cdd5e7feeb46fc76bcd9aa0bceb86fdc4648f3d50df841691aaac1bf0801052487af42b2a17952eaf856043da215f90f6c82e843efa09cd0b3482b241a520c51062685a0c71d95d5f8400829243d7a1fff04288e3b410b21fc10fbe831341a5217e90b34829a4139a17430afc5797ee7664e92b72fc258c3cf14e5f8b24826ec4bf621150add833a480b95a5fbfe29497ad4bf0aaf0bcf968ac10bd525f8f69859cac4bf0ac90b3982974adf95c5fa06182002d8bf0c51242f85aa2e8bf0801060083364107215f90fa087b44ed25485f8524879242e520b290f94826c4fd2e2dd91c7653e7e154a2f710b4455e7e3f7617bb3ecf51e7e2e4e0d1719b082af42c921db32d258e0442b16329ebecfd50acc1955d9fb60f9fdaadb3f084b28755367e180217bb0f2385e9c192e56d30fa09b07cdff60ab8b8cfc29243d7a158904c4876c419e20ac90f158252c66ca669f91d887df28d3f179905c25ea7e19ca1f91357d5aa7e3cc67cb4a54fc3004137a0a350b1a82c3413bd7c9f8f02827bab93f37bb045c5b27edd5e489f0ed79b26c160a51250fdd8791c3d4a28daa44fdfc7c111e168f304fc58b43d4a7eaebf8fc3004137a6baf358f828d42c6a671fa8298277c160a17111f195ac7e3d4a741ea58fc7ec48ce9731f8b3182394dd69631f8600826f4a24a1fbb0bdd8791c2f4e0c97360f9147e191a088d388f82c842c864c2ab88fc3004943e0cb90ab087d02fc3f77fb05e6905842bb679390b598252cb19d461f9a5385b4ce2455a1f840085b0445754a1f84de9b07c191a088d065c85ed4b83f17c30f015b07ea0ea09bca60fc28148135741fafb785814f03d641f85a58da84b6ad781f85199efbab03f1f5b066d8252c2e961fcb0bd5834ac9ff57fefa3b785e7abfdf15ef065f82414bd9d77efa3b7826faafdf0801045085a8413997befa3b785e7c137e084b1afd878e4160a58ef35b7993bcc23226410fdd85eec3bce6a59227d8bdc410020c010ed985cb495ce0cbf314b9a75cad2e68fb05ae82af412a20d5d25d187d042be637110f908342c17ba0b650ac08e62c157e0ac10ef485bc42d1164ef85b096744d1de44faac77c28b4d5cd68ef8bdd87eecb4963811064a8c67a81df0d3b21e199faabedf1f95062a87a543b2a4b6f3db791dbe2c5a7eaebdb7c2a94160a6b6fa3d982f3a96df1db32d3785e7c137e54072537828b4160a4acf0649832fc179e77fb0f928576c3bb60d1f04a58352c905e0853069d82aecb3a2528f0fdd82b5c2be60d0b25e4859cab4df162d05829f94a94df179f04df9501c3b9a0a2d058292b3c197e0bcf3bfd87c942bb60d1f04a5920bc1a7659d1294787eec15ae4faf0f5985d5cf30a2860a7d7c76cc16a60bd30ae982afc2be6796d20c75aebe3d7a16130f09831cc3e7e1dbf0b169fabc124a0cd50b02926bc16c26c6b053f82f3412c65758a4d7c212c2e6669cf354d856942d3d7eaf858285c44e1956eaf8f5e87ffc17ea76cf05098584c3c260913043982bdc3dee0d4f0ba7823bc15be1f3f057f85ffc2bfe0b1905829e2ba895f0a2d39d55e2bef39e09250fca831549c5e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5438db30c3445f4c215ef3ec787eec9d9e7593065f7e9863fc61e636d30c59cd34c31f530f0ab228354c30d1172308773524c2099f046fae18324c3a2616350876fb44c308010f5eae1842faa1fd5041a830d42b6e1f0f0b1f824043e021edf2c95858156f41e461a3cf950fc3f7684618f238325ccc7db861e350826fc2c0a5a190fad8252c2bb67593065f828b4ad2e623924a1681861446fd20e030c288c183a443effd0c5ae43d720c39286767e86143a7e8ef7d0d6744cc7dafa186008592419620c490efb6de86e856682b0aef65e878f4216370efbb1a838f430d190f88830042c92f5a104c88564527420cb6e5d0c56ec17760a47044b9b07c2d7193a184de82c14186216fb04fd856ec3f761f170f238cffcd83e0d593b1c85ae3eb430c010b249fabc196216b10bc087b243c1e0c49197d8281c2c0e09070add82eec18f61f1705bd85f1c3f4e6c1f3f328323524823e7cff50dfafc887dbea18f8b8325c152e15bb0fdd859ec2df61f07053d8dadbad430b193ef89032bcd430a076c508241b8d430b1923b761a862f76463efd50c792c1196094b0665830ec2db64b22e550c288d1a418aa18524878a416ba0ac9065e85bc493cda2a18b7885da3854315bf0416831fbf943dd217a90858b42cfe1dcd05df8288c183a6d8afa50c5a4c2e0a7c3eea50c3004137a0a350b1a820fc1a7e1ddf286f8277bb14315bb063d87c5c128e9f20e450c5b74111588a18b2487fa414321628e850c5d9412aa1e15040a859ccb9121e630f498a5642b099f2184de94074f1921eb8e790c78ac1a56094b0ba58576c19b65a19040969c863d7a0b03068182e13f6430c71234f6ec861802086729d5859ec12420d470f5c62c86174a0b0527496cc8617720cd0e990c26f43b6615a305d1856fc105a7bfafe90c5ddc15ee6232ee90c28b5ea419d2185169d6fbda431595050a9d26c2ce58d218f0e9db3bea4309bd0ed98284c162617130f898224c19e616f705a787dbc19be173f05ff82bf42bfa09730bb9b0484177e0a235090c3074dd5dc1218b249ebfc125ed24157a0a88843b4e17a70add87eec11f60b0704fd8345df44299810b14827546ff5fa218600859242d92b221063090f5c186209d505d485af3644335430618824c4120a1fd0d110c5925b382e7c10b64b7f04160a0c010b2489904d0721fbb0bdd8301c3f8e1f41058485944126216fb0afd856ec18f60c67058b82af42d7af0810fb685ea42cfe0b0d05e682c84168a1e9f0b0287c94b6d5dfc1860087604160a2641341c87eec2f7616a70573947fd4a01e7c18b24aaf043ed20ce9055e82c5c18f615fb0582878c357830c010b24858a4160e17070f83856ec17761fbb0ebd85bec17ce1e17040385eec157a16bd62e08760412c20c6121eb82c3418620d0549207170618020b090fa087db4adfdd9c18b2482e2c2eaa08d50b6a82754154ab2c10add85bec194e08e70f0b878c4126243d70fb4b5b042c52170705dd833ec184e65070fe875b061802164905d48594416a21ea90f9e87d04a3fe1dbb053a82eec161a08070fb682c2365830c010b24826ec160e08270633a93042c5294c10fa08d50de102167f0b0e82f34db3e0a0532838307b29830c010f3083093498316490fb4878c43df609fb05dd87eec2f8e1e470b04830043e82ef41048485dfc103a650706128307c2e720a05204d879143d3def41e440830035e830c010b2487f0daa8208d50b6a82755368216c90fb4a66043c62e48172c0925eb3683c3410ed385e9c2b761fbb04dd823ec160e09fb1b5b8ff5b468343d70fe870d061802e48172c087d04137644ff1c7d856ec3f0e0a4705e3b4e043d71d5418600859257c8216c97f208223412c289410add85bec3c2e16bd05d4a050312831ffb1aa182c243eda0abd058b831ec2bf681418582824c3fc837e7f0bd36f9073c820b054cc0679061802164906468223412c2ba410add8785c157a0ce90fb6858a416122aa50b836e9061802164904dd82c1c3d4e1f410b14ac8043c422490e920c2c15c48192418b2683343c483ac410edd85eec17761fbb0613899042eaa16d505126b1061802908105c585d5411aa16d50552b5a05330293810fa0b9205af02a8810600859243c6209313d13857442cc21dd10add858a4183e1d7b05e385c1c140a0cd105dd9f2543dce1e9f0b769026c103a177eebc0c300551021e3130929e89c2cc20a610add82c343bf61f87052382f1c3d6a0b710f9cb4e06128a08d8c9c0c30042c921d8172c0a56042b6a09510586824c42df615bb058387a9c2dce1629359a877d32b03b9810b3f7960618021fc3064687884164259d8dcc0c5815b303161d257366606180216490ed382e9c2f4e15bb05dd87eec160e0ce70bf3827ec1a2e16290f18824c4f44e16e90f108254414421f3d043683373ad030c010b2485b2505021da70bd3856ec3f7608fb058385b9c182e09fb068b8dadc3c6209310fe885984175216ed327f60a06180298810fa0b920551021e3104988774416a20c1f0b3f82f34140a7e6af240c30043f86088d0b30855843c6225250b5c662062ca209315440dadfc2df5c881864682c843d71f08185ae856d42d1a358ac840c20041492164913208b0cc3f761e470fe38289c2d4e15a70bd382b9c3d4a084b0552937fc2c3afe010b64878a4d07251ff5280823042ca209310afd831ec162e0abd0b5e82b742f521dd504a287f943d3e641f0ec9856042d660c3b354d8252c194208a10f15822ac77626538d280c30043e82e9010f18824c42cc20b5122da7a4062df615fb0add831ec182e0b17055e85af416ba0a750586a040615ea0c3cff00c30042c92f801790087d050c0216fb0afd856ec18f60b07058b858a4157a1ee905126180618021e3104989e89c2cc215bb05868785ceed60a74f900e3005640316490b7d87bec2bf615bb05dd831ec160e17e7058b858a4157a16bd0bee9bbfb18030c010498825441442162106a285814db3e6b1b0f4f7e0061802412b0b3fa40043c620931780082ed4e3fd) (ReplayFast.packedGroup 6 0x1ec1056085a2411e290b10619820e43c4990b1853682bd42dda0b530559820e418760a3b0b1d8758412960d4b0ba58774417360d3b0f958206c3fde092d3d4f9d68c77f1bb318b24827ec3e0e4ecf30929e9f43c621fef0bc882d4412a21629043485ba45782a7d10ed8833943f3a398b0b5487854e4561f2afa98c7f0d026209d52d0c87d6c11b60cdb3cb58252c1a96174b0fdd829ac2ad6173b04fd93b3cf4fa1e310ff782d4412a2371b3d13604c6160a456aff18c249419aa16d505aa87d55ffa2bc310fe1830044c8262970fdd85af42f760c470f2385a9c2b4e17a705aeb00c4191a088d0fa0a18042c9a15610f7d82eec198e1f790ad2823641971bc318600859244c8262970fdd85af4157a17bb0b538569c2f4e0b5d601887d050c0216fb0add82c1c158e7a270b1487fe42fba1fef0ebf85fb410964c1f0ad282a7b8063b20104a89e9f3ffa31e5d69906ff46174a8fd1058292dac10927cff062463f4613764d85042483124ccfe09d5227f69f463e7a15d50b9e61f4747a21fa5055b82c3c155e159f42c8978ac2baa5ceb0fdd85eec2f4e0c97352f68f475ba20a8f05cf85c45a9424a9f0aea8d8ccb9d5add1fd6882494154a08a542e8a67458ba25bdf4bd0697463e2215f6e2e8c7c44139d85d18600859241a821fc94bd06674793a26a77068c9c26b93a397a10600859243b661e6504b285594179208f304e78587ca0d60d192435831246f0208090504825c43f761f410b0b8345c8bee09d5061e82af3f5a3cad1057b85d3c11de0adf66c8a164395a316490ed9aa5443cca09650ab2875942d6e0d0f0b8785abc2ebe09c905e482dcc11e60b190b0296a6c160aa4d0ea68c58745ee235fb7ec869346a0d68d510b6a9832c3f760afb04fd8585c1a2e7a7d0f188254596a215bb0efd8291c178e1da767a8879743d6a1f3d058696fed02021fd0e7a8f9d44139e0c49042487dc48bee2336f3a8c5c242c3a2f711afda2e447762db916aa88587ccdeefd50e5a8c300413761f1756a887d04d83e08670530859ec1a8e16b8fea8c77ec178e085705b88254c1289ad5184dd87c5cb4558d518f52949cc4ec260caeaa8c20043b261fb10b5985a242eca0a3b06508352c2b0216eb7d906a547c2a20937040782c64887e161d384d8333bc2a30c010b2485c455b220c410ae482c64160ace511600a99439ca308d7056b856ec3f761da7064b9b07d5f21a651de2887c5c112e0c970add82eec3f7616fb05238769c19f609a719b0ae6443c6209310fe8859343d4a501d23956f146137a6c1f57c88769c174e17a70433856ec17761fbb0b3d823ec182e1e2704b3827ec2e4e0d1719b0ae6441a8e1e31049898494157a0d5d04a687f442c9a66fd0f52940743baa1eb90f01835649b1daf9184de83234111a09b50f0185f0c3d4a16b90f2387eec13f633610b26824c3b7230801052491bec2b1235a904c462e463d7a1e2b06958252c2e960c3b066d85acc1326669efec8c20048646581f237da36442b01ad91858c951ab9b230b192af563646e33e0be90ef48eec4eaf61e2b1af48252c57a18591ff5087b54d8d5b9918ed98345c15ae79bf19b06a64618960a4b2655626463f76ae90f8c8c76cc92caae90e8c8c5b5523232c01056b87eed0d41c191854e876bb0323de91054e82c74157dde9185e7834743f9dee918ee6943ab5d2317bb2a15918fb1d23162d2d0d8233c154a6ef116008235c9ca615bb0697988042df60b61187f878c42e960ad10eb587be3652308010f5e87ffc17ead31105d9a2c442e321f19044c8326415321e3705fb87abc18de166f0ab7859f42f9a09bd2f89834bd8e2208cf05529bbc4162a08d50b6a8292c5802851126cd8235c19ae0ad70b6b82f642b760bbb0fdd831ed91c20a4704638265c2d8e17bb3ec787d1cc2e608c32bdf71c46174a3f5ec388c76cc137617bb0add87eec1a4e0ad716008c7db16236eaf0be694ae50221d3118fffa0c442ade1e3f3f47827fb0623dd110be6af8450221dd118fffa24442ce60d3b04a58576cdd5e17190f57831bc2cde85111a6982ebb0a230a2d2e479ae5c5802c911046782a94d895c91184d29f62312231e630572820043d7a6eaf0f8c832642f9a21ccc088c2004f9b21ebcdf08c246c60260d1acf08c7c44153a4e92d708c5a3c3f6e1edf42f0833e41a229611a749857b4113a0b1d055fa284574234417061d8252c1a76aa118b5db2846eb46da60c508c76cc10aa1e950eca822941a3eb3e10ee6a7f843f760afb04fd82b5c12621e3105e685e4415a20cbf301b8254416a21fd1378b9e89c10d217150bf887e741aba15bb0af98281c482e0d0b0bc4833643d6215f93c11855ac17c60d4b0f3188bc33fc309bd0bdd8781c3c8e0a27064b8abf577c2663f0404820e4198635511a5285e2377c309bd0bdd8791c192e2afd331f8780c10722040d9f0c204c2bb61ddb04a58352c2e361e9b069d82aed1bc21e633c3f859cb5bc316c1062c7378615421dd8c6f0de1fc2ce660eb0b4982a34cd6a1edd04e887b330bc315ef4370834449d2615ed058e938f4af561e950eca82294f0fec6e106098576c3bb6094b06a5821ac1a760bcb04d5859ac157609b90b39825e4b59e767b31c585a4ccfd1c6e18f31966030dc31dcd0688afa844cee4e93044e82c74157ea2e169709000c17c5d2e184528347c829e6dded170c59243f460963065f93b3c3f7617bb3ec79af042df61efb0add82eec160e0c670beb8259c2d1a7fd304a882d442c526f17044a92e8c5dcdc8e184de8791cfb1e20412cc9743863f860a23553082a74113a0b1d319585a3c3f6e1dbf04df85e7c157e16052d0c87d6c11b60cdb0b6d8252c1a96174b0665829ac2bb60cbb0ab58266c3d760d2b063587c6c2e7608cb5b308773413c608010b24876cc1a22c161158d856ec160e08d705e6832fc151a62974d30859cc3be60ae50b49857cc18161f9d062e832f4f2460add0fee827442b9a16290fba9da4cf12dc1618af7826e4fb1e41592f2c957643f760b6516879c0e4587e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95110b36db26887e94c911509a6fc102615db0eed85f6c12960d4b0fa585dac1a7616eb060db4b253a420cbee964db8fdaa120d1ef164c33e4bfde8cc9055282f35799309632db596865d9931f5b04a58576c3fc58cc9d7a482f3be9931fbb0bdda1183a9930a1d221f65326f77e443ef264c2f55f29209dee264c2fd5b19184c9d6a493a4bf1930c015464826f3b1930c0104deb1a8551930a350b1a9414c7c65f0c98f46b69c361931ebd57a4825f42afa1d6f049f82ffc1466084b7ca4bc3c4137def498ee6b91835e93080153a4826042e321eaf0fb796b2df29215aed3a4e552596920bd504d797b3cb59615df0f6f87f348b95cb498600826f546921e997ca4876bc2c5a3560d1a4f75257a925acb7ca497fbb7a93f9496a50775263d1acd492f2fab5261096d0e0e6a4c3004137a0a350b1abe524ce3d954984de8300c140616f70b9fbf283f2930bf577246e5263eb60cdb04a585d2c2bb6173b124d9dfebe293164904988b43c3b52a588f0a4c5d5458020c4b438882b5cb3a2438eef24c7c94bf659e498aca8e173dc9308010f5e87ffc1466084b0511a84842e321f19044c8326415321e37069b82fdc3fee08af065787abc18de166f04b7855bc2ede1f6f0b3e82c65d89208cf0f0e85814160ab290f624d0fb58e21ac49c224be123989308a564c485b3be89308db066d8352c2e961ebb0b9d882242ce58449860e9fa3bf0931fb705e7856fc3d1e1daf04ef82efc3f3e08770bcf834642c0a0b050b24a7625e71216d516008235c19ae0ad70f6b856ec17761fbb0b3d85bec140e0cfb0bdd8321cd4a668df0af682cf43c622677297987f442d922316f9c4c2e95fb12a3890af6834449595a389a21fa064482c24416fec4c3294114ac989068f676263b9ab9890af6b5624174a4e9330a991e7bab132c0126df9854c15ada5898b249c0e4587e54390b146e6263c720ba506889f77c58028e08e4c4c59243b66c6890ace8767418de1fdf047f82bfd6d1216bf0511a7e84105e0d193f47834442bda71854ff06da275d221fbb068b858b416320cbce344f7bc41096af09058cb6a263d7a82890f3e825f42afa0a4f04dfb2a8414460a2f2ccb834442bda6ed2c144c20043d7ad8890f8c8226419320a9905fb85dbc2cfa15af0511b1224154a1e1d2cf371226119e0d113769857b4c095d8898f5ea7c241446e0890ebe8584c3c26091306a79f7b4f15de089e784b7c242b9e0d112749857b56521df098f0e9f32b3e131dbf0f6fb3c235e13a0610fdb73c27e3e2168f6a8482d84b3a20d1104dd876ec2f760bcf0add82eec3f760aa5069385b1c3e0e17470b0e8200414920bb96790856e47762598f0af78acf4b4321f5b0b6d973ec12960ccb0fe58232ce8f5d50984deba024145a0cbf05dcb3c8412c6f6090af782f64162ade090fdd85eec3c8e0a273ec7b23843e720cc334a79941c2b76178534e8778263e0e17470f6385c9c4bfa4c9ac704eb844179df609867c87f8c2bb61ddb0bed8252c1a961f4b0f25856ac12d61e9b0fad834ec3e56166b054d82aec2d565a1938dfaf025f812961105e77f026154a8408de04c2004149216950572833942ce65c75056485d4c161609d119729dbcc3b4209ccc204d5044618a16150b39ad7c4f245e809eaf8857bc3b66edf10fe1968643eb608db066d8252c1a96174b05358576c2ad61ebb0b9d8ac6c2b76fa6104dd82c1c18ce1f17046b87f8c157e663f0f318258c2c8e1e470b39832fc17761fbb068598a5ceb7e0aa704b38575c13f615f3048e824c41aba0951336d7b7c6794e8df10b84ab8431be30bcf7af8c2a94dcd5b5f1852e9b17babe309bd05ec82c54b2b209e5168787eec3c8e0a273ec7b23843e720cc30bc29941be3e30a233f47857b580c191f1869385c9c2b761fbb04dd87c5c3c8eefa0ef78eba443f7609fb0f8385c9c3fce1617068b82b5c4782e6f18b24876cd89e209e50af2858a42be61fdd7578c58b58d4217110f188574412620cbd0f8e83474d5fad6717d38859343b760a7b0add82eec2cf60a470ed38269c152e6c1f0b8685ae418721df4e278c59243baaf1910b8a858a42eba162d6350832f41a3a66fcf878f43853c21b0f1d1d8831fba1e389910f83643c648fa0a46f078c57c4102a2ed10b44603c6185a4028ffb8c7ffde6e21fbeefb8c7ffdb3020c2f0582bedc4e8fe6b6d2ecf8769c3f4e15bb063d82c1c120e4196fdb8c26ec2b760a073a3f8212489fe0c48e5b8c2b543daa9370f9b8c7a94160ac37149b8d832c3f761f0734c770dc6c1961fbb04fdb59c5f4e20a7b0add859ec148e1da7054bad5c6137a6c1f0646822342d7209b52e0f615c610920c4904b8859c489fe7fd93d3f6a5c67762081d0f158252c187616b3055987d4c19a66df0e0b8f428417dd81718fff8764c17da08b30bb285b4cb91215850f5887ec418920c2eeb38c27ec3e0ee6718600859243c62556b3d3e7e9c63c626ca73d3e769c754e2f3b10ecfb29c354e30caf79d8729c7d0e2f3b10b24828a4139209cf068c828cc109687d10fe182e94a0d60c49042482c14180209bd5d90ab544191a088d0add87ad412c20a473f1c85ae43d7217c328677a1c62c921db30b84bcec414521e650ab28272416e6cbb105c585b5413aa15d50b25a1f443f86796b0fdd827ecc24a1e313d3e8254596a215bb0fc38291c3b4e1eb9064687ad4136afd51046c72ec616320b0546a87cec7a7621ed5333574ec7c76244ab2a3578ec613aa666ad1d8c26f43b661fff05518568c3b460ba30bd187bcc13e61f770b27855bc16be1e3f0bff833f413fa15730fb9827fc2c0a0b195fe8858bdfc62f5314d58bff45c36208a34098786c618021649042582a94160af2b1314b899042d7a0abd0fdd82d743dd217bb0b538569c2f4e1629601882c1c3e8215bb0b7da180335630b8b0baa827542c960aa57958c3004c52e172d6a68858745ee28b911afd8eec5b722bb310fdd85eec2af60a270fb38279c12ae0d2d5c5887d042b6a09510ba6881e4f4f9b8b1840087c842b02) (ReplayFast.packedGroup 6 0x8199710c85afb93336c1f5f348323419aa4d9f0bda95d8bc3330c490503b0065cd4181998b24876cd053209650eb282f2411e6f6990fcf63a662c46d4d0fb4ce1a642dde1e05548c8273d8ba20d1975f461a6619f2961904e7b17441a320ba50b1682c14c1961fbb057d827ec12621e317b94a8d04109182998425b0c643b9a162d0f1c82c657a321755046a85b5413aa0a4b06258b00411ae0cd7056b85b5c3dae15bb05dd87eec18f6167b05038291c118e09970b6385e5c2f760c970fa38321dde320bcf1c2f9b353de33a319051696744197e61733bfd8e084e5966d070aed8776c12960d4b0ad5825ac1a761f2b0b3582aeda63209635e04bf023a63315ef3ec799efcaf7da3198fe1bbe838633c919548c82a95ba31bd198f52af2a3ba330b190582be4643f861ea55e548b00411ae0ad70add87eec148e17bb064bbbe83f233443f34df9f7c4b3a294c935b56a4672c32b418e48cf446415aa0d19560c82f3ba233609f05e782e9579520d110582a3f44468672eaef0cc3004137a1fff051a858d4173e083f051fb58661632671ecb0ce3065c4329a1947f496a6c2c5aede90425ba8633433175f47f47a86764320aa5490c72866191aeca914208769b64333bb105e6972ab24330bcd4e94788662c921db30ace876741632162d6f74a80643e79ec19856aab0663daa579f6bf46306615be0aff47f46d06708320b9f041f9f27c2e220b197c64610672fd21711740c6e0662f760c97360f9763bd03316490ed9bffa42b3a1d9d223fa0064a0fedee9500cc785d80337385360f600662c5a426afff4d827c15aa1ed511e087c1c3f76162d306563fa61632609efbf4d73ec3b623fdaebf4c5754b9d597e98b24876cc12ca1d65047985bbc3c0a5a9b058cbafa62c5a1ee30f52aba4417b21fbb04fd87b1c3f2e17f9057199efca03aeca914208291b3bd3ed2151747b7a7d0e20c5ed6f4c59243b66159d0ece820fc19fe16ff0b5f8588cb4321f5b046d8336c15b616db04a58352c2e961f4b066587f2c187615eb069585cec19d608cb1dd8abba5bdd317110b1682c154dd1aee98af6834743cfe15f10b69a18a5bed2f4a1045969ba74fa21e17068b856ec3f7609bb5f3466ba6137a17fd0ffe831fc2b7ec2a10b88a8ec3a5d3162d0b88b8525b2d1a2e98524968643eb608db066d8252c1a96174b0fe585fac187615eb069585cec12aa3f810fb2859ccd4320ac8fc74c59243d4aae910fdd827ec3e0e17274474c7f9c2c2e0d17056b878c412622c0178b485b243b52543978c877da614921fb146b485a243f96082b06158252c1a96174b0f15856ac13d616eb050d8216c1576081b2d2fa0da42d2a0a15060aa9c842ce60ac9398f85e4c18ba47e8c1b4d717c73765618deb4c791c192e33ff76b4c5ae412b20d5926ec635a63f621689707887f2c185608e504a585d2c2ce6081b0469ba5a3b2d341592f2ca85a3d2d3081570788fe043eca6e6cf8b4c59242c5217150b74babc43ba9a169bec787eec13f61f0778a46f9a61802b66904de679a6180209bd0b888cd043f7617bb5b34c791c2f4e0c97228f799a6180209bd0fff85d042d321e99059b8203c2d5e0a6f0f3782dbc19de1f81052087bf417fa83a90fe1b2ea42c92f9492d0c876bc3eb60cdb04a585d2c3f960d2b43d4857b4153a1f1d068e8333c10de65eb05b0858b416320b05065c8291c2c8e1e4706a3856ec17761fbb0b3d82c1c3d4e08d70553827ec1a2e08671600878c412621df50b86829d42c9a0b5116b0832f30f53162d55548335415aa6c9b28928c9841971cba984929a9ddf2920aa50452834643b5e1f2f054ea8aa30753eda97ca4876bc2c5a1ea555547b6a62bda9aa90425be5246bf62f710ed782a741a3a0ccf0437aa5c4407e0b19220bbba456f920c3b05b082c1412960d3b0b5d87a955322aea8d0d4c20042be24f9f0bd887ec42b02170505509187b5d531ea5146d8291c3c8e15bb0fdd82c1c13f617270f18b6aa44bfaca11059776aa6ffd21f2ecd54da9ddf292c190d554f4aa413aa0a4b0625be524d5bdd2a9c15482c64160afa28d154c7c44e02a0ab8c154c2c64160aa328de54c7a3c160af328ce54c7c44185deca98498878c4a312689b39bf7d2a62e12d0a90ee682c441232747f0582b62a410920a092df5762a6140e09070add831ec13761f1704a39b07ccc7dd0a9fd94a82a43e22ff70d054c2e943e220bcd393f82c15be5309310f18bdca418920849227f88cdbee530a070483856ec18f609bb0f8b87e9cd83e737efd94e22843e0e1fbb0bdd9068d96e1ab299dd8adf2396531fff7ca487afbe6530a337d146cca6199e0d11586464ca61a22687f0f9c68ca66ac2dd290ed79727c3f86d4c8ee94c228cb93d9d2985248258c3fc615db0eed85f6c12960d4b0fa5878ac1156161b0f4d834ec2d761f2b054d82aec18369e290b4a82b9419ca1673056485774e62609d10bb48273419e216f1047a678a6149209550b0a87854ba7e0ac90b398314414ba16a90656831338c531f653029618a6bb365cfafd14fef2416c2c7c904008212da45209810f57be5252f9215aee914c7af5f8521d7d0f9fbe5252f921dbefe14c7af59852097d049fbe5252f9209bee614c5c45c992c4294a14a90a42bbd9429fca4832fd48530a2d273d710a63d1aa828c214c20041502f9490fdb760a610021e817ca485a3b5053e0290adb87b7c1a220a230ae787874f1f5e029fca487edc1a220bcf05e6a7f242c3a443ecfe4d68643eb6094b0aed85814eb25f7c984b1bb3236f93081d2ecd856232f93162d206588f648f3dc7c984d7be524d935fbc9d5e4826bdf2921daf0b169c37b5793080149e4826043d5ef9496350856bb2793c4c97264bd724133e163f059f87b7c10960a2346e4878742c0ab290c6e4e2c842b9df5c98425be524137e1fb70b47876fc2f3e16057164857bde3920aa52fb7bf624179e1fc377a47c7263c7291c9426482f3b2393b6c90fe1968643eb6094b0aedbbb24197e9ec985e69d64bdd930a2d225795a5c3f76)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7f93ff4b6fe4163de7f9cdfc856957df1c7f9856bb2e642dadfbf9d7488ed850bf1dbf985e696dab37f3abf92ff585c7b57f30a490b249105c1876094b045587a955d221fbb04fd87c1c2e4e1fe7068b878c41262f169056882ea43b521e296c7c8775415920add0ff2a8a830bf3ae910fdd827ec2e4e1fe70b0bb9bc353f3bea1360fb4ba313f30b050b8885815a322d6f90567ae844124a08a50b67afbe75d22eb990fdd827ec2e4e1fe70b0b8345c15aee6f0eb7cefa84d83e1ea56cb469be6fd1e09df0adf85afc3b5e1fb70b02babe70332f2f90ee6828b571f1f2f98af6b8be43abe7e8f0bcf78be62c0a6eaf0b478277c3f3e1daf04df87edd51f21709058c82a94160a71e7160082b5c3f7617bb2ce89777cd72eb8f9db3c832fbb1f31f07068b88f041979a8f9962d8212d589188f98600859243ffe1e4104a082244132215910ec8830dc3d6e0b77047b87bdc13eee5790af6b35e52ef20bf53f4765de610ee0d1d054e879dc2c6e084b05529105c407efaa1049d8332c2c56ab2905b082c6418620b050b7d856ec158e16050f52a4e84f91e0cb7204d87cdb9af31dcd5abc858b410edb57985fa828b4db160a76f2bcfe525a0f20876e2bce25e42f6e0a8f069f822fc13bede19054ebb6e43b9d8979db3c834c4186e0d0f0bc78593c169e168f6f3c82a75db7215f6ef3cf92e54ba2162d058cb5a84887e081d0ec76d9e62c92084b20b0ba9e41052094f0f47bb6e43beeda79854e82c45c971ea798519b29e354f30c9d74cc729e764f216bf76dcab12364f3edb94c3cbf1e419fe16ff613cc20bc153ae998fe3ced1e42bda0a9d6edc8273c9cd609250b8882c151771b479f2dcbe1e42c5e0d190588858b43d4af9b8fc3ce0a65c9720b110497661e62c920c29067b827dc2c6e0a9d0588aa2e3a0f309f70b88aa2e3c0f30c9d7fdc681e63ffe1e6f051fafee3ff731711725c6fee61096cb2920b0bd7c43ffe0c2f5bdc82c455b71b7b98fff857b42e3a097f273587a543b2afbb9bbfda8e64f0fe1ddb0b398352c1576587ec5dcfb6e50772ac49054e939ac125e0ca548c8b312307730c9d36c58b16b7b731fbb6f04776e6153a162f76dcc2a94b6d5adb9e59482fd51b731fff04ff877fc3efea8b90f5f796e63ffe155f0faf85b7d39b1f9b98b17a3f443c720b0549cc90584b0223221665c948fc2bb61ddb0bed8252c1a961f4b0ad5825ac3d361f5b0fed834ec1356166b054d82aec2d560c1b04b19837d7812a2b90f4a82294153e85711bc09d17cfefe1fbb4994827ec3b3209310bc88e3b345731ebd2e5f95044fc3e57fb055987854e96a15bd04e9732e63fdeb4b90fdda52e3697309fb0f838dadb29730bd91ea0792e63b661fff545c85bcc13ee1f4f0eff858b41632f520d45cc7ffd71b2a0b90fd287adc161e095f760c9827b41731fff6f9c87bdc2e9e8c190aff77ce63ffe8f39047b8793d34321efec79cc212c160a1605060085925c67209910ac882e043d4aab3953ec87eec13f60a30d59cc28c42df609fb0add87eec3e2eced962ec78ce63ffeccd9591c8213c189e166f0aaf830fdb9b21fbb04fd87c1c3d4af3710fff87efd0a720c2f4450b7ca30a731fff05529a63c12621e317b94b28e43f865a190fad82b6c12961f4b057587e6c18760ceb0bcd85cb42c3ab6390496b2865cc72093532a58227b6c731fff40b88227dcc730c017654b286413761e210add8291c194e1eb906ac829d394731fff6fb8987fc12fdb239860085925f9b20cb1055885ac43f921ff7064785e0418821ec90ae4bef642b1e1ea5521c8b00415ae1fbb53ec690e61466a3d12d0c87d6c19b6094b0ba5829ac18d6173b058ca9f643f760afb04fd85c9c2c2e0d175cc8824c43c620abd0fe8830f4cdfa1791067c8342c3baa09b90b3982d94e145a7d98f2385e9c192eb570fdecc7a34163283d916008235c19ae15bb05dd875ec2df60cfb0498878c419a251bf0fe860f67cbb20925045282a943c1e1df757d08f9f42c0e0bbb05bd85f1cfcca0cd0f2ece1764179abed8e2ecdb07d23b185d98fe187a95ddb291d90fdd82bec13f617270ff38cd843c626afd138d64766137a16a70bd38cffc191a1643053a6fb6682c2dad93735877dbddb3ced90fdda1b639db309bd0f2385e9c192e6c1f0446832342d721db52e0f61b662ef609fb5990824c3b5b31f891f3e8281c2c0e1e070add82eec3f7608fb05bd827ec19a21e31646c87f43f9b39cd9760c98c7bb9b317bb426c673661a1e0caf0ecfba66399b31fff041b85adc3aeef0c9760c9826dfa421fc34f34613662f4e0c9764cc6e3663ffe1dcd446c858b4189da8d9c87885ae391b30ba570cc623662c0a1fff486c858b412bd90d98fffbb6642c5a1eff0ebb82ddc109e166f0aaf830fc185a084b0fdfa8e650eb20925055282294185e9b99044f61d678f329399672c6ed6610020a490fff8eec50b320bef7aac825543eca08e50564859cc2bba5eb50469834cc2c665c896f2495fbc2b025a1f056087613eab316950f52aba4417b216b90fdd8291c15ae15bb0ae38209c110a790705a9b05642ce663290f8582cccae4274192bf79687b82b31db30fff877cc3d2615f3045987f4c103a097ee72cc200414921ebd191090584704277fb5ca497a6c2bb61ddb0bed8252c1a961f4b056585dac3fb616eb055d8306c160ae7991dd88207483e21fe50b4abb484b9121ea5574887eec3e0e1ec70fcba41659b3216732fe187a4c14ba1f330ac282b2413a67bb3064482f043ad20b4306a185e842b0190598b2487af43ffe1ee3068582eccc6521e1525c98564c17de1e290fbe82f642c521e4305e8991fbcf331fff7a54830bb8f331fff044faf324185e1da54dccc2c15eb31eb998f838221d97331fbb063d8325c67fe6c1f3b1164e67ef925a18f1ccc7ffd8b31a399869d85cec1296174b0aed8336cb43277faf6ccc7ffc2c5a15fee6ccc5bac16766dbefaccc59255d22d8a90fdd87c1d114222d2e2cce74a417dd85998ff18598c2ce61e15631482553d333) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x171148326d9962c921db30f32825942aca0b9f0fcfb96e42bda17110582858b5308aaea50fe187d6c19b60adb04a585d2c3e961dcb053582bac2fd60cbb0695831ac2e760ceb1dd8ac1942c3e15a55748917dc3f7609fb049894624148e16470add82eec104e3e43041c90f5c1049b065fd92af694b91190658fffb8695ab4a9845575287f0c3eb608db066d82b6c2db6094b06a585d2c3e960ccb0fe582bac2fd615db061d832ec13361ebb069585cec19d608cb1dd8ad694113eae910fddb05c43ffe80f10fdf82f3576b1bda5cef4a8ba42d2a0815050a826e42ce61e9337f46d6961a3aad24ead2c20043d7a17d5061a824043e021e1f0fd88764c135a1f9b042d8252c1a961e2b0f65820ac77624032f0d2c7ffdd732c7f967528eec41a56174b066dbda955d4b5a194c2273a963ffeb6a57b52f0c94187db6a5cc2287f0cb4321f5b046d8336c12960d4b0ba5829ac2ad6173b0fffaba443f7609fb6192b0a9501e21fbf05e6a4e63854b1fff05f787ffd994ae3990fdf830b5080a8324e652c7ffc3b9a0bcd4202b99c43f7d94a584de876cc3ffe1713044985bdc169e0cdf0b9f877fc125e0d1d0bbf8212c154a98450fe1968643eb60cdb04a585d2c2fd60cbb069585cec7762d725060fbdc97e48a1695739275c96ca0e0bd9546c79c96e8a61e150b3985a4cd53dfb258fd88df9b764b1fff759282c643bfdeb258fffa2c9416321f7ec592c7ffda64a0b190aaf74c97a1e2698ec992e7495c64beb9963fcb0c97a88afbf8c192c3004137ad6710fddaf5a33a4b5efd0fe1ab4962c5acd258b24aba4523e21fbb04fd87c1d11d1e5258fff85c25a24a99250551823fd148a1efecc92c7ffd824a15b70f878267c187e1e3f71a2744963ffe0aff0bffa29142bfdc1258ed987ffdb44ae2254f1277896190ab224cf12c7ffd884ae4b90af682a742e3a1d7704278257c2abe097f0425a1b14190af4457612768963b661fff067985bdc169e0cdf71a2877fb644b1db30fffbb095c44b1ef30fbb8593c16be09ff054eab1141096c844f612c7ffdd732c425725c82a742abeae916c5487eec13f6b824e212c25dc2f1e1e5f72226e0963ffee4b90af682a742e3a1d7704af825fc10968dc50f4a876543ffe87c567e283434d83e0a970b3d829edcce2f7c4e7e2c7ffdaf8af7c58fdfadf16179afbb8ebe2c30b5f4e252f30add8291dff4187c58fff87f0cb4320c230fad8236c19b6094b06a585d2c3d560a6b0aed855ac3d760c6b0b9dbfb143ffe0bef04dca03c4b59e09630fdf637163ffecec50fe1968643eb608db066d8252c1a96174b05358576c2ad61ebb0b9db871417deb8190fdda03c53d921fbef0e2c7ffd5d221fbb04fdbfb17f4c21dcd05e68ac6c3f7e15bb7d3873b163ffe44172001830ec12960d3b0b5db341594220beec362c7ffc113e08a50ec985d941232d4c505f7acb148006cd04d962d68643eb60cdb04a585d2c3b960a6b061d832ec18d6173b0459826e43ea616730f31983acdfd1d4c5840082925d68ad8a95d08968643eb608db066d82b6c2db6094b06a585d2c3e960ccb057585fac18760cbb0f2d834ac2e760ceb0465bec85a14208b32e44856043ea615850b3987ac410e21e63060585e2415921f2d0478859a4e249eb458b69822cc1876094b0fad834ec2d765a19650878d17ba8a0a9d4122ba915c9721fdf6e2277516125e082f04e78773c2b9e16370efbb92e4109615ed068ea06458c8a0c8504528764c1632162d0582a27e4b4321f5b066d8252c2e960c3b065d85cec11661ea5574887d4c3f76167304fd8249c15ae1df30f31983ac12622c010be79cfa5e321c6458b6785695f08ad4450582afbe3348b1f110b177a9162c920c290b1ba2916153ae4b8f922c292412aa0ce5057282b242ce609dd7a24609162f6e0a8f045fb3113b88b16ff7222671163b266d92f622c2fd5c0f1ac45e150ac3c3988bde19054e8773be88b1ed575cca2283a88b09d563fc8b003c88b1fff0fc7b09e43efd84458fffa72a3f08b1ed575cc88f03b08b15ed7fdc66116154aef84f422f811554f1a8458f88877db908b0bcd5a3c621161632162d068e85c44160af8e8f022c3275bc31a0458fff87afc13be15bf0b5f87a3c177eeaf8f7c2c28cc1096f9496142b5e14177ea6f8ebc2c26f43b66cd85060185c4c112616f30b8882c642c5a0b05725c834742efe4417061d8252c1a7616bb0f52b2844183e650706138289c17761fbb0eddad2e39b0b0c0104debc614146a16350f1a82e7c108216410b7e877f5dd221711058c82c143d4a311b3ff48247be30b8199068e859243b660b050b8882c642c5ae00504b2855943aca0bc904798597c882e0c3b04a5834ec2d761ea5574887eec13f61ec70fcb878c5650aca110b776aa163d7a0cd30fa98d4543ef9b28585ec85fe43ba267bf1f8d8916b850b1fff0eff8557c147ecb29058285c455e0ae2050fad8236c19b6094b06a585d2c2fd615db061d855ac1a56173b0b5982acc7762169304c987a942ce6170b0ba98234c17c609553704821e55d2216f90fddaa01417ddaf05858285c451b72e2056d8282f6c2e96163b0b5982acc3d7a2f6704c9987c3b60b1fff0b9687a95ba0a0d3b04a5830ec882e16b33735825fc3b261dcd044faba443f768904ee82c7ffdf40a097f7a82b341770321fbb54027d416180209bd0fff82fbc66424c1f0ee68227d120a1fbb0bdd8791c192e33ff360fbb5a3120b0c010f5e827ec3c62a40504dd829ec2b76167b05238769c152e6c1f0b5c87ae414c21d9928678790c19ea1f7d0b868264c14c609351b727e81614daf0050f4e830ec14761de704a58352c3f76096b0b3587a951809e2058fff82b54d31e1f0775cc87eec113e0c97204d9b07cfb1e0beec602c7ffd500a0bef199087735080aa4058fffb59c51009840584dd829ec2b76167b054b9b07c5635a8058fffa03c5100b77fb0fdf7c0162d660ab339f88837b200b0cf7447c7801610960aa517b88d7ed17223bb16dc882d84160ae7f90b6a8b004d72e) (ReplayFast.packedGroup 6 0x98b58b24830a41a6e9004e45ac212c3ffe9f3506988223c2f1e084f0b27be5242d1e162d6d3c9138d18699f358600859243ffedb3505a0820a4106e1ff706278253df2921e8f6d3c877dd766b0aa57d6a76cd6137a1db30fffbd4d42ffa1ffd0f79855bc13fe0b197ca4856fc2c5a8c35049282a94194a08a50b17a6914153e0b056f127d4d63ffe993504bb831bc107e1f7f0b7fbe525f26b16bf5d2aaa9e534a999358fffa28d5186a0925609a87abc2cdef9490ad7b69e4154a08cee09af98d55c6a1db734cd87eddb4f20aa5051b6b8d71c6af9495022638d617ead634fb1ac2c142e22e324eb1ac28cd34aab654f31ac7ffc3bfe0a3f659482fd414669a550652830bc2e220b054f12628d63ffe1dcd7e90a70d5046acb290616a81e43f7d82358b16828b5f292c579065f670d63ffe166f7ca4858b42b5d8c358fffa60d5806a0bf70f57859bc2adef9490ad7b69e414669a550467660d610021fff0440876dc3aee1f770519be52534aa8429501af69e4146dc035ffea8223df5a9ffd58400829243ffef6d50af69babc5ee2dad57d6a82cc411620d0f04278593c169e160104a4aa05416320a9d0ec7857dc9832518520019105cde0e1795061d828ec16c2094b06a5821ac1a7616bb05e5859ac10b68ed50f468294482c26c3f5f6a8303c13720905133b90564bcb29ed535e085bec2b760b070f52876cd4b12fed50af2857cce1460d0b19607fb56ffd2160edf6ae6984a70a0be2cf6ac5eec3f764ecf5a6a8303b1dabb7c504c77db563ffefad506878213c2c9e0b4f7ca4b79e5b5a9fad58519bab5375ab0bf56c2276b561466d829756ac7ffd71aa0bd506478767c3fbe0c3f0f1f85cfc1632dcd505fa830742f9a5bc2ee6ac7b7db4f2162d540a8573c17be081d726a6d35657be0c3b04a5aa843c9ab1e39058285c44c63e1ea57b326e356137a1db30fffbe525bcaa1e397eaa85ff43b4617a30f79827cc129e09ff0adfabd542e22162f05d282c15ca49af558b8882c642c5a0b0563aa875fc1a3ab0f105e6bb6e38eab081d220b830ec12960d3b0b5d92b9c18fef355650887fbbe6ab80f1058a82f643f7617f90bdd82b1c680a66fafeaac7ffd5aaa1e8f0f5f85afdeca9ad558fffbd554189ebe54faaac30042c92be55055885ac410521f4f058285c45c97215ed068e82e3c882e1ea5061d8252c1a7616bb50aab2844141da15585ec99ecc104ecba106136f95734aad654ef2ac7ffc151e0a3f069f8277d34aa8244fb2ae6955f091b6558b88b8d13acab1fff0f1c85c45c68a0c2f05d282c158249ba558b7fb10942d7d9a558400859243b661fff0b8482a95b92a159d0bce825dc18de083f0fbf823fc2dfe1d730b5fba6642bda0d1d0f3fa3a65cb2a35fb220bbba445ee2a9712001a2e4556520c3b051d82d8412960d4b058c82c141156086b0bb587d6c1a7616bb04d5859ad43525c890f52aba443f7609fb0ab38765c12621e310bc882b45b72a99150fd89687c19424f9eedcac200414921ebd4acab7654b43ebc9506508220c2d1209790ed885a5415ca0ac95c8a85da3bb2bcd950ef7aaa14bd1261c8e6caf4a543e46090d3bfd9365c2f7d9595e508826e3cb2b1fc304118308cb432ade90fad8236c19b60adb7bf48252c1a96174b0fa582d843d4a1eab053582bac2fd60cbb0ed5855ac1a560c6b0b9d833adaaca3bb12e44bec941632162d0582aba443f7609fb0498878c42f220ad15e4abca55ee4a09b8f94af4a543df21deee94ac2f642d720a470add826eccdf66e5f0bdf6f2575bc20800ee4ac7af43ffed8950abe85ddc2ebe093f05ff87bfc137ea919068e87a9416320b050b88a4c93b12b08010f5e87ffdac2a1f19044c8326415321e37065787abc2cde1f6f0f0085c042b5edb157fdc857b4507e172f0ad2b9c5416c2f8456a229a79bce2b62010f02aba443f761f0711e0a3a43b62b1fc3518aacc5477621e2b04a582bad3889b315ffdc857b41a3a99150fd768c562e5e15a5568a85c458d4215ed068ea94543f5dad158af4a7924160a17116350858b41a5e0d1d54fc69457322a172f0ad2be115b229b91584ee859cbb22b0b0556926645614929c450fd88764c15d616eb0f758252c1a960ccb0f15834ec10560a3b052d85a24116616f10fa9879b415921673062e87ab3ac2b1fff740a877fc3aee155f051f87afc3c72b8152d0c87d6c19b616db04a585d2c19961fcb06958232c7762ac1505b0b92e42bda0b050f52aec9520c9ac15c60ab6055bc918c158fff8227c2b4a0b050b88b92e5d732c7f95d92857b59d49b815cc22b60562bda171146dc7a0563c728814d40ac3475ad42e4b8c40ac20041492a1e5064885a442d6e1db70b7b828041a021fb7058c858b4160a1711318f857b41a3a167756f285e543d4a93e50fad82b6c12961f4b0f55829ac15d60c3b06759105d23ca0c2306429e01327cb5a192591878ec3e9615cb0f708acf42e6ea9f924a97b7963dc24a62d6f2c7a9533ca5a1925918bdc43c761f4b0ae587b842b122b3d0fd885cdd53f208b6ccf2c7d6c15b6094b0fa582bac19d6d1915f7ca4796116e4cfd7d9268796137a1db36b728300c2de60bbf058c858b4160a17117a90857b43d4a94a4eb72c2c656cca0c0104debe394146a16350f1a821042c8216fd0efe8277dbc3250530b88857b5308aaea50fad8336c15b6094b0ba587d2c3d4a1dcb053582bac2fd60cbb0695831ac2e760ceb188d8eec560ca091efc72e06642bda9845575287f0c3eb608db066d82b6c2db6094b06a585d2c3e960ccb0fe5829ac15d617eb061d832ec2ad60d2b0b9d833ac11963bb10f5282c152acaf665068fb799523e20b616850857bcfb1e0bd9058a87eec2d720ad705238b0042b761dd50ae38209c16ca08853c839d064cf660b530478822cc2d0a1688eab2f3784100195658ad2bd995bcca0b6150b2857bde99209fb056b8b005b1121dcd0f18824c4563615bb05e69b29c197da165bec782f65c2927c01058aaf6e3bccb08012e7d826243b6217b1118d9e48beccb))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xc0505028333c165e0b1905d2834455322b328f406c3005401a0b41064785d3d6feaf9490f47aa115c971a00d8fffb5fd42bfe0c3f051fadfd4185ecff557fac2fd59651cff58fffa36e416221ebedbfac5c25b3e9d7f58600a6fd412820bb70f7bb6fd5f292da79043b76fd71bea1636cdfac3004137ae3f505ea828d42c6a0b9f045fbe525ac31e3f5dcfaa0fd587eb173f5efa60fd77beaf94905df6f7d62c0aab74eefac24dc3b6e09770fbbae7d508518df58fffb67d4176e0c8f04d787f7c187e1e3f0b9f8581518e9b9f585fabfee3b3eb1ea574fa667d62c0abf74f4fac581593e9a9f5fca485afb93eb1fff5fbaa07d543ea0aa3047b8793d3ee9a1f5c25a87f0dfde981f5867fbedd3fdeb0c014f7a82d05bee99ef584de876cc3ffed8f50ffe8768c2f4609f3067b827fc1096f9490552968642b7e0cdb0ba5834ac7762a2f50b16b3dd42e220b05767a88f644c81a2f584ea8575571ea162d4d7485c45c9eaecf58600bb2a413f61fbb0f2385e9c2d72ef411380793d63b760bbb0b639edad3a521feedc7ac2f3535d1d8f5851987ffd61ea0b770425be524154ad894d87ac30041096f94905528588d102a087704a0b41e37eeb1d6f733477dd6129ec774cfbac24fc17fef8750f7f73dd618021ed56bf487eec2f761e470bd3950acabfdc775fca4bfee43d1dfb758fff855dc3f1e1f7f0b7faadd786ea09770bc7831bc3fbe083f047f82bfdf292f8b4e1bac20056aea098105fb87abc2edef9490ad7b69e4119eec455c5a6d5d63d7aa2750ebe8584c3c260913057b8353c15be1f3f54babe5243b7da9758425a30642bda0a9d068e878bc16fe0aa50459830ec2c76093b04a585d2c19961e2b0b2d82f6c2c5665eb05b0bb66416320b050f52ae9d59a4a1fc304096e9d6947e0bcd053f98a5d1542ae910fdd827ec3e0e17270ff3bc5a43c61a2758400a31d411020a810edbbe5243f6e0a330425a695540698c758f5eba1d412fa0a4f049fbe1d4145ef9496d3c826fbf0ebf94904dfae2d4193aa918f43aebed41a1e1d9f05cfa12d57f6a17097ca487e7dd08a084b0b1182a95adc9bfb584e7be5243f3e0a9d72dc6bed72f6a0bf56c14be52417aa0a23595a65ed610020a495eda87a04166217310447858041602168f425ab4ed42bee0a9d52e8b92e3a76b1e3961da8252c3eb65a18e1dac5b2c3f96d84576f26f6d79b6a0bd504efba1141096de54e6daeaad43f86f6b50f6fa0665736a17090f1c8212c14660aa550f26e6d6179e0d192d0c8212c174a1f5b046d8336c12960d4b0ba5829ac2ad6173b068882c15a1c22c01059e8235c4cee15bb158d857bbed6bd6b54422a0663ad6bffb90af682a74c6560aa504258588dab4a0b19058285695ecc9aab5c25a87b7c1096bb355b2a6cad63dbe0a330425b62d5766a08a50492832942b9e1e1f068ca92d42eaa09d506258b0050e220ad71c2f87eed3fc1a4b5858285f35b51184b5cc5ab22d3f16b084b7c9a6e2d610969a54ec5ac212df5a9) (ReplayFast.packedGroup 4 0x1f5b066d82b6defd2094b0ba587d2c16c21dcb053582bac2fd60cbb0695831ac2e760ceb1dd882c642c5a16055832832dc2b4a93a0eac6c30042c921fff494682d04156216b1041b8323c189e1e4f04a785d3c3e9ed28d054e834743bee0b8f042582a942c0a84b52d0c87d6c19b60adb7bf48252c2e961f4b05b08772c14d60aeb0bf5832ec1a560c6b0b9d833ac7762b0650f0782c142b4aa1557b928283ba51bf9490f4764a37851a0cff0b02bedd3851b1fff4e46828fc1a7e08bf5efa672363ffef30d7a468284d7bea15fefa46c7ffd7e1a1eff0eff830fc3ffe1e3957fa87afd311a0b056846662363ffe092505d285e94185e084b0b02b7253a11b0a330425858143ffe9a550617a11153c49bf0de1fabbc342deebdf4f786f3c342dbebdf4e786e6c35f292160555ba82efc125e0c9d5c5a69c369ca641592f2cafa8458026c1f50b466c36153af94904df82efc2c0abdb4f986c26f43b661fff0bfe82a8c3b4617a304f987ddc3c7e17ff04ff82c65ea1a0a9d4f06a9be3ea1b162f0b02a12d5f29215bf068e858b43afe084b2d0c82a943eb60cdb0b8882c141296174b0bf58576c19760d2b0b9d8eec5ee4a1fef79aaa7b2418fd9e0d854e8288c2b7dae0d84deb77d5e41a1ffd040182a8c19ee094f0f1f85ffd6fea162f7ca4856fc16221e3905d282c142c0ac124f906c7ffdb81a15770fc7829bc3fbe083f0fbf85bfdc432a9f4ee06c7ffdd01a0b37040785abc135e1e6f0477afdd56fea)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x96f0ab785dbc3edef9490ad7aadd4180a0a05052a859543f2a0d2f7fdcb69e42e229c35058c857b41a3a08cf538687ebd322a61d0e0a6c29243ffef64d069882324186e17f704278593c169ebdf4fb26c7ffd309a1fa5055b87adc161e0aaf04cf8567c3cbe095f0eaf82d7c11be0cdf5926be5242f3db24d85fab69e43d9e0b190425bf134b432944cfe26c7d6c12960aeb058c82a94160a17115a2685695c649b44d850f87ec4bfd9944ddd6a910fc153a1ecf0552b61342b4af634ec26d2c7c143d984dd706857b5609a093704d7823bd33e9b04d8600859243ffed58d04a08224413221591061482edc16ee08f7067b87bdc13ee88f94bc6be52410ed978d854e834742c6e1e77042582a94b432) (ReplayFast.packedGroup 1 0x10021ebd0fffb0534130217190f8c82a643c6e0d3705fb87fdc115e0caf0f57831bc2cde))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b72 : f 72 = true) (b84 : f 84 = true) (b91 : f 91 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 79, 85, 90, 110, 113, 121, 123, 145, 169, 183, 193, 206] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| neg 72 ||| neg 84 ||| neg 91 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 183 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h183 : (2 ^ 183 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h65, h79, h85, h90, h110, h113, h121, h123, h145, h169, h183, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 183/2=91 by decide, show 183%2=1 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R2.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b39 b42 b45 b55 b56 b60 b61 b72 b84 b91 b96 b103


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 61 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 61) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 61)) (b61 : f 61 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [122] := by
    by_contra hno
    have : (pos 61).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 122).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 122/2=61 by decide, show 122%2=0 by decide] at ek; simp [b61] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R1.H2 := by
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
  have result := Packed33Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L2Data.link m sz extraU0 extraU1)
  have b61 : CertH5.Sinz.extAssign p w 61 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (60, true, false) (by decide)).mp ⟨i, (coord (q i) 60 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b61


namespace Packed33Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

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
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R0.H2 := by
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
  have result := Packed33Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L3Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b32


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main (Packed33Bank.R2.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof) Packed33Bank.L3Proof)
