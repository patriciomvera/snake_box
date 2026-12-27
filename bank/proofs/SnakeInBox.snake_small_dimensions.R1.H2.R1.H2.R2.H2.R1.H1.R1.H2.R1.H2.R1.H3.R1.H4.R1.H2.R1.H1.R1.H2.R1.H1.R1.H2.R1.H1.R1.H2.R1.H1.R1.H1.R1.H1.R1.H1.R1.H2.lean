import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(59,false,true),(59,true,false),(45,true,true),(7,true,true),(31,true,true),(55,true,true),(7,false,false),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,false,false),(59,true,false),(45,true,true),(7,true,true),(31,true,true),(55,true,true),(7,false,false),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  (∀ z ∈ ([(12,true,true),(59,false,true),(59,true,false),(45,true,true),(7,true,true),(31,true,true),(55,true,true),(7,false,false),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(12,true,false),(59,false,true),(59,true,false),(45,true,true),(7,true,true),(31,true,true),(55,true,true),(7,false,false),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (12 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R1


namespace Packed34Bank.R2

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
  (∀ z ∈ ([(53,true,true),(12,true,true),(59,false,true),(59,true,false),(45,true,true),(7,true,true),(31,true,true),(55,true,true),(7,false,false),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(53,true,false),(12,true,true),(59,false,true),(59,true,false),(45,true,true),(7,true,true),(31,true,true),(55,true,true),(7,false,false),(41,false,true),(52,true,false),(47,true,true),(41,true,false),(42,true,true),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (53 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R2

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760605869319544422404))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 118482109704489460334379140)))) (.fork (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 81000834017453136196747268)))))) (.fork (.fork (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)))) (.fork (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81605370723245044522893318))) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 120294539230241169366663302)))) (.fork (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 83418980732527781374738436))))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 31337759301641) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))) (.fork (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))) (.fork (leaf 10537361555) (.fork (leaf 14698127515) (leaf 10671579283)))))) (.fork (.fork (.fork (.fork (leaf 10671579275) (leaf 14698143899)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 88521223397517)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 121506572230797) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785))) (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603)))))) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528088969221) (leaf 88255274378863047984037892))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 31338833158153) (leaf 57728185999369)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))) (.fork (leaf 128104447402121) (.fork (leaf 128104447385737) (leaf 128152926073696271925018760))))) (.fork (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 59927477723179) (leaf 59926403964941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59927477723173) (leaf 59926403915789)) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 103915460059301)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 34637770743823)) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585063)))) (.fork (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 1482805)))) (.fork (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 34638307680279) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 135802505322675)) (.fork (leaf 100617327796375) (.fork (leaf 135801968418983) (leaf 135801968418967)))) (.fork (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 94300641405253634983526424) (leaf 136902151184567))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 35738221912093) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))))) (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 192) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (leaf 4362575929) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 42336097181701)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 136617030250594996665729156) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56630687948871) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (.fork (leaf 57730333745223) (leaf 57729259986953))) (.fork (leaf 57730333745161) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 110514274869385)))) (.fork (.fork (leaf 128107132035271) (.fork (leaf 128107132035269) (leaf 114912455598217))) (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59929625468997)))))) (.fork (.fork (.fork (.fork (leaf 59928551661581) (leaf 59929625468941)) (.fork (leaf 114912724033677) (.fork (leaf 121510062301325) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109789777520525452))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61029271330887))))) (.fork (.fork (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 122609573945543) (.fork (leaf 114912858267791) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 140244250521373594172883088))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 121510599237781))))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 134704470204565)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 65426915254343) (leaf 48934106488855)))))) (.fork (.fork (.fork (.fork (leaf 65426915254295) (leaf 65427317907527)) (.fork (leaf 52232641372183) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 103367511432038389123694614) (.fork (leaf 122609976631495) (leaf 135804116164807))))) (.fork (.fork (.fork (leaf 118211661586583) (.fork (leaf 142057860575698924233867414) (leaf 1777753))) (.fork (leaf 53332287348809) (.fork (leaf 53332287348761) (leaf 53332287234073)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 140202699579599) (leaf 144476007398866557538582686)))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332555800657) (.fork (leaf 106390194929471083827036192) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328745918563) (leaf 59930162520133))))) (.fork (.fork (.fork (leaf 59930162520101) (leaf 55531981545509)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121))) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 147497805479605312215908520) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))))) (.fork (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))))) (.fork (.fork (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 149311710749391465442230478))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 2023543) (.fork (leaf 69826975162455) (leaf 69826975031351)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))))) (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323383)) (.fork (leaf 136905775554793) (.fork (leaf 141303956299993) (leaf 136905775456473)))) (.fork (.fork (leaf 136905641238745) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599019)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755)))) (.fork (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889919) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4227337)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4276519) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4358443)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4227385) (leaf 4276537))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925))))) (.fork (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4342091))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4309327))))) (.fork (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227433))) (.fork (leaf 4276585) (.fork (leaf 4309353) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))))) (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4325759) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4473223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424073) (leaf 4456841)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863)))))) (.fork (.fork (.fork (.fork (leaf 4456865) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4440509))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (.fork (leaf 4538833) (leaf 4407763))) (.fork (leaf 4440531) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4538835) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4538837) (leaf 4407767)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4407775) (.fork (leaf 4407779) (leaf 4440547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 745507))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 95668786282536) (leaf 98967321215016)))))) (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 14698250284))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 14698266670)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 14698332214) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 13825957966) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 1925187) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952)))))) (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 113263388508236)) (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 13691150412)))) (.fork (.fork (leaf 16309125196) (.fork (leaf 14698528846) (leaf 15772270670))) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211))))) (.fork (.fork (.fork (leaf 1925339) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 1925235) (leaf 1275158531)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 37933755179011) (leaf 78582687194285503361908741))) (.fork (leaf 12644987756547) (.fork (leaf 83022725570691) (leaf 111610833232003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 43433863667727) (.fork (leaf 113811198828687) (leaf 9346855575561)))) (.fork (.fork (leaf 83418980840616371656237074) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 30238650327047) (.fork (leaf 48929945346057) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 88521357615247) (leaf 88859811084653856798556166)) (.fork (leaf 22542605918217) (.fork (leaf 1400875) (leaf 33538124849165)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 25841409253391) (leaf 131177380490088539141456018)))))) (.fork (.fork (.fork (.fork (leaf 33538661834773) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 106115288719529) (leaf 68723839311925)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 55530505183301) (leaf 97926681115941660810297348))) (.fork (leaf 47834057990151) (.fork (leaf 40136939708425) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 51132458639373) (.fork (leaf 100344827885064449117683724) (leaf 52232104501263))) (.fork (leaf 53332690051105) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328209031237) (leaf 107598678076773038304034852))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 140204578889951)) (.fork (leaf 4309251) (.fork (leaf 4243717) (leaf 4358445)))) (.fork (.fork (leaf 4243787) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4342093) (.fork (leaf 4243813) (leaf 4260201))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4456951)) (.fork (leaf 11677319187) (.fork (leaf 13825630286) (leaf 100066832859176)))) (.fork (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 112162400469046))) (.fork (leaf 113261912113206) (.fork (leaf 37716295688) (leaf 37850546188)))))) (.fork (.fork (.fork (.fork (leaf 38656098346) (leaf 38924746820)) (.fork (leaf 39193231434) (.fork (leaf 40133034092) (leaf 4964915)))) (.fork (.fork (leaf 41478251061) (.fork (leaf 5145195) (leaf 5227125))) (.fork (leaf 5309055) (.fork (leaf 5390985) (leaf 5472915))))) (.fork (.fork (.fork (leaf 45639508545) (.fork (leaf 5653161) (leaf 47116083781))) (.fork (leaf 5833407) (.fork (leaf 48592659017) (leaf 6013653)))) (.fork (.fork (leaf 6095583) (.fork (leaf 6177513) (leaf 6259443))) (.fork (leaf 6341373) (.fork (leaf 6423303) (leaf 6431319))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 43432789794823)) (.fork (leaf 88520954929289) (.fork (leaf 88520954912905) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 134702322573477) (leaf 119310502125705))) (.fork (leaf 119311039013001) (.fork (leaf 139639713815582235803828366) (leaf 121510330671253))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 119311441666201)) (.fork (leaf 140202699579551) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 4292877) (leaf 4424069))) (.fork (leaf 4456839) (.fork (leaf 4522395) (leaf 16643981323)))))) (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 136349643374616) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 136350717116456) (leaf 136350985551916))) (.fork (leaf 136351119769646) (.fork (leaf 136351522422836) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 136352864600136) (leaf 136353133035596)))) (.fork (.fork (leaf 136353267253326) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 63, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 7 (by decide)), (sz.holeEC 9 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.scInitC)⟩⟩⟩, ⟨⟨(sz.scIncC 1 1 (by decide)), ⟨(sz.scPropC 2 1 (by decide)), (sz.scPropC 3 1 (by decide))⟩⟩, ⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scPropC 5 1 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 7 2 (by decide)), ⟨(sz.scPropC 8 2 (by decide)), (sz.scIncC 9 3 (by decide))⟩⟩, ⟨(sz.scPropC 10 3 (by decide)), ⟨(sz.scIncC 11 4 (by decide)), (sz.scPropC 12 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x6ce02ce866741338033a1e9d83a701a74353a0a9c029dc3938193a049d044e004ec3e381e3a071d0d8e058ef018e0e8e834740a38123b008e0f0e838740c38343b828700874383a0c1c041d8207000743fda0fec07edf0df605f680fb43bd81bdb02f60cf6827b403d83ddb83bb01bb435da0aec02ed873b033b409da08ec00ede1f6c0f6d03b686db02db6036c1d6d06b6815b025b700b60f36839b40cd834db05360136871b418d808dbf0436003687eb41f580f5a1bad82eb00eb43b5a0dac05adc3358135a01ad0f560756c0d58355a0aad01560e56f06560256822b401583e5b0796039686cb41658065b874b034b40a5a092c012d878b038b40c5a1a2c0a2df01160e16830b40858105b00160fe683f340f98379b82f300f343b9a0dcc05cd867302734039a1ecc0ecde06cc1acd056680b3073360ccc04cd0466803307d3707a603a686d341698069b0ea606a6815341298029bf8793039340c9a1a4c0a4d0126c3898189a044d04260026e1f8c0f8d03c686e302e36038c1d8d06c6816302637806307a341d1a068c1a8d82a300a34391a0c8c048dc1118011a1f0d07860386c3618161a030d0e860686f814302434021a1e0c0e0d818306834141a020c1c0dc1818081a080d00060ffac1fe80fea1bf505fa01faf0efa06fa817d433e813eb00fa0f7a83bd40de835eb82bd00bd439ea0cf404f5823d003d43eea0f740775f86dd02dd406ea1d740d7502bac12e802ea1e75073a033ae1a740a75013a871d031d604740875003a87ed03ed781ed06ed4176a03b41db5836d016d4336a09b401b5c3d681d6a06b50d5a055ac0568396a0cb5025a045af802d07cd41e6a07341b3582cd00cd43a6a0d340535c1268026a1e35071a031ac3468146a02350e1a061af021a041a800d43fa81fab03ea0dea82f5407a83bab83750175433aa09d401d587b503b540daa1ad40ad5fe02d41cd5066a81350235401ab0faa07aa81d5436a816ab80d5075541aaa055409558055079541caa06541a55e0a5402550e2a831501156085400550fca83e501e570dca05ca80e543b281b2b02ca0cca8265403283d2be0e9406950d4a82a500a561c940c95024a8225002570f8a078a81c543628162b018a0e8a834540a28122bc02283c2a0e15030a0d0ac1428042a1c15060a020ae081400150ff283f901f961be40be501f2877903797e05e419e504f2807907b941dcb03720d7282b9405c839cb83390139411ca00e41f6583d901d9436ca0b640365e1d640d6502b28259005961e640e65033286990299701320e328319408c810cb00320fd283e940f48374be0ba403a50ed283690169619a409a500d287a903a9703520d5282a940548394b065202528229401483e4bc1e480e4a1b2505920192c3a481a4a052504920092e1e240e25031286890289602241c250612810902097f00120fe283f140f88378a0bc580f1077141b8a05c419c5c1388038a1ec507620362c3588158a02c50e620662f02620462803143e881e8b03a20da282d1406883a8b835101514128a01441e45839101914348a0a440245f0e220622811141088008b0fc207c281e143708170b80e1076141b0a05840985806107a141d0a06841a85e0a8402850e42832101216088400850f8283c101c170d82058280c143a081a0b02820482804143c081c0bf03020d02828140408380b060202028201400083ff383fe01fe437f20bf803f9877e037e40bf219f809f9e01f81ef9077c81be06be60af802f90e7c833e013e7047c007c87de41ef00ef30dbc05bc80de43af01af3e0578097900bc879e039e606781a79053c809e071e7063c023c821e400f03f7307dc03dc86ee417700773c3b701b7205b90cdc04dcc03703d720eb9035c0d5ce0ab802b90e5c832e012e608b800b90f9c83ce01ce7fc3670167203390e9c069c814e6093801390f1c838e018e70d1c051c808e438701873021c041c800e43fb01fb3c0fb037b20bd901ec0eecc1bb00bb219d904ec00ece1ed80ed9036c86b602b6602d81cd9066c813602367c01b03eb20f5903ac0dacc16b006b21d5906ac02ace095801590f2c8396019661a580a59012c87160316781160216400b21f980f9981e606e64173203981d99c1b300b32199904cc00ccc3d301d3206990d4c054cfc053039320c99024c044c802661f180f19038c86c602c67018c0e8c834640a301233008c0f0c838640c303433c143004321c19060c020cc103000321fe907f403f4e1be80be901f4877a037a605e819e904f4807a07ba7c1dd00dd21ae905740174c39d019d204e904740074e1f680f6903b486da02da603681d6906b4815a025a7805a079a41cd206681a69829a009a438d20c680469c10d000d21fa907d403d4c3750175203a90ed406d4fe05a819a904d4806a07aa41d5303540d5482aa405503953832a012a4115200a81f2983ca01ca436520b280329e1d280d290294824a004a61e280e290314868a028a701140e14830a40850105300140fe483f240f903793e0bc803c90ee483720172619c809c900e487b203b2703640d6482b2405903993066402648232401903e93c1e900e921b4905a401a4c3a901a92054904a400a4e1e480e49032486920292602481c490624811202127e00481f8907c481e206e260b8803890ec483620162704c400c487a241d100d130d44054480a2439101913c0910111200890f840784c0e1036120b0901840e84e0d08050904848042078260e0806090d04828200827c38101812040904040004c3fe01fe207f10df805f8e03f01df106f8817c067c609f001f10f7883bc01bc786bc02bc405e21cf00cf1813c023c401e21f700f71c0ee036e20b7101b80eb8c1ae00ae2097100b80f38ff07380338869c414e004e21c71831c011c410e200701fb1c1f600f621bb105d801d8c3b601b6205b10cd804d8f00d80f5883ac40d60356305580158872c419600963822c002c43e620f30073186cc02cc406621d300d31f02980498804c43c601c6303180d18828c404603863830c010c4106200301fd183f401f4437a20bd003d1e1dd00dd102e886740274601d01ed1076881b406b47056801688734419a009a30468006887d441ea00ea3f0da805a880d443aa01aa205518254005443ca20e500651c34a014a202510e280628c08a010a200510fc807c8f03c80dc882e4407203b2306c802c88264403203d2383a401a4435220a900291872403244092208900091f0f88078881c443620162301880e88834440a2012238044078441c2206101a1182840084438220c100411e081000110ff083f801f861be00be101f087780378702f00cf08278403c03dc30770037086b8415c005c3f87380338409c208e000e10fb0c1ec00ec21b6105b001b0e1d600d6102b08258005861e600e61033086980298780980718418c204600861801807e841f4207a01ba1c174007421da106d002d0c3340134201a10f500750f81a806a84154202a01ca1832801284114200a01f21c1e400e421b2105900190c3a401a42052104900090f0f100710818843440144301100e108308408401043800807f041f8207c01bc182f000f043b820dc005c1f86700270403821ec00ec181b006b04158202c01cc1c1980098208c100600fa0c1e800e821b4105a001a0f0ea006a081504128002830f2007208190434801483809007104188204400841801007e041f0207801b81f05c001c0876041b000b0304c000c087a041d000d0386a002a0405021c800c8181200220401021f000f01e07001b01058080c0074060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e5511648b1443d722ef10ba58232c19620ab1047987bcc17a237f105c587eac1b920aa90f2885b546da208950b0f89aa6148a09849d54c300414921e550f228216416ca17f9194887d04186a3fd10b94482a618020a490f2a8fb2412de1e450fcc821642ff2329104cf87d042fca1ed50b948319416421fa91a14823cc2c160cb105e8826142c3e163117e882bfa685308010fb982e2c2c56098106e4859c43ca20ab10f058242c1a160af30f79827cc1a56098b0435823142d1216d50b12835127d930a6511648b1443d72174b047982e2c741122c984008226c15361e9b047987bcc3be6160b0ba587e2c2be60cb10558822e46fe20aa111a4c37243ca2098096a4c30043caa176105f48cdc42bde2e8904798582c19620ab105e88594470e20bc70fe38209c1876093b0b9d820ec184e0bfb05438a62414421f410b888318416b20cad0b0a82bfc2ff2163105228587a53133dd10f2a4c62618020891058887d025d130c010524879541716089b1478825bc58a23a0904278224416221f41041d878ec1876093b043d82f1c16f63bd10b2887b4415621729177885fa41b4a08650bd28267c3cbe1e090f4e833c42f113a0985328bbc419620ab10b288ef44178e0827061d85cec12f60a871bf885aa41b9137f18524879543f520c310b948587c148a329096f8c58f41636171b0f79827cc11960d5b1e784fbc610d20dc89778c58f412160b0b0f79877cc11960b5b1e78c5ae43d720963068185bf4137928f1860085c4419221f41041d830ec178e3b71853a8adc618ba1ecc99b8c30042ef234b11038825bc2e220c910fa0820ec187609bb05e3889c477a12671865882ac42fa2327184a88260244e30a4904e882ea414ea1ecc9238c37743da538718b0582ac42ca23bd09038c200458a235b1047987dcc17160adb18a882d6c3be62db185858ecc26b63163d0b0585d2c2cb60ab104b187f0c15f209bd068182ae275633d3104798582c2e960ab1057c87ae269630801044d82a6c3d3608f30f79877cc2c161f8b0af98ecc619620ab104a882d447b213d318400858f43ee6089b056d8c54412b61ef3046587ae42d720a990b4c8260413b209bc9118c246c2e3608f304f98226c15b60d5b1818cb14462a120318f8e82e227fa3160913e84bf4617ea0cac9be8c79743da527d1854e8212277a30a7506e64af463e3a0d8899e8c7ca41b9123d1869a8794a7ba31ff9041a82fe26ba308590b3c497463dc239d18b7a87c3253a309630fe18308c49a13ed184798bb462c160ab09b68c20042e9608cb047987bcc3ee6090b04c087f44196124d18b1e8254c2d4609a31068c26f43da60a9b0f7987b6a4ea309e90af48372256a30b8b0fc58312c11e61ef30ef98596c15360ddb18a8c58f412a609630fe18308c4ca309bd065187b4a54a30da114c04c94611e60baa9128c7f2c15e61e0a9628c58f43f062f609228c200411361e9b0479877cc2c1615f30458820c413013b918f2a859e418f21645069c4f6461b9217d104c04d646123621610b8d4e6463caa1e150bd44c64616ba172890c8c79543f2a1ea50b49830342e5a0b2d0b744ca4649221e549148c27cc2e353c918f7982c6a59230cb90f9087ae249230d150bfc4e246146a1e529448c5c6c147930918526830ec198d3f118600829243c7a0d53067182b8c3dc60b9f06af8e444109226e106244e44618021e55043d831ec3cf60c3b0b1d85cec10761f8705f387d0418a61f71051a8209248233aa11ac04e0463ee609809408c354c7d421e530b2982f8c11260b3293f0c228c12c53be1843d879ec1876173b0bf382f9c60c135e18f4d897863be615f29cf0c24ec102e3ea098f0c78f4167632e10b9d8799c2ef926e18f0482dc43ee233009970c354c10761e3b1e30830ec127608930f738205c16660be30f294bd86188609bc9bb0c31244ec308f10fa04ed86149208490624878241ae2172896b0c23cc2cb53561866e834b24ac30ae10bf08260252c3093b04434c58611e6091a90b0c23cc13e6089b06ad8b0824cc31659052c8a9862efa16390fa0489863e823c61841d878ec1876093b0f738205c60c33ea10b29481862efa1e6104338f884109127a19f508794a7743163d06158226c137a080316d0c580c3e0935a18b7087f84130139a19f5085cd253430d5b0b6a827cc10d53ea18f2a8354c2ee60b7305994ea865a020a669550c29642cb228a09150c24ec14cd3ca184788348259430c010f1e8216418b228a18fa08c2862efa20a1859d85cec3ccd2f218b0482d826e430c3b043349c8618aa17289d90c26f4564308f3044d4cc86100e0a789190c30ec100d3d2185798796a5a430a490f2a825ec2d0e1729062a82a12424308671f10c30ec10f52e218b518258c3e0a165b0479830aa64430c3b04bd4888610923c218b0485ca258433d410b1e4d0864042163c9210c58e42ef938218f1e87d0c1a86177c9010c22343e1a08751be0c2bd4137927c184008226c3d3608f30ef985f2c1ad6179b0af98223413021fc10fda821d41b821ef90b1149b061002163d044687c344982090304c0821d4137924c18b1e87dcc2be608f30ef9835ac2cb61e9b0f868258c12060afd04de48d062cb609629ea0c258c154635418be1826f24a831fd9053c4e5061b3a095294a0c2124189209090bb885ca25c83163d04b18a10415fa09bd048185c743e193c418b1e8211412c63041057e8a1062e3a088c9820c58f4137a0d03055c85ae410ca17989dc0c254c15a616d306e448e0618fe0cdf06e44b60611e60d6a9ac0c78f416861e430bbe4a606175a0a430b86486062e8609430bbe4ba061802087b0403821242cf217b904a18798471021f409a40c59ec49030d3b0b034e2063c7a083b059d830ec2e7608070f33859e42e86177c9580c2bd43e1933018fa088c062e521e3b1680c24ec16f53501840085f7c3d7e09ff11004c4063c7a0d5305618270c3bf215ee9300c20041b5e17af0b378880613020dc90b798d0063de61f8a9200c20043ee60b8b04c0822fc1b91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fc30b79857bc5db21ed104b78d9d63fb22d210f42830ec3d0e09870403858ec12760a7906bd82aec2d1a2f210b944fed63caa33b5175a8ac54156230f904584ced63caa089b0f4d823cc3be6160b0af982ac411622ed90b188e3e25d6b1e550b1e8b14412de16450b0f858c41b4608b10b05823cc11d61eeb0b26882d63c5a0a03179ac23f41379373586008a5946f2a08c10b1085b4415a21e211228857bc47aa084f181a82e0c58a2096f0b3c8201c2c0e1e07061d834ec2e76097b0b4387d1c2cf609c715724c0d610023665158a82ac4116239f90b90823cc2fe6091091eace754562a0ab11cfc8b1947eb139d58400829243caa0b831628825bc2cf2080706038581c3c0e0c3b0b1d834ec2e760bbb04bd85bec2d0e0d87052387d1c1a4e0aa70ef38271c2e520b6d06768213414da161d0509823d4123a361505a285f54166a21911a5285ba43cbe08b10f988582c2d0a08f30fac87dcc17e63f5904c0877c4174137958600829243e82083b051d878ec1876163b049d826ec10f615fb04038331c194e1e87046382dec55ca084f110a857bc13a21f2906d4833b4542a271505c18b14412de1679050985d624e2b251505588ac562c160b0b0479877cc15b60b5b1f724945613c239f90fb08d40411e60a31170ac582c1161361585c1821343c3a1652950acd2c413c22450910ac29243caa1ed10b9487ea4402a16311a628d292402b08b10b0582c2c11e61df3047587bac11360adb05ad859347dca0b830426823d42c5a1edd14524fb962c7a095304b182a8c3d4623d89572c29243caa2d650b9485fa410921f690484823a4130a0c0d1a528587c109a08b106d182e0c161609630ef982d6a5acb0a490f2a87fa41b520c4894b2c795413aa1fd51832881625ccb391904584d996118216d11228857bc40e22ed91cfc8b1962de608f30f798596c3db631509832c7954574a08c10b68891442bde3f9917124ae9618021e550fa0820ec14760c3b0b1d857ec2e0e1e871a52822c42c1608f30fb98226c7eb22e250f2a8db1462012ca5865482e22694b0bd10b18826142c3d28a584a982e2c15b63f259be8837225e4b0b1d169c4dc965a9221390b288cb14758a084f0ef48a8943caa0a751b1285b442bde3f991a588b89640e237989b12c30043e823005041d4a8964f8a0b1d1de2828f418ba08dd053a87b34178e0cdd061d82bfc184e0bf50f9649f164b8a3bc5848d85c6c11e609f30fb98342c7eb20ab092e2cbb1414ea178d05fa82bfc7d8b1f1d169c4bb16670a0ac69b62c5d941aca0b589d62c7d943ca92ac585ac877e2658b2e79042782fa449892cc592fc82ac2698b0c550b0f4931618020a490f2a82a74610a15ef0b6887b445f0a0bd5049a85fa42e52097b06bd82dec1876163b049d8331c3d0e1e3b0fa088214180208f50b3082fd4130a0aff0b0f833742c620da30458834b42c1608f30f754be167e0a35851ec28212418f633858b1d85f1c76e13d85860082584410935858600829243e82083b051d878ec1876163b049d821ec118e0a2705bd821242e521f690484833a4155a0c0d10424c2162ef225049042c29d42f193f05860082924198e1ec7061d834ec1076097b0b3d888843e8135058b04821224a0b0a490f2a8e8146df209a90bf4827442e52322104dd4e81618020a490f2a879d42c420ad11ffc85fa42e52097b1802c30ec178e2b709ffcc31244e720c7a9bfcc7dcc2de615f3047987bcc3be6165b0f6d87a6c62a125f98b90822c273f308010fb982b6c130231510b908b7626df30a75054e8b3e42c760c7b056389de42f192cf9959c8292269f316dd056e8d4e271f3161f0b22825ba61f316310b0f8591412de2639176c49de618020a4904248312412c20da90fa08274410760c3b04dd4a5e6149a0c490f638f9e61a76167a973cc77a449720a75193c4e9e613e60d0b05584c9e64d7215ef05588582c11e60b8b044d8fce4741220b904b74fee62c7a095305328f4c411e6174b05d58596c3d7216b904b185bf41a060c23067c826f42daa0a9b063989e624d730ab11a588582c161608f30ef982b6c16b630b8925cc304412de0a75105c4c2e67e723150905cc230c5e713f3985c18bce671d20ac7139cc58ec2f8e2b70959cc36ec2f8e09d105d487b325a730cdd051e4d4e61b921ed30625877cc1bb5313992b08200242730be919cc8a1644eb136399a0082a6a4c731e550b1e8254c3ee616f30af9823cc3de61df30b2d87b6c3d362c5118a88258c2bde0a450b0f8af662d4609a311ecc26f417861ed296ecc22c416b61df305854e7662dba0a3c94ecc254c17160adb1238837225db3080104708378413013ad985e385f1c104e0c3b0b1d85cec1076097b063d82a1c75522988906ccf0843e813f598400827843ec2098093acc29d41b9a0bc70be3830ec2c76083b04bd831ec158e2e5904278304449d2096e972cc29243caa0a9d0bc68a96678b232598bf487fa42e513c598600821241892096113b04e16618e616d4942cc79547f3220598fb28213a7f331e5506088de662eca096e93ccc7bcc3db61ed295ccc21cc3da53399984c8ef424733163b063d4f6663e0e163b06034d666123608f3044d8b1445be1319986c4886663de6098a9f4cc20041236171b0479827cc3ee60d0b133848a661236171b0479827cc11360adb06ad8c54261330bc70be38209c1876163b0b9d820ec12f61687061387e9c18f60ac70543898627233160b0585823cc3be6089b056d82d6c606126199eb4857bc6962207104b78e7a45dd21e550fee832c415620bd104a882d446a0208310fe882bfc2c3e0cad0556857d42c8a17dd062a8261273d31fdd0fd48bba419620bd113b44bba62c160b0b0479877cc15b60b5b18a882e0c71d12ce986c4829a4147924e984618e3a614ea0c9d05264c3a618021679053c8296418721f4093b4c28c415fe0cad0556857d42fb93d698600879545312089910548213c7552096f14348369410ca17a504cf8797c12b216150f4e87d042ff20d09049a8212250d3) (ReplayFast.packedGroup 6 0xb329489c794c1a761de69089c30043c7a0d53067182b8c17de0a530f738779c18760d3b041d8581c702735d10fa04a04e1876093b0403878ec14ce167913f1c7d043cb2177c95f1c219c2ef933e3861d87b9a47c7163b04f34f78e3caa16450f2285dba4bc70953048d823cc15b62f9c90f1c898c146232e30f6e89b8e12a60a5d0b2e8d4e265c7163d0b2e837241716178b047982bcc133609eb047e82d342c860a03051649d8e2c7a1eeb044d8a8741459236386898797a7ac71fd90fa04b58e18022d830bfc87d042e0e1fd9061d85a1c3d092e638faa82554124926638b2e82d341b921e6905164898e12a61ea3052e859743da60ddb0ef98312c40c70a3106e44fe8e2c7a17830421826f411360c9b054d823cc15e61ef3048d827ac3db621a30f51883f243470953041187b4c3dba0b4d15914ea8e2c7a177f18418da0c724617830421826f411360a9b0f4d823cc3de61df30b0587e2c2be623229591c28f42c1a0a2c9191c2004106226cd04c082f84156139238400879542cfe37251792820c42c620a310b0f859144786089b054d87a6c11e61ef30ef98582c3f1615f31366826041562176104f0890b416ca084e91e1c200418021e550b1e85d945c06376d047985fcc2c1617cb05d585e6c4bfa08fd04de8280c52861edb04ed8376c3de609f30ef985bcc1b960c4b04c0825e41b9226cd046082ac43e8216c116c1857bc182a1ef894a1c254c7b0616230f6987b7418ba384306e485e2c10960af304f9827ac15d6164d05164e10e3d520b51055885d8414ea3d7d18fe8797c11821695048887e942da93d8386598254a5b071e55041d828ec1876163b0b8387a1c2ff21ed504c24da0e2c7a091b0479823ac3dd6089b0b26823f4137a0a03051687b7453b930838f2a858f41b460aa30f51830b42c3e16451b018246c11e6089b04de8210c2eca167f0418828c46eda2e038b888d8326c0708010f2a828f418ba0b1d0b8e859fc6e4a083105188a29411e6160b12fe8aff43db61ef30b798f7f413012bfd8f2a8f9346a023dfd8460829d42eca31fc92fec59445c9a176105584c7f618020bcd05e3830ec10761f410b888ffb255fb0cb30f694cbf62c7a08eb0f758226c2c9a09bd0501878b251fb080906b44c3f611e628a4907ec58f412a6084304de82a6c3de61edb1fce4cdf64aba095291bec300c2ce53d7d8f2a85f642f2a0a791e0685a1252fb1edd051e834b42cba0dc906ca87bb41ad13a7d98ee859fc40fa08b10b05823cc3dd6089b056d8cd743cc630bc903ec795412a61651066685dfc6e4a373d185e823cc2c160cb10bb08a374453a16450f228326c1536161f0af782bcc3de60c2305a8823e414561f8b0f6d87b4c1b920d9504424c2f611d61eeb044d859347439373d8600829243caa0da30f518587c2c8a28dd0bb085c441922098d065887d042c16083b0f1d823cc1876093b05e382dec514a0bcd0fd48c642487b0801048d85c6c11e609f30fb9823ac3dd6089b06858593419623a1d066087a8c130208a10b168a77613ba28a498eec20042c7a17830421826f411361e9b0479877cc2c1615f30458832c4198238dd86708260251bb359d0bbf833341162160b047987bac11360adb19aecf574169a3a1c9eaec254c5abb1ea31fce4d57611e6255d856d8fe7272bb080104a985fcc2c160cb104888228468ba0a5d0ba687b4c2c5a16db0579827aa68bb095304ee8372418961df306ed8fe7614ba1ed297cec208c3da5379d847989e762c160cb09dcec2b6c3db608f30f798582c2de6329c9acec79541a9a229d044d87a6c485a08f30ef982d942c1615f304278ca767eb20cb0914eca4743cc6163d047e826f414060c03184ec254c6ac209eb0af582bcc13e6178b0b6d87f6c19ba0cb30b5487b4c1b92391d86ca859ca523b08b10b05823cc11d61eeb0b268798c743b20b50b1e4a876140609bc990ec2004562a2ded05908ffb411620cb106608260477ea3aac9ff6c2f442c62360d0b0f87f643d0a1687061d82f1c58592ded8b1e8e5b4156208b10418858c41462161f1bb6823cc2cb609631f7282a8c3db609bd0f7987f0c18ba16f30af78fd64109e3ad9053a82f326edb08010600829243caa1f7305c5826041b9208c10f948f53272db3c6d0518899b42cb608f30fb982e2c4d99266d9f728376c3be616a906258372278db08010600858f419620cc1155687d04755a08f30b2d8258c7dca0aa30f6d826f43de61fc30b79857bc7eb20859042782fe475b21f070b1d8301c585a16789d56cfcb410012aad8400820ec1876080705e38b0b42cf20a79044c8acb411e63f2d8fb9823ac3dd6272d84c0859345d992b2d8b1e87fcc1256165b04b18368c1546161f04de85f643f860cfd0f2f857bc11a21f99045482aa4133e0ba504e24b0b63d1a0c5d05e6490b61002089b064d82a6c3d3608f3057987bcc3be6160b0b2d827ac3f160ceb0f6d857cc2c9a32cd1366832c4198209811766c228419ba162c9366c200410620a3111a44cb3618020a490f2a89144156208b10460837842c620a3104b78587c1b921f291f268258c1706360d1ea6c7d0414761e3b0b1d824ec3d0e0b7b13908d2927c9b2a8d04a94b93618021e5504a985944159a16cd1fda8dcd416420d8119468226c15361e9b047987bcc3be6160b0b2d87e2c3db615f30558822c45db23f590b18828c412de084f0b0f8372416ca230d05c18258c551b1ea31be84ca363caa2c0d05c18b14412de17651b06822c42c1608f3047587bac2c9a230d0b0f8ac361b460cdd049648c3618021fd9053c8201c3c0e0c3b0b9d85a1c138e1e850b30821326c1b0bd10b188587c3fb21e85053c8f036464216869606cac54156208b105e8858c41462161f16fa8213c7eb21f731dfac5bcc11e61ef30b2d87b6c7dc92df58f2a8d3d413aa1fd505b282594694a096f0b43837841876350104dd857ec2e0e1f2915628274269eb0a491dba8596c11e61f7305c58bb641b92096f0f948d9d276eb0a490b1e8258c7dca0aa30f6d826f43de6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1de704e3836142faa16530b418c92a520f0cdd12a5823cc14ea08eb0f7585934145a2763047a87df4109a27ab04e3820e42e761e07053c4c01e14920d530f728279417ca327b05d78f7ec4f5608391ad54f7ee1a460c590b3c8f6643bf139fb984d8beec64f6086f1555828c41062080105248952c11e61f7305c5823ac3dd6089b056d826041b9226cd0b26823043e52172911bd8343c3d3a2e7a91bdc254c13c20ab10f0582c2c15e61df30fcd82d6c19662c32973dc79542fd23f05066e8cb6c1459327b96288d2ac11360a9b0f4d823cc3de61df30b0587e2c2be6352a97ddc228c3d460aa310dd8b1446956089b054d823cc3de6160b0fc587b6c71360cb090ddc200414921e550b1e878f412a6086f134d826f43efa2fdb0f6982b6c3db60ddb047987bcc3be6160b048d895cc2de60c4b0518830b4106226cd06e4828f413020ab10f9482c7411823f590b948343c18aa0a750bf48fc14109a245b0bbe8219c40b60c3b058a85dcc128e173497edc5ccc5eb608f305c5823ac3dd60adb0b268fb6c2e3609f306858876c146228a490edc90f411613edb9c4582c74713622db066e858b465b708f5192548b6e3c7a0d53066387b1c18760d3b043385f9c3bce3c5b0bbe4bd6e3c7a0d53048d895cc14620c2d0418828f43cba0b1d13008230414ea205b0bbe8916c109a0cc70f63830ec1a7617e70ef38f16e16663ea10b898594a48b70c010f1e820342d062260902dc30043caa0d5304338319c14ce1e67061d858ec1276173b066387a1c102e0b3b042682ccc3e820a5506b0836124d37089b054d823cc3de61ff30b0587e2c3db629731c4dc28c47c9a0dc8984dc2ce42c7a095314758b3ac4a9608f30fb9823ac15b6164d148d87b4c3dba08fd13b14a46e2c7a1e3d04a98354c16a617331c0d824f43efa356b13d582a0c3f460a791ed582cca703708010600858f41aa6166304de8cbf43ffa083113d58260418b208c10b3c8e2043e8208070b0387f6418760d3b183982b9c2fce1de70631879cc7d42081304294b3ae2c7a0953044d823cc589528eb84a98228c3d460aa31ab58226c153608f30f798266c3db61643163987b4a6ad70a490f2a858f412a609bd0fbe89eac10720a7918398201c2e660c3b0f6985a1c15b60ddb06c2823cc3be60c5512b98312c2e520a3119e849eae3c7a177d12c988bcc10cd23ab8ff48cb4a7b57080716d5c30ec2fcd35ab853c8f034150939ab975588aac4a561fee90d5c210c2f0609bc9755c287c1b46212b1d55c58c45557257304798c2f24557288b1c858a8ac715534ab96288d7845db138ab929587abc58a2089b054d87a6c11e61ef30ef98582c3f1615f313a88bb646a5731f30658494ae4a9608f3047587bac7815212b8b1e85d544ea20b8b0bc5888ac10952a2b982582fa44055222b847982bcc13e6165b05158372c6f261e7916d0480ae2c7a34cb048d85c6c11e609f30fb982e2c11d6089b06858593463960da3047e8f52a6397163d136682ac47eb2170f0f4e8d52c2c7a394b0fbe826f415463d4a9a65c28c45e4a254b047982e2c11d6089b056d837242c9a3e4d16a58e52c3efa3d4b866e89d8a5a97163d1aa5c7ff45e69254b8bcd8892a72970c010f1e85df44b260867061d8201c198e0a7906b08c92e14ea084c9125c58f4689609529625c5e6c689708fd14854912e3dba388a9c25c5bb42ce5284b92c58354a60970be912b9823cc617a0da30f518b62c2e36243d04f98342c11612d8b97928ba2c7115258b84338299c1876093b0f738205c62152e8b8524879543e3a170f062e8a2943f521729068a87fa43da232d29c45ca7741479288b8b1e8210c2f0609bd044d82a6c3d3608f30f79877cc2c161f8b0af989d44464631dc9c85cb82c183d290b86598588a62173ea1059987c4c2ca52e0b9a058326c15360af30f79827ac19d63c0b8b26858c45619340b8b1889dca48171e3d04bd82dec6ea60c3b049d8201c14ce1679053c83164484133f385f4828c443e6165b047987dcc17162ed918f9c9b34156121f39f7287b6c3de616f313368bb6415612af384bd8dd4c45e70c3b0fec8cc8259e71e531a79c204c2ef924f38b898914a71e70da304b18596c11e608eb0f7585934561927738f2a82e0c58a2086f0bb282fa462e608f312b9c7fcc2c16297398598200262e7163d04a982b6c617a08a306d187a8c15460c1f0f69826f458e717330fbe8c1cc3fb2083912c94c1ce3caa0d53053c8201c187616870bf38361414aa0b3291d9c58f412a632e3047e82d34137a3a1d0601827ac2bd60af304f985b6c3fb6391d0f694cace792617310403830ec177534b3861d834ec2fce1de718304c2ce196208b1066085aa411a13733840082fa4196208b10660833344c663ee50b6d87b6c13b60af30f79827cc13d616f3057589cb24c67165b04798eab254670d5d04d94c8ce147a1edd04ee8eb4a5867163d1f72823f42c45383386038a0ce2ffa163b06b3480ce109209a51569821ea6fa70c590b3c49f4e12a608eb0f7582b6c2c9a1ed30f51824b26ba70a1b04ae4974e3cb639d385798586c12b931d385238591c1876163b04a387f9c73413ad3987e8596a55a70c3b05234cb4e3caa1f650bb8831242f520c7b0b1d823ea51a71edd0f694c34e2be20d689069c268c132a088497a9cd3e412a537538600825ec16f60c3b049d8201c3c76381296a9c2b6c3da5355393a8828f24aa708f31ca9c246c73b129538439828f262a7163d048d823cc113635409b29c5b2c18561e7904424a94e67c6097a9929c2b544ea2285304b14b14e147a0add13714914e2fc60b329c29c23cc2d15285396b082e2a60a73161051e4814e4bc63f93851e827744dc537938b1e82b544ea209630fc5823f43de60a9b04de4d64e166a1e5292c9c78f45942177d0b3c88c8410cd3e9384a985b2c18560adb0f3c87b4c13461f049149c268c3da53c938b3c829e410722ca09249c20ec3c760b3b061d824ec2e761ee7040b8799c3c7a0d531e308fa8419261f130f2985df417c6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175105584847e199a0ab09f0fc987c2f321e7105624987e592208009d0fc23cc17152a1f84de85c0c3e060a1c9e0fc86ac2c792c1f9e488262a683f08f3048d8fb12703f09530f7582b6c3da61ea30f6e824b26fdf0c010f2a878f42c8a1679053c820e43fb227e29af7c795410ce284b061d85dcc5a4d21ef848d8ff3c3fd92eef8600832442e221f409d77c59741b912aef84038581c18760d3b04bd859ec51de38ef9d3385ca251df0a49192c8795241df3189059d8ecbc455d376f9a9788abc78de398f1ab785cec17ce0a1713d04d5be18020a490f2a85dec114e1ea70536835b42eda0d750bb887d042e5217e91a824f1be14921e550f1e8204c2fc622db1ed785df410ce0a67061d824ec10f6162705bd8a9646d5d3daf9d5785cec124e08a70f53829b46d5e245b0478835d416d936af8b3187f74716d3aaf86a982f9c142e3c5a9157c7954695e1e3c9657c3544156134af841d82cec7e6e3c61061d85cec16e617130f738799c59e53b2f8b9d8799c6b01332f8f7582b6c56ce0a2c9697c3374485d352f8f2a878f45f9e17e904848953c109208130bf1821ec3cf6284b061d85cec2efa17e705f38f91a485f171d067a8f33c17da202f848d8ff3e11e61fea97e7c29243caa1e3d10e78204c2fc621a7142585ca42efa1fe90bb88324c77c20c4890e7c29243caa254f059a87fa46b1d3acf854c87a64142932cf85d287f942da93ccf8b8e8b4e2599f1e3d041d878ec16760c3b049d85cec3dce08170f338fa84629e16531f9b8794c2e2634f296a7ca95c2f11354f850a85b524a9f398f17c782c241091314f90c0878f2429f1e3d043d8e63c1876174304a18af8a549f08010b2d82d6c11e61df30fb982c2c1302083106584c13e3c160ab09027c5b6419b20b9497c7c30044926398f1bb04ee3e4a823c9295c7c79543eca0c4e91c7c284c19e2398f06244d63e3ca62a530b944e63e10f61e7b061d85cec2fce0be713d04da3e5db20cb09347c8e643f0d3a8f84e385cec3c0d328f84a98339415ca16d49647c7b6415b20b949247c20042c7a2ae7058e8a75c17062567060c8286412321697055b87b3c179e092f0b97832bc120217010b9e832f47d8a1e0f0f2a8254c3eca0aed0b8e833743f9e0c5d052e8597472ee1ed3137182b6c2db61fa9047982bcc2c16170b04958266c2eb609eb0f388590c1bc63ef70bb0828c419613ef78f2a893dc10ca1f4f06788284c5d6e0c3b043d87b9c6b260c48927bc29243caa16c50fa7828c4116216510ba687d442c5a094f047a85854796e0c3b04bd88eac2e51397786d987a8c5a6e3f3718c48e9dc516e32371c1b4e9de12a60d950b4a87ecc1b920b8b0bc587e2c11e60af30f7985c2c1256175b06458206c17d61e7106f18282418da16c5050e87d3c11ea0cf105098f2dc7d6f0c3b175bc349c2fce0a6d1f508aade2eda1e5311f182a9a796f16630fee8331c2c4e38b7843683132516f16d505d5823cc5c6d3f3786a9820ec3c760c3b049d87b9c102e0b331f508a49a5a6f0ccd171b823cc2c16099b0b2187ce415613e37853685db25c6f0b8b052587bac15b60bdb18234c8de11e60b8b052587bac1b920a3114be4e0de2e16092b055585d6c3ce20de30b628288c14293bd79ceb8301a57af29c719ebc79542c8a27a69eebc30043e220d110fa04975e13ce39d78b1d87e1a53af08010b1e8d05c70ae2f5713f383064143216190f0c824642d2e0ab70f6782f3c125e172f0657824042e7a285697abc35542cba095306e48277414ba31570f6982b6c11e6160b051883334116131578f518258c2cb608f3052582f6c7dcd3a5786f187b1254af087b0f3d830ec2e7617e705f38915e7d420c529c2bc208c7f2d2857865c8593c14ba23969fcbc254c17160c4b0479877cc2cb60ddb1db348e5e3caa1765158b87a8c3dba09630b2d8597411e60b8b061582f6c1b920d950b3987c143c260b4f0b2285c743f9e08c31e308a71c1a260ccf0bec87c7414f231890f074ac5e12a61ed3056d823cc2c16170b049582aac1756175b0511859744dc60ccd06f18f05c142a16c51f62879c2782f16d50b34822c2682f09530ba58232c11e61ef3056d8256c12c61ea317ce49f9e57ce0a5d11734af9e3d461edd04b18596c2cba08f305c58292c17b60dc906ca8fb9e2ce609ed0518835a24dcf1e390684880ca55cf0a3d0f6e8fe4a45cf0953147387b4c58422d61056d4e39e2d2a16729473c254c11360a9b047987bcc2cb61edb1db3c258c56cf1ea30f694cd9e10021eb9065c87c846acf081104c04959e12a63fa313338b14415361ef30f6d8288c528d26679fa38c49a74cf177106244a99e18020a490bd887ec43f121f369a33c78f410f6167b061d834ec10ce16070bbe820e414f127a78bec829e2774f0a4906a982f947afa1f9e9ed3c795414f230730b0385dcc2fc6291298d3c7a0c2ef921a78f1e825ec16f6177b061d824ec2e761ee705338285c428d2ca78b1e826f42c86089b04798266a614f1f1d051e4829e3c7a08070f03830ec2e76086704e385df412ea084c9e93c204c1ad92d278bf187b9c3ca525278b3c8f6642bf129278bf18794a624f163d04a982974144636471fe38814c3da6083d0b6d8376c47660af30ef9827ac189608fd150e8998a7f8f1edd10f188eca6f8f0c010f2a878f41a320b1906e782cbc3e5e16af043c85d94538f08071a598581a438f0d0904244fb1e3c7a0d5306718844c123e0a530fec8779c49020a789663c58f4123625e3047987b7411fa0b4d13b14fd1e3d46095319be823cc2c160a5d0b2e89b8c3da60a3104588ee741aa2395c94a3cb5746c8d31478f8e8343a428f177d1f23cfa84192616529b23c226c19360a9b047982bcc3de623870b25827ac2fb61f8b0f6d8c11e12a608230f6987b7452fa165d1331837241b2a384a91c3c952c147a1edd10294d61e1a9a39ab144582fa43caa163d0f1e8c01c73f60a7f193d879bc193a2907045182a8c4d3609bd0fbe89eac10720a7904038581c3c0e0c3b069d85cec2d0e) (ReplayFast.packedGroup 6 0x45118b1e87c0c13b25110b488c212476c20d090fa05444610025e1104d882ec414395e1185049b84618da0a1ca708c2e5412d20c6d0589828728c231ef304858847ab42308010b1e82864137a089b064d82a6c3d36165d047982bcc3de61df30ba582aac1756164b0fc5857cc2d7216d506e48eb3c13020aa10f50835a29fc308010b1e8596c12b608f30f798226c119609bd050c87ae2a7c31fab31f0c5b5487c31ea904ae5f78611a20ab0aef0c254c3f560ab30b6a5d7862c7a0953056d87b4c651e1fab0b7e87bcc11961eb8a8f0c58f4764264a0a0f0c23cc15b57ee18b1e8254c157a16bd06b185d8c3ec616d3069b828fc2f7e0bff0fff834f43e7a175304699ae84dec23b8105c585e2c11e60af30ba582aac1756165b21b087ae42d7209630b6a8acfcc9416f61a230825542cba20ef0f3f9f684fac17b618f5c87be4119609790f798581412b60962a1b0c296c82c17d61840085aa492c20c5b047985d2c14d60d6b0f5c822343f820c74a4b0d058415e61f9b2f308588a82c31f4b0f2d96002bcc31fcb0b359198412c6095b0f7993e828cc30ba30b02824143df216b9054c82b2c18ea1df30fb582232b8c3097b05bd830ec12760ca70b938f8da88c37ba13ed087aa47f3e16d50bd587eac41de0af30f79879fc2cd64fa1846585dac3d72088d054c831d2f7433b5f0ba88fb42d74316490b6e9f684e5420a3d36d094682fb43171d1077879fadb4308013f10828f43fe2091b3500823cc3ee632bf04c05268619321fe50662546861a36329f1ecf506863caa0b3505ea8a3bc12f60d7b05bd830ec2c76093b0f738591c170e52a0b950df004b94152a18b4987a9418a60a1305a25728612d20a3cb650d5e043efe714105c19c282c943174b05d585e6c3d7216d5067c8588ae1430c01052482bb4fa422d2f0f3f8d60410ce0a670f33830ec1276173b043d82dec16760c49042498c8611e21771106c5f4862dfe5e210f3f87eb46b02086705338799c1876093b0b9d821ec198e0b7b059d829d45cb17e2190f7828f2bc4308010b8e9bf042dba0a3d048d8346c2e361f1b047982bcc13e61df306a5830ac3fd60c5b0fcd8356c18d61fed05f68258c18d2080904d0821a42c460ba30b6a8ca7c3ef20dd90b825bf06100275c1047985d2c12560a6b06b58286c111a0c750be0825743d521fc1056287ae41b3e345f06b75d70618020a490fb982e2c2e561feb062d8ee043e5240c1043d831ec1876163b041d825ec2df60d27043382a9c2e520a6d18a7835bcf18244c1051e8237418ba54c10fa0823c42eea0b6caa60c5824126216e8a260df0046b3d78c18f2a8225418aa1f950f0f8257c11b21e24a060c2004189208490538833c413e20d9f040e820542dea0ac504c0834ac16560af30f7985eac16d61e5b04158216c2daa088d04b187f041b82162305d1858143df171418600829243c7a22af3c4083124109208f10bb887d042c126a80a320c5bd413017a418f1e821ec3cf60c3b0b9d8219c2fce0be71f508594c50224c41854985df2e8831735058a82ccac8830da30b18832c42c1608f31b295210617161f8b047987bcc2c1616f3040082ac419620831193855e061a9a7e810fe6831742cba0ccd29c08ddbc54bd5381bec08ee047da20b8abec0c29243f522d2f0f3f8d60410ce0a67061d824ec10f60b7b1c775260612362d1f0b8d5460614e20cf105628367afd03770105c1829243c7a165d378087ea4f1020c490bb89aa062e52097b05bd85dec1876093b0b9d87b9c14ce0a173a40cfa843ca608130bf197c02f1031e3d043d879ec731e0c3b0b9d8204c2fc608672f80ceabc2ef96f019dc08eefc17157701b80085974fa0220bf1dc082e2c2f1608f3057985d2c2cb60a5b2c005f4063f527a0104aa87a54152a166905118de7410020d4b062d82e8c12c61e5b04ad82bcc3de61f0b04a5834ac119616b905ec828047c3d7a0185118bdfc3bdd6a018f8d9f0043be60c6b0b6a5880619b2205ea100c2a8413017c01848d82c6c2e3608f30f79827cc18b608cb06ad960062d720963048282e8ae0030d6f1cff882fc12aa08010b2e8ee0468be0b8b06cf823cc2e16092b066282b1417821e709cffc7ea47e7e0a490f2a8791456be3aff0b9449bfe11e61f729d7fc78f42ee20c49043d879ec429e0c3b0b9d8204c2fc608670bbe8c53c755d2f7f8600829243caa1e3d062e8c1fc1ade2ccf0f228ad7c7bae1729068a85dc465a60c490668821ec2cf6214f0fa0830ec1a76081304338581c2efa314f0b1c829e260ff27bf0b6a821ac13e637bf86858847a4f7f33bf1ddfc23cc2c16211e99dfc20043ee60c5b195f826042fa2368f048582c2c3de61df3046582d6c2d720963066c82e8a657f30bf057985aac759e1eb9046587bcc12162cae985fc782c595d20bf979f8fcfe14461dee979fc5de47c7d373f8f708d59a4e7f1f4d04464ecfe2e3a1e7e959fc20042f161f8b057987bcc14b616f305d1833641302165d1d674f8fe100237df06b78ed7c11e6160b0ba58596c19622caf0b5c8258c1a0a0aa105d18260414b60af306794df7e167221df047982e2c7702175105588342c13e6086b0b6a8205468be0d9e90efc582c2e161e4b049582aac17560ab1165785b542ea20d99050a879c42d8938df8b058596c4ebe0cb0906fc5b541562086b04f98342a4ebf0c2d04b14ed7e1716295e95afc2dec12761e3b05338f75c629e240a92afc20042d820d9894afc59747701315f90908d60242bf1f4b046582bcc3de616ab0fd58d53a54bf2d2f0f3f4c97e19e20a130b8485a4c5a9d345f86788284c599e214f1eeb8312240bf3acf04c04fe7e473e16d50f548ee0417162b9f84798ce7e2f36162291cfc5eac7b3f0af30fcd8588a6b3f091b068d87c6c11e60af30ef982e2c3f360c6b1dc085b54182a1622994fc2c6c3e361ef30ef98232c18d61eb9067c85b52613f0c670533858ec12761e870683835e42d092b1f86b587d341a19231f8fa2828527a3f1ea104c04b47e11e609f305c58342c7702)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40c90f1f826f4f8530ab12e14c226cd85308f30b05530a618020a490f2a835042f621fb10fb29e2042f11482985f482bb4af91502986e485acc12d216d4bfe4d0324f9915fc98b1e878fc4702363904de55f2614927ac924e4830ec3ef61ee7212485ca416f6177b049d85cec14ce0a1722e49d7263caa1e3d0fb29d2028b930c010f1e834642e3266c8a4e4c292412f60d270b94829b42ee20b5d212482db419f6093b0b5359b262e0e0dc314c45eb262c7a1fa9296485f3ce5932ceb04de54b26d9927cc8b164c582c3f1647d0be64c79543eca7140b664c5d84e9914cc9840a83722e99340c90b1e878fc137a089b054d823cc3de6160b0fc592a44470140c9a5a487952fe931e5533388e504f6120a753044921243eee17cf0f5f9cd2496931f6510775cd263caa3ac52f2482cd451de097b05bd830ec12760cc70f738299cd291794984ee828c42c5969498f1e8d604109a1e530b298204c2d06177caf24c29249c6271411ac08219c14ce0c3b049d821ec16f60c490424949262ee23c20b124c5954166542498f2a834542ee26848b624c20f4514a1ea305165512612a61ed30b1182b6c11e6179ab424c2d742f51484985f494e22e093604904b15412611320804b024c58f412a60cb30b5493dc412ba16fd0b0d92dc43d7147898b2d8256c11e61ef30fb9923c2e71335813c4054e2612a67e89047985d2c1756165b04b1996249311558999108a3bacb132ed90b7987bcc3db60cb32984526262c7a60f10f5c8f60c2dfa6170bf44c7dcc17162ed927988da3c156208010b54837242fa2166904c0827043d7208cb0f7997784e1115c898600878f43f5a178d0526877d417ea177d0fa0877f42da23ca0b844c7eac3c3663e0b044c254c16be1f53066982fa4651e0bab11cf823cc8a6275e0bd84d8024d1e2500904b185c748611530984a9968243da54309866f82fa4a4127e0905e1914245db155098f7987e2c1b9145098b1e87dcc2be608f30ef985d2c3d360cb90681826f2fc1309532298823cc17565a090f6987b6c3de616f3176c5682612a60c730b6a87aa46ba552098b1e8254c2dfa3d830b1185e6c981308f3044d82b6c4ca164098600829241076097b0b7d87d04a9821728a804d94c42cb56009b478858f412a64f3124f88258ce7e2093d068185ae43e960af30fcd8a42a97e308a905585cfc62c7a3d8330b885bf43d72174b0fa5823cc15e60b8b0b0d973c413d215e90b8e88e0293e3165b04ad823cc3de61f7305c58232c3d7216b920c8827a42bd2238139b893f842cb6095b047987bcc3ee608cb0bb59c5c2b9e3163d04a98258c2dfa52310f5c831cc11961ef329f05a3c62e3a1e3ea478c232ce1e31eb920c885ae2c1e3163d0ba58596cbee316b906818258a9ee3095311cf985c42c46328f065185e6cd6e341e10f6952dc615e61f4ab9b8c20042c7a165b04ad823cc3de61f7305c58232c2ed6238119b385ae43e0609d93b588a602e2e333672f3885ae2c2e3163d04de8ae7c11355e718400858f413321efd152882602cce3095306ce969c2f4e33d9f068d569c67b0649b13138857a4fe622750b138c58f412a66bb1047985d2c17560a1b048d85e6c2cb60a3d04b1825742c4608730f54824f42dfa1ed30b6a832e42db6090505798296c986147b186768219c18760ca6b5d8c254c15b61ed32d58828f41a36171b0f8d82bcc13e61df30b0d8356c18d6095d04b187aa470b149b184a98339415ca0d4905f499ac42da95eb1844687c341b4276b18fe082602ad63373f040059ac612ba17ab05798586ab56309530f698a76410e60a730f548a68412c57cb1863a83432b9630a3d056e85b74ae6174b184a982b742dba28a5047985e6c521568b18f1e942c41aa570b18f3483722a1630ce30b7187db2816308f312a55fcc617165f3184ae823cc14354f318b058ac845de1573184a98a29411e60cb329188ce7ad6634e310fd6829d441de28ef120882932fa6322a11ac0574c6123665311acc534c62c760c66ba98cc3f41ad5553186618294aca6308f32298c7dcc5db1793186008212418421788a498c7eb4149971318fd68dc92a2631e3d05938319c14da177d040987db29c630c0110779c5046b0208670f33830ec2e76087b059d8dd82a463163d0b7e82f0c3d7275e1047985d2a98630cdd05d15d0c61002163d04a9832ccc0620a19045787ae43da641e10ba5580c6b7a216b90ba58232c11e61ef305c58242cf7a247d1a54883722f7a31669065856f461002163d04a98340c120a6ad10f5c85d2c3e9608f3057982e2c1a9616cb047587bac18b60adb0fe587e6c17461ed3069e91b4477020a9504b4859a417b20da13ea851b462cba16a93db08588ad5a308010b1e85bf4aea25f512468837242cba16a91768823cc3ee60981054c8588c3f360af318275234617161f8b047987bcc2c1616f320c857d46152a166905ec8de741a95575184008368415426d5104b489e7411e608eb0f758316c17467d518b1682d342c996d5190278de7413557551840082e2c2f161f8b047982bcc3de6168b06d585bcc409e098105e0880c2bca3163d10688254a9ca31ef3054d5d9461b122c1f051e599461002163d0b2d8796c12b60d5b05ad823cc15e61ef304f9877cc3ee6088b05c58352c13561deb0ff58226c11b60adb04058262c1196171b058587ae42d723941050c96244a922080104a995a44fd226d910f00879242e921ed31647932449fc16d91841e820042c7a28a50f4a82a5418d20c6d30c8824f417b20da1270858646543e163ca0c8dba4410017e9184008203cdd230ab106588270484015691851e825a4591e729104078ee04952316a905585ca46100209531452878043c924fe10f69932462d320a5d3ef05524610020d910558512462fce09e7122b5624612a608d30fd9829cc1b2a09950b4a828f4fa227b112788c58f4a62209bd0f8182764e6217b11840087ac4136216890b9b5cc463e3a5e10a988c20042c7a093d26885f44610020c8922889344617b20b0106d087a84dc21) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5d04b185f0c199a0ab126048582a850b1e550f9b9d2143c8a4c85a242930a2e90b09b73f74956a43ded44858f2a82cd417aa59f8b442c254c2d520ccd3d1c542163caa7805057b9941412360b1b0b8d974c411e61ef304f9826dc1716098b06858791419620ab1268282e241b1208a91f78534163e6e7199053a99862ca0b1e55051e8f60cc20a1f37261482cd4126a5598b082da814bc0a08f32d585781610021ff30b0585a2c15620b891652833343d8208d0b502c2b6c1bb63b9d0479877cc3cd2168b06258b2941b914c058f34832c2e80b0b1d3c028327415ed44058f6082602f00b64b93b5c960e2d00b5d313f74972c2e00b0bfd18d35401618761786b002d36e4136e08650bd2821dc14ee5df9153390fe43d22358104338319c1876163b0bc38591c8bf143f98b5d937e43d755df9843d831ec9bf30c3b0b1d8291c3f0e45f98f528264c104959f9a43c82edcadf217611533821ec18760867367c9e204e7127bb8bb7cc29d4926156f984008d2c4d6f23151056d87b6c1bb608f30f79877cc2c1616f306258ecc2d9f308010b1e975e4136e79793c408a99c2ec20a911a5882bdcd6f2096305118c5443f860adb04de823cc1206160b0535835acd672170cb5bcc20042cb60b5b0479877cc3ee60b8b16d8575e67562176126bcc584454ce0af7043d8dc84e711797998a78219c18ce0c3b0b1d821ec2f0e1647153385d841b720bb9055285f1414ee08770ff2989e412c629d104518c27c2f6d62798b2d8356c16b608f304f9877cc1716086b058585b5415620a9505a88372290f317792acc82bdcd5726eb90f7b9eee4ab5209b718a78219c1876087b265c5eee69b7209b70432821dc142608250fc3858ec3d760c7b0f488a99a9b73314f04338319c1876163b043d85e1c2c8e2a6706dc82ee4154a17c53f5cc29dc174a0876b75cddae42e3a5838bb5cc20042cb64cd9047982f8419c23810b55cd2364f97209b72ad485844fdd21ef6be5cde0e41a9a7881265cca99c2ec254b98b8e992e62c7a4339049e902e412c67339048182b6c5b021f0ca05cc20043cb6095b05ad82bcc3de61df30b3585dac1616088d359cc2ac41b820c74b99cc254c12c60ca3157e50ce610027e390b2d8256c16b608f30f79877cc3ee6176b0585822343e1a0cb10558837042d420980bf1cc254c12c65a3904798582c14360ab10b549e8e61966095cad1cc58f412a6089b056d826f415fa0bc3044687b4c2ed60c730f799c222a8730be11c6e590e654ce34810b3c5e0e6b7b21ef6ac1cc58f412a609630be18208c9fb20ca3048187b4c83c22b1ea7ecc58f412a609bd2f288226c10e63052adecc58f43c7a7881153385d8499b209630be18370c104608a3126885edce5b209b9062c93b64187616870433836142efa0bd10ffe832c4b85209bca76cc7f742e8e0ca706d387b9c3eea1e5305b685f8c3eb972d9a70c858ec94b20867061d826ec2e0e5618a66cc20042cb60b5b0479877cc3ee60b8b058593ea291b349e904db9d564f1022a6733cc9b1641876090705238219c94b2163b06dd87c1c3f0e0dd10be2857e410ee0b7905d2829dc2fb20aa4a6acc2de42bf175598f1e9e20454ce6799362c830ec148e0867252c858ec3f0e0d670be2821dc174a0a77055287a943d06177d069182dd4102617fca52cc78f4180e09e70fdc909663ca616530f418d3cad8b31e3d06a98201c2f0e1ee70fdc85f143ca616530f41821dc2fc608130bbe82e9414ce0a77049d8224c102e0b32b3ccc78f43f3209b9062c821dc174a0a7705528291c2c8e0c3b0b1d87b9c18ce4c410b295566681321ef7053a90a64e33209b724f4956a2e3331e3d05488a99c10f60c7b0b3d830ec2c760d3b043382a9c2c0e1ec70fb6859e414f2084d05fe8260c2ef94299b24c956a4136e382105488219c7c422a66b24ccd6041186086704db830ec10ca0ca7043b8284c3ed9409986a6957a49632358104618219c136e0c3b043285e1c10ee0a13041252c66fa322a670bb082a44fdd209b6be8cc21ec18f60c3b0b1d8219c1b761f071c1083744136e60693f74823cc5db2165b04b18370c2f8650492284538661b761f072b0cc3744100966198f1e8354c2cc61fdd05488a99c10f60c7b053d859ec1876163b049d834ec1776090706e38309c134e1fa70433836ec3e0e0ce70f138581c3d8e1e4d06e8859e414f20c590bbe8d19c3d060983054182cc416f20d1d062685fe410da17230b568274c2fb975e9934785f12abd37881153385d84152209b73f74927a610ca08770509820944bae1e52bf74d3cc4423d5ee98600878f41a320b190b8c85adc139e17cf0517834bc3e5e178137b49d3a458a20a9b0f7995ea43f162750ba74c58f412a6736913a88c94c3f160c4b0f79877cc15360ddb2074c5f0c10462650afb4c59745ea56f698f2a830d4126a1fe91477825ec187609bb0b83837442bf173698b1e8254c82d216513034823cc2c16165b05588258c5db217c3041185bcc2be61ef30ef987b6c3d362650a0b4db9a42cb608f330345b9a614921e5506a98258c1b8617c304118228c49a229890ba785c1c190e0a45061d834ec12f616870bf382bec2d0a1ed5062a829542e520b330bb885d742f516069840087dcc17162ed9279893ea615624da9065855ea658a2089b054d87a6cb75308f30f79877cc2c161f8b0af990ea6100234ab1b4782ac49b532caf0ba88f642ab530c010f2a858f43c7a0d4d0b4e9fd2417060a43062187e0ca65268a9068c85c642d6e17cf0417826f414ea089b0f4d9f8a411e61df30f74830d4126a28ef0b05857cc12f62ed9061d82ac42e0e16510afc5a2a62c7a60a90fbb9cb22a15331892e44582a6fe5228ef2d945fca612f60b7b0bbd830ec1276173b0f738299c142e75c8ad94c58f4fc520a750f1f9cb22a6531e3d06a9825f4158616c30f618270c3fee17df0f5f827fc1b7a087d0419859fc6e4a1fad05f48c9ec15fd7e298b1e930a417d248290b289a8a42f9e09bd044d8d2ac7da16a298b1e9f3242ec2) (ReplayFast.packedGroup 6 0xd270553972d614da0d6cb65ac246c1636171b047987bcc13e61f7305c587fac13160d0b065882ac484ca3b810af8879a43fd94f358b6a85acc12b957358f2a85d94599d473584a98f07c153671e50f7987e2c3db663358b6e82b747e497d35a29a821bc1ade166f0b2785ebc175a4434a29ac7954c26a0aaf051f87ffc189e0b65251a584d62f5a7e34a09adf0a4783d7e35ab1a85e3c3c1e168f221a8263aac6b1e5505b29c8d418321ecf0b97928d6455e3dd6b91ace504f86a17cf221a820baf86b3dd73a1a859fc15be22aeba1ad10d43ebe1ebf1157510d6783e57a5044d560d618861f830521879fc2dae1fcf067b97f22ffab1e3d06a9835f416fa0d63067182b8c3dc6093706078583c195e0c3f05df877fcacaa48d50bd68311417d275d5b96a825fc14863c1f05b78226c15361e9b0529823cc3de61df30f738582c2d161f8b0af9830ec10763dd7052782274e3ca52d518ee5cb5685aa4f54a96ac2ac484ca70b0a16acb14411360a9b0f4d823cc3de61df30b0587e2c2be658d59a5890ea44a9548d585f485eb4c6aa0a4f062296d54eeaa0a6527aad5d5416dd7755b3aa95d56aaaa2eeeb3aac2dbc7f721f1d340256d5612fe089d3a3252d563caa16150fcc87f12c6ab0c452eaa9555463115d5584bf9e55416de3dd72aaac20ec18761ee705295e5563caa7655043282e7c14a609e70b1d87e1cadf20bef0b0a833c410497655bf74952e2acab0da52d2a599561b122ca5053483722b4ab1e550fb287994149e0d5f0ef485eb4f8ab1f1d0bf892d12d8ab0c1306ac8348c2ff9545594779cf92c8ab0d530699828dc2c6e6054b42ac354c12660d33051b981562fee53290bbf5fe563caa61950f1e5be5618020a490f2a8214414a20d97052b85e5c3c8a1f990b0a8949aa72b0be9250a58e563caa1e3d059a824d451de097b05bd830ec127608070f738299c2cf20a790b299c0143ca56195ad4a82cd451de097b05bd85dec1876093b0b9d87b9c14ce59e4ad4ad00547d426de53df2878f410f61ee739f28794c16f6177b060987f8c1276173b053397c02b12b1e3b1cf09b792912b093f0fdf87ebc15220c010524878f43d6a09b5056b823dc11be093f0b5f826fc14820a7d0fd78227cbaca084d066387b1c138e0c3b069d85cec12f617fb0bf3859ec3bce1e0714778fa8410920c490f2982dc4178a17290f048ee42ac2b0a7f0548879ba8c2b09b7054882bdab42b0b6f0548825fa942b1e3d06a982b0c2d861ec304e1834cc1b7a087d041985dfcb02a096ea20ac30ec2fce3ea0ac0ac59fc6e4a1fad057f8e9f417a23aa2a00ac5f9c102e0a17061d824ec2e76087b0f1d85dece7c97be5861d825ec10ce69e539f2c300414920849062487dc416e220d8b6f2c78f410760b3b061d85cec3dce1e672cf2df0943ca569e58f3d85cecc44971e5844d82a6c11e61ef3048d87e2c6aa56ee58b1e8200c46f976e58b3285b52adcb08fd0b1e59b9613be76f90f6f5eb9611e217711f825ab96b9ca0dc8a572c5f2c3f9608f305798346cd4c97ce58f93829b2b9cb0c1505a887be299cb4b450af883724182a7f65068d82c6c15e61ef30fe58262c3df208a905c45fd96147a0add14525bd9670a6089aa7b2c305416a20ab1112887be28ecb168b048d8b29418467744a5b2c30ec1a76083b0b038c3a286cb1e03048182072bacb1e9d0f475b5963d3a0d0ea6b2c7a743e2d75658f4e85cdaaacb0aa30f7a828b28acb08011b478bb64d98a5d30a4b2c79541aa608070503830ec127617e705a38fa84e88176659dd387fbaaccb165b06ad823cc13e6171b3532c28f415ba16dd1452549962d3a0c9d04c75099610021e5104548260419421e88ba32d6694147a091b058d85c6c11e61ef304f98226c2ed60d5b3ad28258aff4b7ba5051e82b742dba28a52bd2c23cccf4b160b050d98e92f74b0d1b0b8d9ae9615e609f30b0d8342cc74b6885055850e9610021e5104548260417e21e88bad2ce7444d8155a59a10919043e1945a584818780c17d959a58b1e8254c15ba16dd3a988eb4c3e1a088d04b18240c15fa0cb327ec55a9645420816b352c300414920d4105a085ec43f6208710638828a42c521e290ffb8583c17020c4105e487f24bf8a0a3d062e96494ae4a169d0f9b8319410ee1e552b7c9b5142c2a0bb6bb92c2bf4111957258f2a85a74172617930f9b87e9418ca0a65053b821dc136e314f04338319c1876163b0bc38591c104a1ed50f5256496a44a0c650532821dc136e762518a78219c18760ca7050985db2ec4b6a2505099c894104a3ea116d585e1ad44b1e55051a9c89614262ab6a912db0943e6d62258f1e8e63cf84b1fe3060997c02d84b7425221285e22e84b1e55061a824d489094425863d858ec154e6e8505b682bdc2f6a088d056e85b74ea615fc58b1e8246c1636171b114c823cc3de609f305db8352c11360adb046585dac1a160d5b04b1957141786733904de557163caa163d04a987b4c13460ca30bdb93f64148a16fd057e8223415ee4ac50b4e87cdc18ca0a65043b826dc2c2a08c336a252b16100248c50f9b832c4a98a08c304db9b316157217a5055082f62a98b1e5536a29fe142c2a09b70432821da918b1e5506328299410ee09b70b0a8230caf096f45856d96ac29e8b09030f865dd165ea60a3caba2c254c15b63e9304ca87b4ab68b1f990be25ad1663a61e54a5a2c3624eca2168b0b6e82b7461f97d45847982e2c1b916d458f2a878f43fba56f905db90614c88a169d0f9b87e9418ca0a65053b821dc136e1e450fcc85f142f0e1f87061d858ec10ce17e704fd8301c1a8e09e71f50820643f721735051c832942efa0c130429591163caa57850f9b93214126a1e450bc4826dc2f4a7a41053b5fe1615222a67321c9e9043f327eb8abc2c79543fba0c890fd28319414ca0a77043b826dc3f321e450be285e1c3f0e0c3b0b1d85f9c13f60c0706a38279c7d4208190fdc8594c194a1734a0c2dd014a10a1f1d21425ba1618ba668505b6829d43ded66858b1e8254c99b2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90b06b687bcc2f6a176b044652e76f6da706d05098367ac73b1e550b1e8354c172617933db69beb4e0da0a3d069e8367c18ba165d046e902e412c608a306e1835ccd7d95e9d8400829243caa163d06a99edb4df5a706d051e8358c1a6e0a0f0bdf82ffc3ffe1f3d06b78367c12be0c5d0b54832a42cba08dd34b68284c15621f7f0b058782c121608f3057987bcc3ee60d4b0b65830ac3f96098b0bb587a2413e20bf10ef6826041bb20b0d0f86823042f6a1fc12576877bcb9ca0dc30f31825e4190a0bd13a0e824d41a6a0dd5041a9f07418761ee70b0b8214c13660893059987f9c142e163b0b9d87bec2ef64c1cbe0ec292412f616fb260ec5ba42e51741d8f1e917b4e7da089306c990074187608670bbe85964706678eca00ec79543c7a0d5304038585cf1da16590bbe8299c1276081735f6c2ccc122a09b2b9f6c78f48dda78ed0b2c85df410ce0a67061d824ec3dce08172276517b63caa0a93051c97bb418761ee7042985f54146a0b35298657bb614921e5504bd8291c2e521f9504d251bb6100e1607061d834eca9d94aed8f2a879143f3278ed04038581cfeda0c3b069d82a4ca9db17e70ef3913b67d420852bc76c30043f721679061c87d042d22083b061d85aeafedb1e3d04038301c1876163b04338359cd8aa177cbdb6c20042c7a09530457824042e7a7531367a92bd412360d1b0446823cc15e60adb0b3587b4c10460c74b4b6c58f412a6706d0bb187d8c141e0bff0ba991ed2dcdb1ecf051f971b2ecdb5a6d0f67828fce0d9466d8fe28975c14a55a6d8b1e96eb43e7a0cbd3836549b6562a2a4f0f2882ac2f8db1ff729ca571b612a616a90f2e8a2943da608f30f6d8582c3de60ab12436c5bcc7eb1706d84a987c74df5a6cf50f2e918b47eb16fad848d85c6c11e609f30fb98342c7eb24a90add6c2bb43e3a7ead31d68c3f4123563ad84a98fb14d9ea1e5d0fb082a243da616db0f6d82bcc3de6096b040d8336c17d609f50589831b410397ead8b1e8254c2d7a0d630bb187d8c1a6e0a0f0bdf82ffc3ffe1e7f06b78367c118660ad1f62831742cba16ff0509832743efe58950fd6829d45dde24e9255a99034198d60ad848d970b4d9697f2d8400858f4a25a0a190f0c822bc2e7a5b2ca396c266c2cb6792cad96c7c7495ca5ce521965ccb613160d0b25f882e22865b095324968246c1a3608f3057987e6c514a0b532c965e4b62c860962ac96c59742c45692d8fec8c1ca925b0a3d0b2e9d2c2a25b09533de6908b4f45a1f1d3e66828f47eb21e5d056e918b64f3216f2bd16c58f412a60d3d0f9e8234c985a622d860895732845b091b3f66970b611e61f731fac530b6cf9a164322168fd64ab99442d8fb9833cc11e60af30b0582eac2cb60a5b04b18fb14174616a90f54822c4160a16d4b3e6c227414227cccbde6c266c1b360b9b047987bcc13e61f7304858362c7eb279ccb6e6c254c147a1e5d15cc557363e3a7cccb2e6c7aa470b228a4bce6c2ac4939a08a90b445273610020ab120468794419420980bf66c200412360b1b0b8d823cc3de609f30fb98262c1a160ab120468794411520981065085a22f99b2ca50b548262c15621ef304855533610022c51044d823cc2c1617ad204682ac4172216a937a65033614ea0b8cbfa6c5cdc14ca7b10b7a6c2004a29a091b058d85c6c11e61ef304f987dcc1716089b04c58342c1b922c510bd690234156208690be8826043d82494d20649c5341a1d494d91578bbbae29b1f1d0f4454536889a524d06e482e2c11e6160b050d9d9362f5a63a4ab26c20041b120b89065091012b49b09530f3483774773a2afca926c8abc5dde3189068785eb4c8996c4da046836244332090aaa26c23f4594d644d8b6e8c29a889b2c51044d82a6c3d3608f30f79877cc2c161f8b0af985eb4b1a96f8d8600829243caa0be931868290c3cfe16d7066f878fc2cfe082f063f82b7c3f9e0cf716288226c19360a9b0f4d823cc15e61ef30ef987fcc2c16168b048d8592c3f1615f33f868263c3eca688d043285e94193e0a5f2c4a9e9042f5a34b121d482ac4fe520cf1147785e243f421e090fa085ca411821f2904685a2362f5a34b121d487bbcab52087ea046c5eb419617f0d853295c34b06a5b0d04348af42ae1b470d041e8b2928e1b30a7061e8b292b61b58350b6e8c34c18d22bd0a986dad141349630dbe9a85eb4bbea1e7f0b6b8337c3c7e0c7f0fe7833dc3e3a490d0b2498bd2921b09533b068582c1a1608f304f985c6cdc1b0a3d06598a762ec1b0cb1055896834123626ff210656836147a1e6911c09c836171608f3050d9a212841b0801048d82c6c11e61ef305c58262ca7e9640da20a8794a881b1f7305c5879ac3bd61feb3532831b41636171b0f79827cc13160d0b065882ac4874a26cd11c085b7410d217d104fa85fb2a7eb238131fac21a42fa244050f44577d61002089d3cfa8220419020d910f1b904d2f3eb08013c3a8e504ddea0a810b4087ac413621e8937b28f07addeb6175257a53bd63dce09e7061d858ec120e1f0726ac56bd63d4609a30f1852bd689ea164906a498bd6d9ea171b04f98342c95216cf5851e82b742d520ab1187e8582a89eb0953287a85b3c3ea648f59e0f90ed4113550f5840090dd412360d1b058d85c6c11e60af30f79827cc17161f0b04c58342c1b920cb1055885b74d8e943758400828f42dba0add06e482e2c11e61ff30b0582ac48e6a2f53137182404184608d0b0bac20042c7a08b5065a87af416be0d010f8082c341ad6176b047987bcc12160b1b065882ac4147a1e690b5489002d8eb08693b2887a2418ca1ec104b8511d6980a0a3cbc3ac79542c7a0953055e85af42ec61f6305698203c147e1fff0ba9835bc2eca47b4b3dac28e43f7147b585769b2d4147a16dd062e936d4770263b585c590ed611e6160b050d9b6d6423e095ca6dac32a42d520ab1048587bcc1316176b165287a2418ca1ded06cf82c34142617b5255a8794c7d4217e7040b830ec12760ca70b93972d2956b1ee704f3830ec2c76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x163d2b3282b7412c60a3d04d185bf412360b1b047987bcc1a961deb0465831b415727e210f5082f62c0c7163d058d87bcc2ed67724b7d1c58f49fb209bd04b18b584113547a3b7a298b74b74708f3043988d029747163d04a982af42d7a0d6305b185d8c3ec608e3056985b4c1a6e080f050782abc147e17bf05ff87ffc1a7a1f3d0ba98234cc7fa40432f619b28c163a4aa3395185a7494060c4ea551d4a8ce5470a652e5154a8ef946169d2c118313af94768832e51c5a74189d6ca3a2e19928c1b4a442315c75928ed8460a65043285e94189e0d9f04af98c8c1b920b8b0bc587e2c11e60af30f798582c1236179b0b2d8296c2de6096330e19dcf4147963238f949d70c14921e5505769870c147a0c5d0b548597411ba0cdd055887dfc2dfe1e0b0485833c414260af30f799e90cb8c2166b0bb5879fc51de17290446878243f2a0c750bc48230410f60c3b32045b08e87863b810f549670c2d5220dea211c7c749406582384008372417161f8b3ffe823cc3de664a10b4585d2c15560bab0b798288c3d7216b90b6a8eb3c142a09810fa287a842d1143c385c587e2c11e61ef30b799070aeb87171b24c09d6f4f4e145c3b4c19c70ca7f959c384aa99944e8620962b8e1c79543eca61c3bed091b0a8387160b0ba59c3c2bd8717613a6182c74a7fa1e550fb291b0e767e0a492d61cd60410ce0a67061d824ec10f60b7b1477821241892524927185d30ef1066a433aa18313c62721e110fb985bcc3cfe08f30f79824ac3f160dc9062e87aa41952165d056287dfc6b020c9d06cf829d410ce166705768284c18760d3b065387c9cb96975438b4e831745db21f730b79823cc3de6092b0fc5837243d520ca90b2e94604158a1f7f06cf8284cf48616110f3f5e90e6b020a7523d85a90e3eaa1739176c87dcc2de608f30f798582c2f96179b0b2d87e2c1396096306e485aa42cba16230f7c825e4c0871e0504585010ed006658306d28299410ca17a506278367c12be4b830bb085a74aff94b83b4c185a74f482733d052487ca4fe520cf126c1ca3bc2e521e090bc45960eb1060c4f2a419fa0cd30716dd051e85c6c7d3209f31bdf9e9c2fd072b8f0b4e9ea0c11e6091b051e96ff471be7ee0bd41c7dcc17160dc92a0187bcc1196176b0f5c85ae4e9061e7f206496ff2e9075eb104005520e2ec2169d2241d2ff4f9917883b2988e54ab107463d38815a20e10025a3d3481823cc3ee60c5b368187bcc3d561fab058d8256c2daa0a3d04b18277414d20ba306c48362c13e60ccb0f5c988042d716d0384008262c11960b8906c487ae42d720bc11e8f5a40e2d16091b16745c40e18224a031dc082e2cfffa08f30b4585d2c15560bab325082e243d7216d5051188c7a940708012a0187bcc2de6098b046582e241b1216b90b388f47aa8071fab04ad8258c3d5274310b6a5a00e163a50030f8e8ae3aa00773fd29fe9000e97fa7140bffec2e2c11e6174b0f5c9d5442d7157fd853282194189e7f9506cf56ff6189e6ca125fedfca451dd73fdbed094ff63e3a0c4eb1fec79541ade72bd062782d94fdfa3dd7041d878ec16760c3b049d85cec3dce08170f338c53c2d3a75c8bf7ed5bf4163a76fd04618ecfaedfb63953e6455bf6e1fa58fcb37ec21ec6e421e3d043d859ec3cf6398f061d834ec2e7617e70b0382f9c7d421679053c9c0142ca544fd8600899843c7958fda47e85a74f99148fd8b4e98e52e1fb4e7d29be93df451de7f7d85bd824ec14ce314ea7becc53c10ce0a670f33830ec1276173b043d82dec1676687ca9bec230c3cfe51bd12a987dcabafb0c0105248e084153a086705338799c1876093b0b9d821ec16f60b3b1477905f62e5208490624858244ec14e7d8f2a8230c629e1e7f04338319c14ce1e67061d858ec1276173b043d87bec16f60b3b14779b6f41baa16450f0f901f4a37a687d8b4e9cf94e37a6ca124de8367a80fb0c01052487dcc2de608f30f798246c2cb61f8b051e8258c770208dd06d187ca42dfe17292a6085a746ec16dbdaade85a74e7c975bd85a88e9e2ab7b0d9f30de946f42d3a6ca138de926f6174a095eb8deda444180151bdaa1c82002c37b1f730b79823cc3de6092b0fc58ee043d520ca90f6285a7411320c4904788ba02e57b0c890f8e9d2f48c7a723d06e487e2c3de6486cba5ed18f4a67a723d06e482e2c2f161f8b047982bcc3de6160b0bcd8596c14b616f304b19dcf619ba0ba3040082ac4811a211f0fe88c9c42c45733db1da83722a67b0a3d048d823cc1716723d1dc05b4f6a27a0dc905c587e2c11e61ef30b0585a2c2de6493d8558959348119513dbb1e828f4eca2171b0434827cc1a16408cbb1ec29a43cd26c4cb31ec228413e9463d8b6e857c4fc415a3d84b4831a4eca14a3d9ad082002e47b1f293c6e548f684b20a78b11ec298c2d59423d8f2a878f41aa6166304bd835ec16f6177b061d858ec1276173b0bb387b9c2c8e0b87050b8fa8418a60a1304fe85f8c168a0cc305998220c10aa16a4b5eec230c136d4bdd84618365ae7bb0a75047f54f763caa17650b2750f763caa17650f375777618b2085915305377615ba1ed2baeec923c185d55dd8fd690332cbbb49dd06a9517763c7a0d53067182b8c14a549dd866387b1c18760d3b0bf38779c7d4216530f2987c4c48a556dd850987f12cdbb08f30ef551b7617660962bd6ec29e414720c3913f152b763dce4b650ef354b761ac21f40b16ec254c3da60adb0f6d823cc3de60a9b1628983c4a4625e50bc6ec254cfe5a0da506aa829943f4a0c652aae8234c16a6775cb7aec29fc11861e6ebbaec20042c7a1f1d257282b74147a6fad050c878642e7a5ce50b2e9e9c2fabb1e231519575763c7a1e7d04be858dcf8d9555dbcae83064155e706cbcaec2924ecda0a0d044e82844dcda0aed2f4e82e0cf6da706d06b1834dc141e17bf05ff87ffc1ade314f25ce8219c18ce0a670b33830ec2c76093b069d8329c2c2e0d1705bd8205c3e4e17291f50829b43caa7b6d38368257c18ba16a90fca82ac4c73a) (ReplayFast.packedGroup 6 0xa490f2a878f4bb1608510528858dc14ae179706788585494962a572e599692c3dce09e7061d858ec1a4e086705b387e1c154e0a250412835642efa6a4b0f219992c64be0c490bc4829b42e4a1f6d053a82a341bae0d83266c89f82cc971e55049a8370c2ff15a4ba3599a92e2e3a1ed6a525c79543c7a1693044982a4c2e3a1ed72bc5830ec10f61787065387b9c8ae60a25041282cd41ab208a50f2985df43f12166706c6834ecf9ca1f6cabc5c78f41aa608670bf39c04c2efa358105998279c1ab2092304ba8a0cabb17430b0f2a8354c2d260a933185833c4b9160dd30af7858542e3a167f2b458a3bc12f67ad3061d822942f0e0824ab45c7f74cee64573063d830ec2c760d27055382e9c14da176d3df187db2b9170a490f2a878f48b266f0b2339858548ae60c3b04bd8219c2e52177d0f04835642f12268f05125bc2e3caa1e3d0b31830d451de097b3f94830ec2f0e1767051294c2e3bfa0cc2b185c267c92e5430b8f2a9242c3ede099f152b9df8cfbe67e73061d9f1cc3dce0d3506295242e14921e550f1e8354c8fe616c304e1836f410fa15ef3bf1833c42c2a6ff3061d825ecfbe61729063d879ec3f2a1e090b1d85cecbdda1f8705f387d64144a0c53044c825641a6a0ab936b985d2c2c3e08f30f2e8fa4adfe71663043d85d9c3dce67732a9851fce3caa45933bf18a95cfbe60c3b0f738314c1a6a57b2bef9c300414921e55041d825ec148e71bd0b9487e543c1209a53c98975cae3e70c010524879543c7a0d5305ce87e74186e0bf7059785afc2bfe17ff0fc787a7c2cbe09ef05098585419e2176d065382a9c3d4e0c3b0b1d85cec10760a4704338279c188e0a2506ac825642efa1f4105498342412726152bbb9c5c7414ea0adeb3b9c29242f120c490f0488c0463114b738f1e8354c10ce17e70bbe87a4c16655d73843087d02dae70c01041d85a1c3e821e390b42515ce10f617870bc48229410494973a1399f9cc51de0b7b3e989fca2fce77fc918af9e9cadce70c5f068f833c4adc6171d052f519ce2e3a1eeebd39d0324438e4e30b539c30043c7a0bb5044f833c43ed942738b8e8327af8e70a490f2a8a95cefc657b30f738579c1876093b04bd8361c148e17e705a385ca47d421f950f0485cd43d4a161505a255ece14921e5505298314c847a17d5051a8fa842e526b45040b87824127617890f5282e1c19e20b44b2d9c78f412ce1ee70b0b91acc11260a933b598205c12760a670bbe8d6041ab217fcbb59c354c7d422a33059951ace18a60a531f5095a946b014ab3848382c1c18760d3b0f738305c48ad5cb38b8387c1c1876163b2248552ce2e3a098eb259d1ccc3de60a8b05a58232c17d60c1b054d87ae42d72163d0b7e826f42e060ad90f6c820f49e2147338fd58256c3db6096334e998ccc11e64932b199c58f412a6174b307887ae42dfa593305a9831cc10e65a1127b8564ce55fa0952b499c21cc55f94933b2e68254ae26708010b1e8306414321619048c85a5c156e1ecf05e7878bc125e172f0657824042e7a0ab90ba587d2c119608f3057987bcc15b61f0b06958586c3f361f5b0fd58256c12c660332819c7c743c1d60338f2a832243eca5dd30f3896f4c10ca17a50fa78333c8b266dd2ade9c254c1966095d0f698378c14460c730b628857abba74dd336e9c5c743f9d4dd3bce9821942f4a1f4f22c98333af3a769d30f2e964b2d3a7095306118305470b21ed2b0e9c20042c7a42d3050c858642d9e1e2f055c99b4ebec67e52a369c7b4484917ad384bd82dec1876093b043d878ec63121f88a169c7954f02664d306d287d94728258d32a895934eeaa660d30b4e92c4ab1a709530fa98334c191e0a6530495834efea616bf3da95fd4e18024f530ba09ed4a9ea7675322a98237cf6a567538f1e835f4f6a74b5304ce8377c92254b53b1a9830fc3bfe4912b1a9d754c139e0d2f24895754ed2a608e505ef9244aeaa709770efb99a94aa254553b4a985d7c157e4912b4a9d2c4c1912394138299244ac2a70c530bea82692fca709530ba58232c11e61ef3058d9b832cca70c0105248284c19e20ced065382a9c2d4e0c3b0b1d824ec12f61ebb063d833ec51de1729062485e24732208210fd087a42e0a7080104a9833942dca0b570bef87d243ea60cd33049821942f4a0b1f0bcf9164c19be65930b2d8256c11e61ef30fb98226c2ed625d11a1082602cb27769304b15164edd2631893fca8d60410ce0a67061d824ec10f60b7b2f49ca3bce3796e93859d8ecbcb1297693867895b8c19be72930479835aceb4a25d113e05ca4e1002163d0445877ac3fd6089b06369d69416d61f6b0579877cc1296161b056582574144617c334f15824e2c7a328f05d587eac10d608f30f79827cc113675e104658356cbee209bca589ce50492260c8f05328ca3c17561fab047987bcc3ee66d02aa89cd664147a09531ec198b74b74629d8a489c254cbc260a651acc828f47b0647a2af09c58f4acca09632a098246c16363599047987bcc2f4a1deb0ff58226c15b608cb3f7192f8c18da09bd0b6e91692a8270953051e832cc5ea578138b248352416925f6333715c04e10ce17e71ac089e8280270ced3d218fadc194d6fe3863d93f8e2c760aa6bbf1c7954166a28ef15298314af7c70a750fae56f8e2d2617090f5252f8e1002163d048d8346c446208f305798222c3bd61feb044d82b6c12960c6d3f719a78e137a30410f018240c14020a09040e5fb8e2c7a0953049e82f0ccac61ed2ab71c83bc96c566e3ab7c820042c7a5665367a8258c12360d1b0b8d823cc15e609f30fb98352c1136094b068582ac4811a1e51182082604127a16fd0fe89159281c7089b056d8fb92bec7174b0465823cc3de60adb058d8256cf6c76dcd04b156d8e41de0cf125b1dfe546b0208670533830ec1276087b05bd8a3bc189175638b849068464bd656384a9959948dba4a62acb1c300414921e3d068c87c643d2e0dcf05678233c14260cf1061285e1c3f0e4663861d858ec12f60c7b26c15298e1002))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010b1e822d4196a0b0cb57dc5e542e694afb85bd8902c12760a671c1050beec89a0dc8be7dd5ac4a9f55cfb9b478bb643cd247d0ba7dc3274455d54fb85d6993ee1486545aa27dc29e489fa1678ac7dc30ec10ce314ea47dd46f4952170fba51e8b292a1f70cc10468583ee1002163d064083644172209bd2e14822c2aef70b0505ca59dee11e61ef3058d9a992b6f7160b048d911d296f70b8b047987fcc2c16091b0558828f411a20a5d17a95d5ee11360a9b047987bcc2c160bab0fc5902342daa166906e4585eef99a6d3ca0bdc22748e697e7b852e85974bca20ddd06e45d9ee2f5a4a7aab3dcc4e4da05667b847987bcc3ee6089b0bb59256a94f70be919479916cca620baaa13dce08441422eeeae3dd46f492b56c7b8600878f499b64fdb066f82eb4ad761f59061c828e42fb217ef0bc2966ecf3760c8f0ef497b6c100e0c070b03830ec2c760d3b041d8219c3f0e1de70fa085df43efa1e5929ad823cc1756328f06329faec163d79bb9477946eab3770c010f1e85f9c50260816a8ddcfa842d3a31e136ad5faee7d420c13042987c942de20c24ab5dc79543c7a0d53053c8201c180e0a070b03830ec2c76093b069d820ec1b0e0a47043385f9c3f0e1e1705a3859ec3bce453b05f483114ce763ea13ced8224c15260b330bbe92bacebb5673b858f9acec191e169d38de5acee113a0a1106328ca3c17561fab0435823cc3de609f30fb98262c1a16493ca29dc79543dd20b3505ea830d451de0c8f06228227414225a3b058f82d1418ca0aa51947827c463321faaad1dc78f41aa6443b0fcc960ec11260a93059985df495d609231408828942cda09b2a21dc23bcd076583b850991bb2d0771e3d06a98224c15260b330bbe92bacfaba6fdb851185b7a9fb76cdb0647877a42f5a5edb04038581c18760d3b0bf38779c7d420c9d14088794c538e17e325b95d76e122a16590fe282c942e6979db8f2a8354c8dda1fe30599821542e6a0dc50b525fb6e193a5a5aaf6dc59e467ae0a7926ad85fbc3eb20c39051c82c7c2f0a2ca106328ca3c11de0bab047987f0ca6b56cdb94779436a99b70c010f1e825ec16f60c3b049d8201c3c760a673d6e859e2a1b71e3d2ead820ec3c760b3b061d824ec2e7608070f738205c3cce0a79051c85df43d3a2810a9adc58f411363ba11710826f2bab71e9d36adde904e3794d5b8f1e859e414f230e90b2c828e46141595b8bf392dcc89d9495baad282002e2b7089b13e0823cc2dea0d6b0f865796e3caa163d0b22879142fde08ef0b519e96e3f8609bcad2ddba4c5dde30e9256e8201c538e0c3b044982a4c95d67012a62dce504ff49745b8af687c32a8b70b39322dc254cc3a60b1d29cd8272411ca0b5704bb85b3c139e175f06ef85f7c187e1f5306699634cc1260da5043282c7cb6c6171d066f54e6ee266394120f59886c2f4a6685274d5366e1a761f26bacdca584108d559b8f1e8598c18f6167b152b9e9042c760d3b054982a9c3ece51310afe8330add3735913e0d53a6eadf2771b06e482e2c2f161f8b0625823cc15e61ef30ef987fcc2c16174b0b2d8282c15360ddb04b18fb94b135449b8b1e8af6412a5589b840090234156208d10500827043c620d05055c57c6e3d4e173b062353c6e2e3a0adebb8dc254cb6361e0b05798586cf4715b1ba04682ac42fa20c3104008254cd10a0cb3050d8974c11e609630fb99a46c13820980bc8dd6d8cc6160d1eb48dc254c1966095d1ae98586c11e60af306a582b6c3c161f4b0f699023415720ca30be882f62d4370a3120468582c56422b14b10dd3cc4afd5421b86518258af8371fcd12475706e3d460962b60dd9774abb94c1b8beb9d06e1462408caa0dc2bc41049641b86008cc041491781b8f8e87cdab0371f1d05475a06e12a6756b1e9887ae411e616990b2d983c412c60a230611977aaafd765eb04a99d5ac7a621eb9047985a642cb660f104b18288c7b065debaf28831cca3c14debaad497ba2ebd70c993ab587ae2cbd747893f749c124156159eb8f8e8243ad3d71e55061a8a3bc2f8a500504bd507ae2c921f293259836941aaa0a65043285e94b9d546eb8f2a82f54186a600536a252bae3c7a0d53043385f9c2efa16130599573aeadf2496ab675c79543c7a166323f9833c4adc6169305499bc2c8ed60c3b043d85e1c2ece1ee722b985e24146a08a50f2994c2c1849476b8524878f412f608670b9485df43c121789063d9e9042c7615fd0553944c2ead7174b0465823cc3de6089b056d8256c62a1496bb8f99d9acd556606b044787e7c1abe1e5f0f2b9b9caecd70c010524879541a820b410bd8821c42c521ff70b0782e041882087705db85854142608250bc387e1c1876163b0f5d831ec13ce2a67380987a42c0d70a4906a987f74d55651ab0f72827941bca08df0b1f85f4c151e171f06788284c104a178704238311c1876093b0b9d8291c1a4e17a70f5396f8c14da1f6d0bb69ddcc3eb951ab8600829243c7a4aab0f5a82b5c113e1e8f0509833c4d4e60ca7233182a9ad5575963048752aae3caa6ecb05278213c112e0b0f0f878284c2c2a652b0b498224c1526171d04c795e2c18760ca706d38259c2c2e4f2b049d8205cba554f2b8f1e8354c3fba17270533829b42efa358106ac825d47a4e6c550bfe87acc3eb95d2b86a982cccaa56165d06c7554ae164676b2b295c300414921e550f1e92accb966642b059a824d418a61ee704f3830ec2c76083b04bd8219c3f0e172905b49a72cbdda0a250b78859743e820d8f0f1c824e416f2177d0691877e2c85754b30600829243caa6e93235987b9c13ce15e70ef3830ec2c76093b069d825ec10ce17e70fc382d1c3d8e17291ac08fa843f2a1735052285c3cc8820b8f34e5828942de2165d0fa08363c17ea55dcb4e5c30043c7a0d5904ac85df43e821f09049c97bb2dd971e550f1e8354c89960ce3057187b8c166e0bbd063e82e7c17de77e30b0a833c4104a6ff30fc3830ec2c760c7b3ef95132e919668cb050998c2ad1970a13052b5232e1802) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69170ef99e15c3d3633f2ab6bc254c99ae09632d7a8a2943da608f30b6d822ac17560af30b32836acaef616d4a66bc256c1ab678971d6987bcc13e678570655821ac132a76e4a86bc254c19665e16a06bc596c3db61e9b1f725bd5e2c160d0b0585823cc13e61df3056d85c6c16b67b62a5abc201c2c0e0c3b069d820ec12f6167b2f495b55e3d8609c3043e820cccaaf177f389882bfaf2af1e3d06a98338c2dc61ee305b782fbce7ba0b9f06b697c6c96a94e57aebe833c4153e76f90b4f5195e18021e3d041d8219c16ce1f410bbe8e084101a163906c15715e18160a0b047982bcc1236165b0b6d9ed8af0af0801045882ac42e421e30b82bd5e5c1001505785d283512c0af080127cb826043ce208a9166253e5e10020a0123cb55e5e116250fb065851e5e100209812dcbc2b043d820ab0a5cbc58f412c63ee5224d90d9417457d978b1e903a412a56d97843d963eccdf975978b188e3caab2f163d04a98246c2e3608f304f98226c15b60d5b20748258a832f449b04b15fa5e3d8e3e79254b5ba5e1236171b0479827cc11360adb06ad8fb92b52f171d3a325aa5e17066f8ca54bdeb9418917297a7288b142a52f16f3054d99c5a852f0813116d5f25e18021e3d0526831341aea09750efa82fd45141789786ad88a446465689786008331c3d8e0c3b069d820ec2cf608490624879844ec177178fb98226cce2f2c512c8b51c5e2c7a091b04798226cae8a1603179a54c5e163a4c5ab18bc254c6ba625d304799b09c5aa54d1785248354c3dca0de5067796d142e3d5917989c9916ad22f09530fb985bcc11e61ef30b2d87b6cbacd5e17b30b82574147a161b05798346acc2f5f3114ec5185e3d2a0995137197cc451494a17a40b832fc17fe0a1f1ec19f05ed54e09530fc58312c3de61df30b798376c7eb21ed304d196a1a902f163d04a99179c157a0d3d0f9e85d4c974653e705c587e2c11e61ef30b0585bcc7eb24a912dbd9ccf2a7cf6ca726f3823cc1336164305089579a9bcf1f731fac9579ec89a723d399e5179eeace59e6bcf3d599453a159e7a0f38f78c15de3d83355394b9c12a541e7b7738ad4418466aa6b773c20042c7a0953068082cf4117a081f36b38283418464ce72973c2e2c189608f30ef98596c1bb65d66a673dad9c147a0c5d046e9dd9c18ca60870b058792c2f960a1b239682e641446095d0b549810cb9c97767bd439d99c11e617610b059859ccccd6b6784a98246c2e3608f304f982b6c1ab65d67b61387b4adacf1e3f050896c1aeacf163d3f5382cf4117a69670508985d2d2cf6e67058d87bcc1b361642b0b3c5be4182a08b1061883722dccf164330438266aeccf7ccd3b1e83722cccf0c010f1e8254c2c16168b0f2585f2c12560bab0b6a825a414e60c9506e489b8c3da6085f0f94832a42d520d3f0f6d8262411621ef304f882f44140a1631053a878acf83a5ce50b9f8351418760dc3044c82e6415da1fad04dd8201c178e0ca704b382b1418f217cd04f1828e413a217fd0b1085df411da166726cd829b2fd4f5aa705c587e2c11e61ef30b058286c2de63f593b2656a9eb94e6aa784a99b29c147a0add0f698ee743cd27326ae53dc29cd94f091b058d85c6c11e61ef304f987dcc13160d0b2453cfd648c0d70a78f2e90beaa14f095320fd8fd643ee616f3047987bcc1756091b0fc587b6c147a53270f6983774e64f723d06e454c9e12a61e5d281450c9e1002163d0f40828643c3209190b4b832bc120217010b9e832f4d58e4e2706228590cedf60a110b24913d2dc4f09950f825389ee70e44273a139a91c11aa0a1105589489c111a1f51063a5489e188a0a1105589e9c4119a088cb613c5e1413460962ba13c208c14220c7504465109e12a61fcf31238228cad8e1ed30b998308c129e53dd33e3831943f4a1f4f3f6d8333acf8f7bc70411830baf78f0c010f2a8254ce80e0c450bb08370c3e660ab3066287d3c2c2a1f990b3c8201c180e0c3b0b1d820ec120e1f070402877e42ca216d105bc822c43e820bd1349655b1e12a60bb30f51827d4ac0e76fab563c254c170673873aa387b4c848e628705069d31c14225a86ba63c30043caa08a304d182d3ca7ba314f04338319c1876163b0b5d8201c2e0e1e873523831943f4a0a230fa78333c1b86094f0b0a87e642f2a17d9040285ee41b0a08210bd085a42ea8f095305a98308c129e0823312398a1c3caa4a4706e19a91c18ca1f4f18a7858543f320867061d85c1c100a1651050882ac2d48f0a113a035291e2f0a0ba3067a9f2c2c48f0c4504b15091e12a61ed32ac398a1c629e0c670533858ec12761e8706839411c12c60b550b395411e3caa08a304d182d3c188a0a113d3893394811a17790fd282f441af20ccf0bca82612e70f1e5504a982e142c8a1e4504b182d3c129e0c2311495561e12a60b5305d98258c3f0a1622b4c3c254c3ee616f3047987bcc12361edb051e832cc9bb94e87afb4828f2ed0f08010b1e822d4196a0d0cbd43cf60cde895a87b6038235414ca6b072243828f2c50f08c30fe750a1e8cda0a530f73830ec10760a470433913f42d4944878b1e97c1c141a4087059e822f48e5a608784799a992810f644d391e9504abe0f5b07238387f3cc89a0add38369504a8e0f4af52b328258ab60f61750f1f5ac1e2c7a091b058d85c6c11e61ef304f982e2c3fd6089b0bb58366c1a160d5b04b1823f4a20e08bd337d8590aa20f163d2f03832f495ea1642af03c58f4137a0c0305019c81aac0f15f10b6e830728c0f0801254890234156263f506e45c81e9522408d06e4821a43cd20c1cae03c2b74ddc96c07a803907ece80f0801048083114a27a723d06e482e2c96f608f323b25401e1002163d0f5e834043e020c45289e9cfec12360b1b0b8d823cc3de609f3399689002e7f76a652a09823cc2d162ca4befdc20042c7a0a190b0c8593c108a08b8b2fddfbece3ca7efb044d82a6c11e61ef30b4587e2ccca941fb8622985eafdf70b3904228b144c8b54efb8422993eaedf70dc906229c8f2cdf7) (ReplayFast.packedGroup 6 0xc0106248a5e410f6167b0f3a830ec1a766cef841d87b1c3e820bf50626593bed8f60daea277df9ec147978ef857985f6ab1df0c011550878f291df169d05099d58c81dd60ef976c9516a81df559b06245fdbe12a632cf0b4a93dbe18461ed2bbb7c2eb42e3a4db6b3b7c30043c7a1741068c87c64196e09cf0be7834bc155e16af2f3785a74121e1de920d783274105d456f8524879541aa6097b0bf3989242e51516f8524825ec148e7a2f0b94579be3caa0be90bd69916c805e1761176c8243c6ff21f6506a7937ac10ca17a504679aaac19e269eb2417531be2f0e0c47061d85cec1a4e1ea72e5a561be3e3a7faeb437c2a6c3de61f8b0f6d95ebac0df56af04a9501be15ba255cbfd7cb14414ca65fb0f4d89784627157af84a998cd4e3c947af851e82b74972d5baf846a829942f5e0daf06b78593c2cde086f05d6966bc805d4dafb2268b14aeb5f1783042182974bca231533947566be175a0a4306d7835bc2c9e166f20bd506be175a1e11277d57abe3caa0b7304498594aed5f0b751e9355abeab2e5839051e8596c15ba355cb557d22bc3ca54aaf8400858f4196a16b50f8e85eb4a15d5caf99978254ad95f7f2f0644877a4895d54af8f2285914e25d44afb4b3830443cc65a86b457dc04c915f17e3214b5c2be1822513ca857d9134405e16dd32975fcbe2d1e1e9d22415bcbe3caa0a0d052185ebc2eca0be925979f4bc188a752ea597c2c74113a168f2c7e95cd47bad7d2f8bb099bec1ad6677b0bb55d4bedace58fd0b47594be2be217eca297c2eac18d608f30ef987c6cd4c9712f8f2a824d41baa45e6a097c326411897e2f864a8cb3abc5f171d2b32960e29c5f1fc304b18308c3d460aa32f285e8be3c120aa4ad17c21942f4a71f2a517c300410923c5904b0828ecf85f0c0d0b1d8231ad85f3d2104b1530be14da1f6cba17c7b7cff9e09deb217c58f412a609bd2f2896e8c1135482f8f2a825943c2a75e90624500be3e3a44cebfe7c3534dd355fcf8afa98f3adf9f1f730b79857cc11e61ef30ef99035af79f08670f039af3e18021e3d053c977742cf163cf8f2a9b06cabba1e3504ea87f54198e0ac70f63830ec2c760d3b043385f9c122e1e170ef397b3c17ba7aceaf67d9b3c1aa56ecf8ff98582ce0ad76cfb50d9f514cf4966cf859985f8caa557acf8f1e87c4c1ae61f930bd18d3caa59f1f730b79857cc11e61ef30ef98596c3db61e9b3267df65c12c544cfafa79565c10464e86b467d2f743dad48cfb14782c3ae19f4f4f0b4b97d3cc51e0896bfa7dbd3cbe9f0c8934c75bd3ec51e404ea7a7dc63cdf1e5a8f0fbe9a63ca69d7b4fba329a61c94796b4f90cc8256a969f091b1d0f9b29aa69f0a8f0fc78293c109e0d8f20279553c2ec24c5aaaa7c79542eca6e4f374b9e25c147a09631225830b4178608f314738582c6e656e4f85c79493ca1ae16492e2b9bd5c3cba16a93c2b82ac4d22e51bca927c79541aa6098f046187eb4a4ca7c97066382b1c45b60c3b0b1d8274c16460b150bf185f9c3c2e76b2a027d39dc1a1d7f8f8b2d97e3efd1e0952b7c7da63c3c1d4f8f848d8346c1636171b047982bcc3de609f305c5879ac3fd60c5b056d82f6c1a56166b0fcd85dac1b360d0b06ad9dbec980a4326b4c7d435c931f1649391e5c63e2c7a0c89314785cf4b51d7e8f84b193a3c19665448a747c254c16a608733d38828f28d1f0dc906189c15ab51f3d833d3895124e51f0add051e54a3e3d3a4592b147d923ca91e4c5abe47c3004107616870fa087f641b09548fac7b94992c91f530f2d078eb14c76e708f273b8365ae11f0801059c9435c2c920ca90b54879743d525c5737ab822c4156217212c7b87b5c1186757737ca54c3e18020a490f2a83504168217b10fd8858a43c521ff70b0782edc3eca560f0fc4821ec187608672707826dc9b6e7389057b5383e3caa1e4536cb5583e2ec2545b3352992e48c295a0f85248354ce7ee68f705ce87e7416fe3ac531db82004a1ae1649065485aa43cba1ea92e2b9bd5c11620ab120eb85c84b1ee0a7f053a87954deba5bf7059a9d5dc3d3e0cf1391256fdeaaee0cf13abb87a7ae7ef1e5506e78237c3fbe163f067798edc3eca51f7273b82ebacbef50d70b2485aa43cba5c5737ab9075c116151f78f2a87914100250d70b24832a42d521e5d0f549715cdeae08b1055885c84b1ee0adf3abb85c7c19e21f99268b85e1c3f0e0c3b0b1d8219c180e38210b3c563ded30e51bcb47bc30043c7a45770f5a82ed4758a63b7040083174a1ae1649065485aa43cba1ea92e2b9bd5c11620ab10b909d5dc113e0cf105b6955dcab120ca6babbd5994be6d557786249bf8c16d945778600879543c7a75b7068c82c64145e0d4f31db87d94c4ee1e4f273bd874c5db21f730b79823cc3de6091b0b2d87b6c12c66dcd286b589de3caa1e450bdc8201c180e1607061d858ec1a76097b047d859ec51de0c49053882004149246d3067885ca4119e50d70fd485aa43cba1ea92e2b9bd5c11620ab12b3285c84be6d63b78bb09435c2d526f5705585b6de196628e6a6dbda61cf9f575b78400858f418ba50d70b2487ca4195216a90f2e87aa4b8ae6f570558822c42ec2172105e89075c758a5d372f9b8596c3cb60d5b3c4b8eb4c11e60af304f99e15c3ee60d4b0b1595d141a561f5b043582654130216d50b6082e941bb20d45049e8e95abe6f163d04a98258cb5ea28a50f699512411e61edb0b7e833f412561ef30f62827143c565056ae9bd5b5cacca5936a69bc78f41aa616c30f618270c10fa6556ac9bc20043c7a095306a98258c1b8608a32d7a8a2943da65449047985b6c3db61f7d048d82bcc3de60a3d0f9585bcc3c560c2d247d82604128a7857046082c141a0a65d73cab9b55ce06e5b6304d75c0de8fae09f106928784c8cae0c3b066396d8c153e169f2ebe9dbe28faf73d7061d821ec198e4e570fc45cf5e18021e3d041d832ec10ce46570fa085df43d06168305b05975e3caa167f0f77825fc10de0c9f0f228ad7c51de345ea0ebcbb642be6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb81554082e3bd7030c010f1e8354c2cc61fcd066ea2605b30208f30bf98582c2d520ab1045882f442c6208310b878244411821f410fec829e47b4e080714e3830ec3ce60c8305738318bb303163d047587bac2c9a55652a2662607c3020dc90518a3a0503020952f0c0c254c171608f340c0c32cc6ba5fe81866387b1c18760d3b0bf38779c7d426aaec740c23cc11d61eeb185e89f4c2c9a0aa30b99858b4594e08f50fbe88b6cfbddea818f8e9fa9b550376f9066387b1c18760d3b0ef39a2bb25031f1d240b78a06ed9e67a504798226ca4da40e2de40c2e2c3f160c4b047987bcc3be6165b054d8376cc99dd48184a98239419ca0ae50b7282d5c2cee16cf04e782d7c2fbe083f061f835243ea60aed05f485eb51e02af010bb0b7c05fe03427b5f80dd3ec5ddddf01866f85c7491eabc00d780e6405ee020cdec780c5d943ca9f7018461b9c043e3a58fd064779c06b1fa0c9d0647b8c048dde179f0fd285fc42daa0bab0fd5823cc3de61f7304c58fd641b11e3018f2a834d42c8a1e450bf7823bd2a020c5d0b6a83194163e0a130f2992ad414ea6fdaca80c2eac10d608f304f98226c1ab64eef2b728ee8332030a0d0b8eaf004783e089b0f4d823cc3be6160b050d857cca37a6db4c080c2fa4eb5e60fb770087924af5dee0184008795412a6095d05a995ebc2d621eb104d882ec42e2e0cb70f3b85ddc2bee17f7060787adc2eca92012c7e85a742ec2630cc900c5cdcc03e1fa50f4482c4c3c1a081cde00c2004c97e0da5046a833543eaa4fff0b6487b242c0209497c007900612a6095d0f69907841435f801b037858f4fffea0010b2d8796c12b608f3057987bcc1136166b0bb593e7b4003096304a9832ccd1fd7fff85e19dbbc73a61e0aa7ffc2004c2fe16b10f58826c417620cc9056485c5c196e1e770bbb857dc2fee0c0f22ff85cdc14224d7f35a787a228bff7cff059c85e9410ca0c770fdb82bb4fdfe161126bf5fbfe12b61ef30bb5831742d3a0a1306789566cb8c228ef247785e242ec21e09044685ed4cca57cff8b1e87adc91fe176126bf8256c3de6176b044682bf4d6fd68ffa54f95a7a91ff58fd0b4e8c53c599e08670533830ec1276087b05bd8a3bc68be71bd0fdb82e9418ed6b7fad9f935fc147a165b04ad823cc3de65c5f0bb59d16a9aff163d04a98258c7b06497f049e9818c52a67adea4bfc58f4df46545f27a2585fec37e39412a3f858f4a37a1f730af9823cc3be61e9b04de82bd4563e51bd05f087dcc2be608f30ef9829ac1ad6165b0f4d9be7aa8ff6bbf343f9f17cab2e59a5051e5a1fe12a616e506a487d4c957e096336df9defc11e60d6b139f5defe2c7a089b04de8240c3e1a46110bb55aefe12a674650b72835243ea64abf04b18288cdb7f163d2cdf823cc1ad61f0d04819c56c137959bf8b1e8226c137a0903355f87c32c37f52bf30318e504147a163d04a9966941a921f530be182bf4111a6abf9ce982daa957f165b333d8256aa57f1fc3215f58afebc5e7c5ea15fc5f0c178639413e2f83524a37a5f310fb9592fe12a60d9d04a99ecfc19ca0ae504ab859dc17d20c450b6a82eac3f5608f30f7987dcc1136176b2e3d5ecfe188a6d3ead9fc58f412360b1b047987bcc1136176b1580826f2ba7f3d630f425b4fe1002163d04a99fe7c3c267fdf0b0082524f87e53df0b1e82974cc7e096306118780c137a089b047982fa4ff1d663f8b1e8596c3cb6095b047982bcc3de6089b0b3585dacf83d7c3f8be18f60c2c7a095312e98258c15fa0bb30f6982b6c11e60d6b048d834342bda0be9051e5ff7e10024d5f0b5887ac41b621717065b879dc2eee15f70bfb8303c17d245dea9efd0f7cbbbe0962a1efc58f4d83e0952aeefc596c11e6089b056d826f412261ed2a2efc58f412a65cdf04b1960e417661e03276f82f0c184609bd15909fe3a9dbf09530f6987b6c3de60a9b378f5eb7e2c7a09531ec187b4cbca20adb057e823cc1ad6088cae6fc795412a6165b0f2d8256c1ab608f3057987bcc13e60adb06958262c10d6171b3c0f9807c147a1f650bd987b4cbf3e16d5056285a743f6e0cf105098a95cefc60c491a2f85d84cca21eb6a6afdd97c92be165b06ad823cc13e63d8337a28a24292bf163d04b1960e43c067c5f114c87f0c1846642f051e5d97e2c7a095313a88c94c3f160c4b05d98780c3de61df3054d8376c47b17c5fa0179647ab8bf163d0ff58226c6f82081caa2fc58f412a60d6b0bb5823cc3de6089b056d8256c137a421b0f695fe7e7b067b9eafcfc5acc12a56f9fba0f8258a9f3f09bd0b1e824f418ea0af506865ee7e12a66e9f0b2d8796c1ab608f30579827cc11360adb05ed8586c2e361ed330cf9467ce33e0a3d04ae82524de89719f8af482572a33f1e4904ae5867efb2e606f0baa97a7e15ba1672b74fc258cc23e0be9394f55a7ea3de3151056d823cc14d60d6b3a0f52a7ebe62089ab94fd60e4e93e089b054d823cc3de60bab0f6d94c22e93f080104a99bc7c3da631510639821cce1121ef3060d97c7c13620bb10ff657c7ef69e591eb78fc2b6c3db609db047987bcc13e6168b0be5829ac1ad60a1b0b798372c12ba1e490f549c3ecb23e1fc314e89d07c12f24fef3a325647ec51e48cf0f478243c3e6e70ceb08fc254c1292461f0f6982b6c11e60a1b05f4960e412b9461f84a9821cc17d20a3d250fc5c6c13e60d0b3b775887e16660b152f675f07e137a0c7535f75b07e17661e032f285d07e2c7a09bd063a8240c1a19781f84a9828f4116617b30f695c07e771e3a8f04265807e10021eb104d8826242e6d6fefa5ab8cf5a9fdf08010b60833043df167ef8f1e8354c1b7a0833269b5afbe16060d0ca5f7c292c1ad228a4a9f7c5ccc166563ef8bb882d74aaed7def846182132bbdf1faf36f7cbb64c8b54def94a082922ebdf1fb70ff2904bacbdf168b04c5823cc3de6089b056d8256cc99d51ef8b11985c4a8921f9b06519b0badddf663d040053bbebcb60962bb77c20041b220b91045851bbe12a616e50b3b993bad5df) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6949059ab9d0307c31e550b31829d4edf21fad0563858ec2f8e0aa7067387b347a4e1f230f22b3d834bc31fcd3fe78337416fe0a7574f0bed0543c1e9e18b1e938bc2cb608f3047587bac1136164d2ab29e96b43c31e5504f79d65dd8820a1f04268ee3dddc3af41059aab3039dc30a1f06d18eaabedc308f305c58ebbbadc316494b70c5d44f0ade6e184799d5ec143616b321f07eb865db21f730b79823cc3de6165b0f6d8258c1966d4e0d970c23cc3de61df30b0587e2c2be65cfac170d4b3cdbddfce1b22d8bb643ee637f904799bb3b59c37faf226773386186220d2c670c254c15b628d32e577538612a61ed306399c22349c3160b0585823cc3be6089b056d82d6cc99de8e1f8709933c15b6d0e10b6d7c38611360c9b6870c23cc15e6160b05059e15b81c316f32b3d6038618761f7affb0c311512c1bf618f2a87e642c2a17c51deb859e39ec3ad6176209dbe3eec31eff0fd6823fbaec31e3d06a982b0ccfdda761bc4b8fb1412360d1b058d85c6c11e60af30f79827cc17161e6b0ff58316c15b60bdb0695859ac3f36176b06cd8342c19ba4326f6b0c7915d881ad61f62087e343bea0bf516508964c2cf20d230603a4a842c7616d10f9d85f1c2f9a166d06906a586a72aeca0e4b0c2e0cd95d89618bd69429be2c3095305c582b6c17b629d906e4b49043da5816184118308ddcc1be618bafb5203bcc30a3d0b2eab703dcc370cf04a76b9871f42176166d0b5983ecc31e55310f8354bacc30cf705f485eb574c20c891eebbd684599dba618b1e8263c805e0b83318682c7524825a8704018b29c3efaa260f130c7e94f8a9a261840087954931e50a725a79103418ca1fa532268fb149b5e0a3d04798327c14be5e1706e482b742c160a130b9985e2c3f160ab1204682bcc3de61651052d85bcc17460c050fe88308c13021eef046087e642c2a78ed277aa1e84100d8fa185f485eb51b420cf77dd082e0cb1faea8104c761e861876595afdd0d00bdd742098eedd0ca3bcfefa6394f5d0c3004149252651667963f4629e08670533830ec1276087b05bd8a3bc75fe417ceed0c243488699da1a967946f4cd09ada1844eb56839b430bad46d0c5c75ab41f5a1858e94995ab43bc0105c185e0c10863c1f044d8326c153608f3057987bcc2d160a1b040d8336c3f161edb408064686141a17ad76506868610120dc8e0d0c30043caa1e3d0bbe87a0c14f20c790f22824842eb18ea18f1e877d417ea177d53508c24410cda6a18600878f43cea167514506ea863c7a177d0bac99ed3d5430cc704e3830ec2e76083b04338781c89f592a186008201c3c0e0c3b0b9d820ec138e1f4105fa87e33d94308c305f4a2705ac420b1d7f2092535894194a18f3985ab3c9430c39051c8964b89430a230be18208da141b8a18f1e8201c2c0e0c3b069d8219c3bce177d04099c04ba1431e5506a987c742e6e0b0f7f40879150e42d1210b878ee3c100e160714e3830ec1a7617e70ef38fa84e02624f37a9061c863caa163d16538580c3ffa165d041e833358642170f1dc7bd4842faa0b3505b99259386435745230b823cc2c1608b1061889b8c1b926ee53c7785e2bea4327ab1dc7825d5598195218fe68923cff9e1e631663614867e8e2cc6fc90c30043c7a89210b3c829e418b22061165062486100e20a7061db9d03a243163d04a985f0c104624d104b18596c11e6089b056d82f6cae8a09bd0f6985c0c132a5e9eeb10e8f057f82ffc1052e8200418021e5504a98354c9d0e091b047987dcc3bd61feb056d831b43da6526506d997da50042fe410b879d3edfd0216451777ba084130208c10fa087f6414f208070b03830ec1a76f8218bf38779c166617e338097a08618020b210fa0835d4fbde08f50bf682fb418121e1315eb8223b00430a23238b7ff06969e4daedfe0c20043d6209b16ae08327597820a3d052eaaf0412a60add0f6982b6c11e6168b04c487e9418ca0c772d2d87edb5783a9c10f2a72f063caa0b1b0f798262c13121fa50632b6703478365ef2acbaf204147a165d052ea5705ab82adc186e48a7643cd208f35ae0c33345c29d5c1df80bfb032b831e5506449133cc03e0c650fd283275b3831fb7063b9696d53831e450511836db138308015360826c4176216f75f80832757d821f1d7f60d63f42e6dbec1ac7e85cdc14eafe8104269dbe411ea09f71f628337412363fcf0bf669b070282402f6aa09bf3dea820b1d556085d85c501aac1dda0bed04b1fa0d8f0587bb10414ea084d7e608201c882aacc0fe60c78f42cf20a79062c8260c7295acc184038581c18760d3b04338779cd29194c1860087fd42fea2ca112c9859e41a4608070603830ec2c76083b06e387cec2f8e0d670fa0825342ffa16d105e6879b41a41bf418600878f412c2168306066bd063c7ae741061d821ec100e4a2f04c1829e3ce83083b04339af3c69023c58fda0dd65c7bc5bb4184008ad449c5e56f90b2d8796c16b608f30579877cc2d96089b0fe582c2d9a8209510b60822c42c620a3104bc9ab939a8339f91366898cbea837c5f3c4b938bbaa8399413e2f82c75fc821e550587879157e02ec41412066506adf2176170a06a506198e09c7061d85cec107608670f038dfbbc28352652c7ebfa0504818141f120bf906152258fcdf20c30c451f9de41bb7ca7906198e55893f4b6b9062c62f6414720c308d3081f64185a88797411626c2913e9799062cd216d4d320c2004b72e1e70c320c952df48308f36cc06e9062c7a091b04798798c11fa08eb0b2689d8be4831ec5282b82713a4830d95377264906a95e1e54f120efc04193ad440e120c7c74acc9824186c79dbe4171dbc41a4c78fd64e8360dc8f620c331c138e0c3b0b9d820ecf79db4418f8e9429ba8831e5563c0824d41a6a0dd50b228791560821f1d250b661066ba6e401047987a8c17162063185e6c1062c7a0d8f0b87829d52f0276f93ef782e3c11ea0da30b188c2f411fa08f316538582c1806309d045865e063d8e0d3b0ef39aabb8f03ea8106c79d3ec14ea) (ReplayFast.packedGroup 6 0x93b0b798585c102e1ef37b3087b6c1b662afccbd8c255c2cee0b5f631871ec614ca17a50432b50c58462dc3145d88323d9d620b1ec5d8c79556b620b831ac08219c1876d5b1417082c74f2361f0f05878223c1b1e161506e18284c14ea65b2dad8e96c5ab63e5b141709fd3bcb63686f1628696c6163a400342d8ffa05f363a9b12a2da0b845db26fcf41206a6c658a2327b044d82a6c3d365ba94120646c610021e81064b822dc2d9e0be947588299410ca1e0f0fa7b3ac63d3af130c758f5ac419121f1d525875ac614921e0f0f4ea6cc34d6308010b1ea12c414321619048c85cf417d2ecb10f0787a75e2621f4f04329000c17060cb90fa58308c15e60d2b0fad8378c9341ecb1853283044fbf61f4b046582bcc3de6161b048598e9349630c113a03712c6cda60cb8c258e68c58e620c890ef4ac2c412ae167705af8ca3c64a27716d858c20055e6216816058a82c618227b10e058c5a2c131608f30f798226c15b6095b18186bcc61002d73106408364417222e64eb98f9cc52e63586f201779cc63e3a0c11280371cc7ac62eb310b4787a75b6630a494d98d6b0c8005eb31fb18af8c5726293310b9b9d595e262a930c998fb4c4a4cafd310f8bbc4c418adfd3193a8ad4c5ba6337f9176c9a06bda631fe5064cb14c44ea299315a98cb1443d361df30af98bb646961c5318400836442f221ef8dc98c5f2d3c621fcacc98cdfe45db275ead498c20043d620db13af77c4c6ff2a6e931ac08219c14ce0c3b049d821ec16f65454df18c24ac1a569e31847982bcc11360adb0f2d8c0c3ec631f8b394b8ad43ac6309570b3b82d7c17d2c631994782eac11e6089b16289d9eb34630cd5053285e9410cad4316e18b08c5986292318bcf8323ca51e0b1ee118d35943e2e165722c98315bb86317370fdb831dceaca4592e618ed0c458a21f391a586d0c66ff260eeea18c5a3c3e3e528f042f690c617561fab047987bcc11362c516070660c6149a0c4d0b3aa3a83906308a91018620c656422c50f818c3275fd0238e8e818c7954167217650461b724521a20d4d1ca0820043caa09530bd6a6744170a093506ea879142c8ad3d105c885e442d921e3705cb87e5c17d276ef0b05823cc18560adb106993dbba7a3d48105f483274f99285d1494882005fd020a753b7c8213561a208f51f6287c741236db51047987a04116e498f4788617462c7a16bd0407a4a04189d99d18400bbb44110216c90f1b82fa4188a76ef0685827cc2e360c9d3b7e87c5dfd0276f91f62a4e43dda3163d0622b520417d2a2d1055e85af4101e0d3d0f9e92e8c2c86099b06cd82e6c11e61ef304f987dcc1716090b06c5963f4189e1f1d245368b461002163d064eb6345d9420cb5055a963f5fd02e251053aa4a44edf2084d0b9fbf3047d8a8291048d8308c11e68ce0ec68c22dcb1fafe8149489dbe43e3aa7610b176c3462c5e173f48d0643463caaf35105c2824d43c8a394105f4b9d45a902fb514148b5d458ea21e9d65a8ac943aea30b1d0f8eaad43cea309d7051182e5b8ea3d4815da8bed467e7e1f7edda8fad450521db51f65082ddce25deb51e5a8aad46ff92b250e5a8c3225fd22a290f9a8fb1443d5a0c45064ebf94502a20c890ef48e5058aa216c904eb87c7412a60a5d250f828f415ba1ed3056d823cc2c1676eee2a8c58f5a9021f1d7f48b8945d9420b77059e822f41a7ec9615148936bc1046829135b38ee3c103d8151d0c8ac943fca3163d04a982af42d7a17630fb182b4c2da61e370407834f43e7a1753046987dfd74a2c19106276e9463bd272bd0b218266c11e60b8b0f8e918f475ddb2518f8b85e3c191e9290f128c354c100e160714e3ae28418760d3b0b89be083d8a3f45104e48255c188abe60fa28f864472820be941c8a8e44188abf9149c8bce441046c8517650a41454322168ee428c200417221f913b779b0a4703d90518400858f5d9420cb5055a8d07d19c1bf918400858f412a61e81064b822dc2e7a0cbd0b17830bcebba091b058d85c6c104608f30f79827cc15b60d9b06ad87b4c2c865c1af9c8c34fc13ae16f7536064e462e7e0bd7765068e46135a0dad06bf60e462c7a0953055e85af416c617630fb18238c3c6e080f069e87cf42ea608d30b7f826b543220c4f062298ff43cc6164323968366c11e61ef30fb982e2c1216bc40f0c8c32750321a1918f4eb0647b7427fc8c0c8ffa04f92dfe91845b830bc1b5a4daf61208246c1a360b1b0b8d823cc15e61ef304f982e2c3cd61feb062d82b6c17b60d2b0b3587e6c2ed60d9b068590c9c10465f68c948c5a3c3c1e91a0d148e468414460d3ec148c2bbc172e094f48d07724614920d5304ce82e742f3a1f9d042e87f5c2bee092f06ef832fc17fe0c2905e9830cc193ae890cc48d34c42ef9e891d38887e3c3bd217ad6048833fdc12283e105bf78246188a1f1d7fe0702463f9ae7116f88afc46188adb10ef88c2dfc188a498f053aa3905c2218f1185c5823ac3dd60dc90b269e523ce230c45201769c4619120be9062285eb53622a010ed88e14844ccd9b1184a9a38443f9a0cdd670882dfc14eae11157208287d5282084d047a832cd7a23163d4c208305416a2f6410418a4445622208f30bf98582c1562091127f7825e411fa1ecb05e58b29c15e61df304f585bac2c9a5564d888c23ac2c9a5caec888fe9042f95e11186008795413de1e45257dbb1046b0e084d0b308cacd9dc1ce1186a6a54831c231e55067fa0f8416fe0a2304f78791413deec413e4bab044191a097506baba04564228a118ffe85f0c594db2118600878f42cc620a712c985df414f20c670530858ec144e16e7311e6b0463caa084d0efa82fd5f2422ca1059aab3042cf1a41185258352de2c23e935f20835a43fe20dd8f408c3004771e27ab04038218c1876083b0613b4f843e81a01186008795415daa5e1067fa0f8416fe0a2304f7b44843c8a0a1f76208ee3cf92e08070b03830ec1a76083b06138219c3bce93e10646835d4414e1f410431b4f861a6216acc9f0c7954e03e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9f3f17833bb34531e550f1e82cd4126aac294e1499b94198e1ec704e3830ec1a76173b04338779c3c0e523cce14c337574820a3cd614c2974bed20a236414828f419de4717762087fbc771ef5217c14c201d70530863041c830ec2d0e1684d414c5c8c2ff1c829df888277b105309c7344b85cec3c0e0c78c814c7a3d8e91e0298600879543c7a1741068c82c642e321f190f4b85adc1b9e0b2f0f9785abc2f021fbd5a64a73241672d9890417a1b24121e0b65046187a7418f229c704038301c140e16070f03830ec2c76093b069d85cec12f61f470bf3836ec3e0e1e47067382d1c2cf61de704e38a3bc7d42084906248794c15da452f7764aa7263caa166311c785dc412da17e30526821348adebf410b9a87eb43e2a0dd10b918a623dd931e5506ea879142c8a0d4f0ba788e3c2ee208cf28b79f8bc159d86c98f2a8354c1912402f285392d3c931e0b830bb287e94147a0c79056783274100e29c7061d8224c5ea617e729f7673263c9eace10487aa1c5cb62b43131476d3262ec2a4c90f27a5624c3a5a4c98f2a8254c1672d989041782a44121e402f285392d3cb50e0b8306d283194147a087304679693418ba26e3064e8284c145e0a750576931bc956a38912b6e6dd2615ee9748eba4d05ed4e9197498b3f825fd9691a7498506af0038e930a4f0f9b8213c3f1ef988eda4c2dbc12de09b70f37ad12396930a7f40a462d262bfe6f5d6e48879bba6931e550fb2b2525f2920b6f6cc4825fc3d3a08c305299df8d5a931ee705f3830ec2e76083b04bd879ec18920849060098c841491f949859cae527d292a948eca4c28341486bc00f4a4cd2ad1091a949b4379fbeb9293176160a482ce49df6645b04bf82e0c3d3a75d4e0a4f6624b4298149fcc4ad1242f5e08457a24878fc12a6b0490bb0ab1242d1e5a8705328798de4920a3d04398f60cf50e1ed304798376c2d161df3062599953e493091b058d85c6c11e61ef304f982e2c13160d0b05c49c2bc156208a906e46b1263caa1f650f4e883bbe893918904a96d127c8920a0d239aaf003c8930c455224c79550092b0490437ab384131e1f65442482e0ca4ca4002c424d874d50e265f6d824c795555e20da506b287d943ccae7f0c024c79542ec2db890437a3e24805e531725a48343b1f130b8343c483224931e4b4f20fd83694193a514cc3c4c79541a1e6d6525a476e263caa645b1628ab3843f060c4305c18226c153608f30f7982eac12361f8b0f6d9499489de6a972a66835943eca1e650f878223cfede254acac4cb14411360a9b0f4dacb84e3c9f989859c831153311d9898506b568333131e550bb2bc6241186bf0147447c62612a6ae610f1fa46279d12768706b585dac11e61ef3056d82c6c12b60a3d34998258b9d130b83379763a26141ad030fb44c20042c7a1e81060c828642c321e19048c85a5c116e0ab70f6782f3c125e172f065785c042e7a0cbd0622b8a2771120b1d6a448593d59121761322d9aa5c81925032d644d40cc3caa1f650b8ea3dc43f9dd489859c85c743e3a1fcf0f0794f74c50efe40dc44f20242c9ebb090bb0879542eca0c452b32a022541121e0f71049504b41133dd70b4e8b33b0113164927b29b3d4129e0b1b0b8d87bcc13e60d9b068582ac42ea24f4f0b2182834d52e169d391e8783b76131e5504a985d9550120c4549048783dea121e450b228253c169e4ae52e728308ca826091b047982e2c18560adb06e4b33843da5f509a57295995ca12169d6dd07942614921e5504a98354cb1fa0b8318a78258d02c208670533830ec1276094705bd8205c7d42fa092a098246cd6ce08f305a782e2c2e560adb06e487b4c3f520d9506d985ca5e4120b33066785c54d5f5fa098b2497394deae5c5738c785d444dc65af504587c8261a260809069274826170658fcc904c3225b011e209848d8346c1636171b047982bcc3de609f305c5879ac3fd60c5b056d82f6c1a56166b0fcd85dac1b360d0b06e485b74864dd809a4c7828449f1e5412d404f40c43f9dc809859c821142f5ad7f10f07bbfc41b4a17a504328333c3e9e528f0fe785844a9f5eff1e2588eb1414861fcf0f4eadfc68192aaf0ebf8c322414caa4b0f3f8f0fc42f1e0d0f0f878ae3c111e0c8f0b9b85a3c3e2e08450bd6aa1c547e22c51044db97c48161a3f1ee989bd3b87e309535ef883675b3e1bdf184ab859dc16be083f06d7821154862328efaf8f02c596e2168b4418997bbcbe3089b054d823cc3de60bab0f6d9fdbbb3e3d1f10fab82ddc1b7e17af042f85eb41822e260e8f8c31142f5a86f15f788203c1ade0c1120fd6fbc6100209532853826c43c021e490f5b9807c1822168b60589d94411e6406f65b861bc6132e76ef0b2b83044121617f118cc6abc67282d8f10bd78593c132e1eb706d7835bc193afcf10ef4bb3c3f9e317ad66788311559e2ecf1ed988343b59e30c895a20733c611aadb31068787c74899e0b837f40a13c5ff820c6ec278ddbe414deb8f1a5a78fb13b1e3163d04a9821151ee20abd0b5e85b4c3c6e080f0bd6b83c6193aaf7125d182e0caffadb310627830443e3a41fad7b8c77a5b6620c4ec7b8c5eb54d6291b105f4820058f6297b14ab885a0411921e010f248327506e2db3165b8c5cdc18227f4d0f458262c15e61ef304058242cfbc18371ceb8997bdb662a0b10b9b675c617062c51044d823cc2d1640030b9b87c74c03d95718400a39c419020c9d74b88275cedde160b4418a9383d2e30a753b778582c161608f30ef98226c15b60b5b16288fb949e620bd7060887eb43e2e9e41359882fd42f198e718400858f5f0e20d010f8082cf415de0c9d4638834fcab52168f0608bf1c41a360b1b0b8d82bcc3de609f304058262c1a160ab1641882343f8e33ec50b9f87eb5e0620b830f8eb0904bf1d8c718524a6cc42d1ee4714a38c7c749b5de471848d823cc2cba4aaf12007e1c72e620a492932a6cc5e0e20b0ed438d5ea505c1c871993d9bf3cc1ddf07184a9a16c4170635812a2da0b8410ce0a67176c8363c1876) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d7d33428587c18620a5d73acd0234d852a410e3acd5be417064435051197573b6b31e550b0a8284c19e21f9905129d66c6201b359ceacb8d641672ae60f1acd6ebd3e32c35984378263ca8b60b83354b9000b3ab30a0d7aac82ce4a8b6a5596c787d5672342aaf120648343c805ea55985c19bd338ab30c010f2a878f42e820d19058c87c642d6e0dcf059787cbdc0520b1d5f2caa0655ed21e4f041785d95ecb1be598517a71641b4ac599053aad9643c9ef659c2cc967ab6cb31e55053285e9410ca090f355582b3c119e0cf10ff482d7464be0a1326378309314b31e3d06a982b0c1b7a08330b3f934dcd436c87105c194e5378b317656e2ce46855cc19c59dc2c82c742d3a513d054787a3c3f1e1e0f06278293c112e1f3704878213d0291b8598f1e8354da732167d0f3e825f4158609330699858dc3fee172f0f5f87ffc1b7a08330f2aabc6412de176573cc944f4113a402f05c194e5414bae418f3ccc213d3e32167f046182a45973282195c8cb8a04cd0a4d36e5ccc2a543d2a1e5f37f78587ba7330c010f2a878f533320c19068c82c643d2e16b706e785f3c165e0aaf7014abc643c9e17650f8e8243d0b32c599cf8c820bb0b330a49046182a4455de0c78ccccfb2642eae0d770f6787d7c11be0a3f0b1fbf2a43caaaf19041e82ebc2eca1f1d0547aba653e320aded74cc230c1522ba995f0cae464cd0ae2812b7c98c5ccdca0cef1ef1bb10375331e5504a985acd04320a5d780c82a542cd21e95047987fbc11d61eeb0b22aa5042c9a766533728228c1259ec998600878f591321f350f5a826d41b6a0bb5056b823dc179e16bf0bdf87efdb1331f81052085ef414fadde8e44cf5c64186e0bf70497832fc17fe17ff5d0c879543f1e1f65578cb7c67de329f19a21a96a5bde33b719053f6bc6612a67efb540cb9b841135b719ab0aa2d23ae331e55570cbda257432f319066b87ddc177e90190b47a05242e3a1f655bf8878fbe63309531ec1af865723267a5714095be4cd0a08f33e2f9985c4ba6e4016e0c879ac3bd61feb04b1832c418da171d065182ecc10d217d17d0c6e4662c7a4435488c82ac4199a35d304798226de2c27efb2a26644662c7a160b6e0c823cd5032f1612a266f86612a6095506ca9adc5e031ae1986b1834dc141e4ba305c1ae8652c332b8f062788abc80063189354b7e86613ea0a1cdd0cc7c74a279da198f2a82cdc2c1e0a4f047f87bfc16de1f6567d485c7412fe5a150461b7903043309530b59b20642da9dc1984a98782c1a160af304f98586c10d64f34da0cc5c042e7a0cbd7144790662c7a67a504798226de2c22f34dc0cc795410de176573f47a0662ecaeca0d40cc2ce550e1c8198bd59ae9410d5f0198b0582eadcc820cb0c80cf00642f5a0be940a4700663caa0b1d47f485a3c113a1e3f0bb28b33c5dde8e88c7f4c5c743c7e0a91474475fa619ee97e98b8eb6523cfd3167f5730821bb8fd30c010f1e87cd43d6a09b506da82ed415ae1777047b8237c2d7e09bf0fdf87e04148217bd053e82fa5bbd1bde98b8eb6623bbd3dd69058ebdba41672171d049f87c743d1ea871059fb21c43e7e1fad525482924a8b65def0bb087dcc6ff2178d047985bbc198e0ac70b2d830ec2c76096304bd8309c11f608a3147787cb4195a46d3057485ca3edd31e550fd7bf5a419120b657fb482cfc2e3a0a490f2a8354c127e0a913ef78230c198e0ac70b6387b1c138e4895061d858ec12760d3b0b9d85d1412f617fb0b4385f9c3bf60b470b3d8779c3c0e28ef1f5082124c7de16530f2985ca42fc61e09047487da416663b910f3985d643c8a0a790b9a834e413f20984ffb4c35355ed2093f67b4a54843e7daf69eed0a76839ed30a4906a982a44fbde08c3066387b1c18760d3b04bd8309c2fce167b0ef38a3bc7d42084906248594c3ca617710bf185ca416661f690674a5283fad31f1d0f476f5a70a427c1aeeb4e79a42ec2d5690f47be525b3128aa90548824fbaad309530644900bdae9250a725a796a1c1706093f0632828f410e60c9d044f83174b49a0a131371835b4167e0aa71f62858ec3e7e0ac72aee679a63caaaaa9059c85d95b312093f0461aa9a4191250a7063283274113e0c5d04268284c158e4fe306b66a9a720525d6504268331c158e1ec7061d858ec1a76097b061385f9c1b7617c70b3d8779c51de3ea10424831243ca6165304f88784d80d2a869052e97da4147a7e21048d99b7418d9a869859f82925385217710f9f85ca43f5a1f690674822b380d3a329059f98a3c1b8617790bb8879b413a20bcce7d4c78f41aa60ce30571b4d23af530c010524825041a521637059b87b5cd19eeda90644900bca14e498f063287e94193ae2517f409be543cae33d7042bbcca41bae8e413b7c85f5bdb5308970f4eb96a546520dd77aa085f5d2b531fad7818796a70d520a5d71288795412a6ce112fb48288c147a179737ca91c5c12361e45042b823cc14f233d70b95879ac3bd61feb056d82f6c3eb21e57063687b4c174a0d130b4a8249417da5c070604827d30d530dd77f409dbe5385217d6cd54c79543c8a37d2d554fcaa5cb628aa9ecc4b4aa3e553a7494424b4aa61b2e0b6f0fd7825bc136e1e6f52247f2a614920d530f72827941bca0be50bab835dc11be1fdf0b1fae2a572920baed254cb144695684a9844d8d2c48161b8a98f2a82ce42ecad989056f8230d6e522eef054885c4410760a8f061d9429c2f0e0c650fd2832742e3e1f9f050995b74b1de0a9321436dca766520c89064ebff0516521ec7069d8779dd652171f0632bfd83d6531e55050988f45d5418b29dc7899b93e6530a5d3e0b6cca6151e1e9d6694bf4a5465308232acbaf205bcc1fd29b147bd504cdcaa9413cf387fbb5a531fad4c18734a68a5e9a29749482974bed2c829051e8288c8e2e0cef1ef187fbdf242f8291dc77a4a618021e550f6fa70a4cdca09df066387b1c138ea94144149a25c3f5a6aef061d834ec2e761fef0490833c41076167b0f0387d042e3e0849053c834243c8a) (ReplayFast.packedGroup 6 0x84905277f61611fe1e55053a82934fbde68b17bb0b1614126a1e451e2c82fbc149e484139937161618021679053c82484a5b9d985aa7d9fbed5032545b6438825fc153608ff05c19d7543dfe1ef36f2087e2ce64e0a4edf42c29241aa6e505059487b9413ca0de505f2835dc1b9e08df0fefa6a158d0b7efb044d82a6c11e61ef3316466a16175eb8a94f8cbca13950b08075c1489eabe50b0adf0461b8a141522581af142d606d390ac285ee4282ac42ea2720d06e477217edc2160ace42c30043caa1e3d0f6f829d55a0af7050fe6afc15a10a0cef257d8f7edd88235873ef7859852982af4112c982cd41306acc1053c7421690820dc905a882ac42c1608f3066eb66037e0b1e550b2287fbc2c620da320469b0a46179f7058f2a8277ccdca1fad066382b1c3d8e09c7061d858ec1a76173b0433877ec3bce1e077594af41414f20935069a9abbc2ca61e530409b06837a0b1e550f1e9a25c166a4258d682c7954adf2e28106778277c3c8a1fad67b07941614920d534c0282e743f3a085d05fb82cbc2d7e15ff0be4b4814a9f67efb540cb21c414fe089b054d8d2c416fe0cff047987bcc13de0a750fd6a6b642c161f8b0558837242ca2512d04e687e3c178e17c70fe3830ec2c76093b041d8219c158e08bb2854748163cdedc053342910d5de321f8f50ec87c74c2f5dc0585bfb6014886a0a7f778cb40c414ea2eef0648820ec187617bb065382db41ada0a130f7876016805ee1d8cc02c30043c7a8ef90ba083464163217190f8c85adc3e5e17810fdeb80a43caa166378fc8793d87f20d4d33428288c17060d4f0f2287ee4100e0c070b03830ec2c760d3b0bf3836ec3e0e0ce70ef38fa843ca617e30b918a6243bf20d1506e870fe6145e1f1d0487b1665bbf31e55046182a4414ea8599063c85fa4100e16070f038a71c18760d3b0b9d825ec3e8e167b04e3937bc109276f95fa082133e3f354fb3f7daa064105e0a9b1a58828bc3de60d4f053a87e2d6cb20dc93116956a4121d8ef9e3f4b8ce418020a494e7c85ec43f620871063887fdc17020c4105e4826dd73b2e2f9064485e243f127425221a91853c5f31f37391e83724171608f3048d9e06c810d9cf9fc7c83224805e723d05c1910d41b92b81905c5bd56411e65d5d048da51c3f1f3c8f96e2c8343d3e32c3592064bf3c391f31e3d06a982b0c2d8609c306de820cc12de084f5fbca7c657031bf798f2a82834152208c35abc8288c2bde1e457dbc859741b920b8b25bd823cc2c162caefdbcc20042cba0dc905c585e2c3f1608f3057987bcc2c16081b0b7982fac19622caf04c0831b42d420ca10fe88587c107a26e31ebe88d8c1439b579d4b0b8a049a6d95798f9a8335c3eee17cf0faf832fc3d7e0bbf480ca05242f5e0b1d60bc85c743c7e1f1d0b47b85e6141a20ef47b8705e63caa1f650f8e85a3b7cf31fa90b24b29e43e6a0cd70fbb85f3c3ebe0cbf0f5f82efd203281490bd782c75f7b29999053285e9410cad4313478729e618020a494adc859043c8209410494834a42c6e0b376e3cbef6568f1dc79858e96dec11e6089b3f7db6624193a1ed6da3ce66641aaaafb94f8c87b5dbf720d9764389fbed5032545b0432829942fae34b106eb82e0c14ae68cb044b85e5c14ea0cf12fe7831748025dfb985488225c3e3a95d8d7dce7c643dae87b906cbb21c55032545b73dcc5f5c1bae0b834ad461ee6167208c37f40b8945bb7266850f2a829741446179737ca87914174a16dd053c8795c2fb208570618b9d63bb730dd7053a9dbe4109a17d7260d823d42c1608f34788656e63c7a0d534b9c835f416fa0ce3057187b8c146616330f198583d6372fbd97f5c6c6e6163a5b7b04798226cfdf6d989064e825fbfd730c01495c82dbd90e254fb3f7daa064a8b61eff04bf8226c696208ff05c19d7543f5a08f30ff98582c8bba0ab10f738779c11a20c3b069d82304d9dd92b9859c829243caa9999685cba2e412fe08c322ee87b9c13ce0be7061d858ec2e76097b0fc3879ec2e5298b9052783194173e1e152a0d662e6efc63a66f45cc2835ab42443557b482274d436da18e85cdff54170608c32b7c900bc12fe62bf05f78293d5ed20d110f888f75cefc608ff320da6f641075973985248354d8ab2c7e977ec82ca43dca09e506f282f941aee1fdf7e5482c75f7b2833905d7b8ce6fdf6a81942549516b06730b394f8c82b7c11861e554ccc835543e3a0a8f0548bf8e4cd0ac8290511833bc3c8aec413e4bab04412ea0c8d589c87e7c174a171f0678afd836273e4a1053c8201c414e0c3b05498291c2d49fe398f2a87b7c14ea0aed481c85c7c174a1f9f4b1c9a86cadf2b038cb1cc3175d4720c3b04038331c67ae66e50ff7a3904c881ea3986008795410760a4706938219c14daf8390677bb0e4126a5577047887d041a120c3905527b0e71c8266e505638271c2c76173b0efd82a9c3c0e0b6d3b57823c57541f8398f2a878f43c8a3dfb7620b92842efa084d0b4185a9360730cef76b099b9320730a130678820942f0e0c47061d85cec1a4e1ea726177bf670fb20b1d2dbd823cc11367efb4554b66256e921e9d4aecb1d230fb3bbd97decc369538b1bbd9ce2c83555d7b19bd9c07091b4bd7b30c010524a67642f621fb10438831c43c521ff705c0831041792cdd904db9fbec14ca08651a589d9ab9bb30b395cecb97643e6e781b4aecd2d3cc899e5d9864487e242f124615221a91bab73b3087b2c7d9e20333b30a4906a9b2b64173a1f9d0affa6b643cdea1d970ecf7c643f1da1d98f1e900bc18ca1fa505c1910d43d3e165f053fa2d2414262eef041d82cec1876173b065387b9c3cce0d6d0529825d498819ad9bf7d8299469625a2ee56cc78f41aa6b3590b618270df9b2096f2a7daa064c8aa545afe6cc79541672f0d90427900bc18ca1fa505c1910d4baba099f0f2fae064144615ef0f22858543f3231010b83830ec107616dd1777bbd63e1b31e550b6eb1d642bde1e456dac8267c174a1e5f4f8cae0641522ef5985068230d14b2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81155f0a70456835eada0c08ae58941486bde8df0ac59fc3caaaa15201782e0dc98a34ab1fac85d8412de5d5d0fb9833cc2de6176506a6823cc15e61ef35eb4a5053542b1e55042787d943d3ae4c50bb0b08545db234ab5e327085612de08c35c72975741a9abd697bf28226c19360a9b047982bcc3de694158b058282c145617db0fc58272c3db61e550b1e8254c3cc60a23041185f0c2bde1e790f698b29c3c8a160306019b89c2c3e3d7d0f2f85a542ce60ddd4b7083723efcba5e50fb9833cc2de608f3057987bcc17560a2b0bed87e2c13961edb0f2a858f412a61e6305118208c2f8615ef0f3c87b4c137a1e450b01b6d64dc4e099f0b0f8f5f43cbe169505d29bb942daa0ddd2664697963caa163d05118208c2f8615ef04de879142c06db5904cfb87942c1608f30b2ebc583c3cbdce5047985c2c3c96092b050d85d6c4abe0de32fb48200414921e55062e9a2142cba08b16190a990417a217210b0f8260455e63d7d04608a3bc3cbe0ba504e285f945ac6ace506e885ca413760c55061d9f23bb9cb0c0b78b095d15adc1ace5860085dc465a60c490b288334410f608b1061d82f44107616872e9f6e39778ca90e5044d82a6c11e61ef3050d8596c3db6ce6504b1643963caaeb65047982b6c17b6c7650511857bc3c8ad1210b0f8f5f43cbe09533ecb8208c3da60d13056e8e39b8ecb4d370bbf87f35768237257da0a1593d6cb160b0b858792c12560a1b0b2d85d6c12c6ce650b6d87b6c1bb60af30f79877cc3e561e2b054d8312df2ca4d370bbf87f341b46bb411b928f78d0acb2e4d190e7e5963caa163d05118208c2f8615ef21ef8378c49a2255f04de879142c3e60570681b6d647afa099f0f2fbc904102aa1a117317399612a68265064d85a6c15e609f304b58206c2fd60c6d6132b5d84104617c30f6990f7c49a2087306519bbbcd10ab5c1050e821a5d1c1c265b6db8254b04cb7d971f72934db78cb6fcf2967b5d8338cbdca55c3285ac42beed4656d92828454949d4658f2a82ce4182216110b9b833dc3ecaaaf0dc32c29243caafca5059c830442c222ed90fb9833cc2de615f3047982bcc3de61df30b0582eac2cb60a0b0f6d87a6d2f4a1e290f9b949943eca4d78cbd2c254d774a16d305ff879fc571ee0f0ddd2c29241aa62c5104b18370df34a0b9d042e8377c14fe1f8f2932aa06590e2315105bf833fc13de1fad053a87b34178e17c70fe3830ec2c76093b041d8219c158e08bb2e447e697d34a0cdf19478369555e1e9a58f2a949955032c87120cb8c545354aaaf106d2858d43faa1e650fb282c3c111e53092ef082f0c152a45093c2b822642ca208050b8387c1c1876163b043382b1c6b02f9b0cd52c7954131e087f0fb29fd2410ca17a5064f8297c14260cf1367587fa491ddfca5ed92828453149dca58600878f43d6a09b506da82ed42eee08f70baf85afc2f7ed898d252e62942d620cc90afb8203dd98a1736cc52c29243caa51bd0fb985bcc2be608f30f79877cc2cb61edb0f4db9c943c5209770507826dc783ea7490bb29065c62a20b1d1ef1a5c96db2e2a66f392f589417fe4ba306b78313c571ed208ed92fcc95c64a0a0f0bdf879fd1d120d6ef992c5ac42eee0cf7474487adbc64b0c010f1eb34943d6a09b506da82ed411ee175f0b5fb62639a4b0a490f2ab84943c520977057b826dcd7ba17654c9287cdc3d3a78811533664961912498f1fac87dcc2de608f30f798246c3f1642faf092f04941bbefec4e092c79553c4a17656818829fdb8b19e258f2a879bdb692086f557887d94628db6259ca0b9893ac4b3c1f4b12c5c754e91e6258400b409411020c8104c885b24162e0a9706ab8235c3fae0a370f1b824dc2c0276ef0b058782c12160b0b047982bcc3de61df3044d8252c1196176b05adbe0942dae1e555c128265c2ecaff0168187e096783e2e40dc12ce46458a23c41279885b5c1b4a0a65043285e958461d0258b1e8254dbb8a0abd0b5e8358c2da60d3704078283c155e0a3f0bdf82ffc3ffe175325d182e0d978a0a430f3fb6f1419121e9d4b0c76f16189e498f053287c74da79cbc586b7879542ecafdc50627b0f143cfebf01681870f16113a4b4f2af37f7161912169d4b0c777161002163d74e287a0418320a190b0c8786412321697045b82adc2d9e1ecf05e7824bc2e5e99c58657ad063d38be6c5047282d5c2cee097704e782d7c2ebe0ddf0bef830fd7d8afec5df30836bb7d8b54fb3f7d8337c113608f305d58ca3c1b4a0a650bd2821952461e6c58400b93142d0216b10b8b832dc3cee17770afb85fdc181e1e010f24a33142e6eecc5059c879543eca9cc5058e87a75b2920cf6ce62f85e5afd1ecc58f2a87adc16cadc58c662c7954191294c55e2c87adb298bf5f13fa6793163caabe794abcb6d15f68ad0c547808793cfdf60a9b0f7987d943f1673270487743178fd21e550bb2879543ecaef45052782dbc931e5509294b7bd17ae8a084f04b7900bcb35ea819342a75d178d0a09b7068790f74175e1f1d40a47ed171e02c68506cb76d1618020a49632287904128209290694858dc166e08417ea282c74193aaa450f6b7f517ca8ac68506cbbc5141522089724c783724171608f3048d87c74810de545cca28365ca9f6a8192a2db21c5cf721ed6cca2c2ce5928a9f19346772517fd02b14578a2e7c643dadb1458506b8945428ac28506eb685163caa1e3d06a69dbe414ea17d73ef7b8a05a10a17970f22a6aa414f209830bbe8319c6bde7c2ee322f2914163ae02963f4bf2a5548a0c9d5ba46a916a9f6d988e522c78f41aa6be8506be82df419c60ae30b71828cc2c661e330b07831f43fa6d98505b7bd115688a7fd4fa22e9115688b0b83201799a15c502da18d222c300414921e550b3187f7414a61ee704f38779c17ce0c3b0b1d834ec2e76083b06e38309c134e1fa7057382a9c2c0e1ec70f3da7c6412fefd8506a699a157ad21e4d0f7f8288c17de1e45053c8fb1c42260c0505fa830e414c21e6105318357c1a3a16ad0beeb89842ed2) (ReplayFast.packedGroup 6 0xab70b67878bda129ab75db1285d8546ea1f5705bb82d7c117eca550b4768dd72aeafd751ca0a35d3faeb9d15049b87c5c2daeb625474483044132d8d75daba830fd0e69b575d5da8303d00e995758b5882c5c12ee1df7652a87cdbf2ebc975058b82adc3eee1df70b07a7ed392eb1e550f1e8354c3ecaac75067182b8c2c6609370607832bc187e0bbf0eff831143caa0be90bd6ad8959f521761058e9df8d78ea2ed91a55beed43ee616f30af985e9410ca08f30f79877cc1abe3f110b2d87b6c3d364197048f85e544dcdbc7585b7ae2d41186ad4922ee6b1d6188ad4750f1782fa42f5aa734ea3affed548ea3941743a691d75f6a0be90bd6ad8942c221761625a878fbd0eb17ad403a85b2417d2b6250bb0b12d5216a16d704cbb5ed5b311807585f4b1ed3ff6b099d0feb832fd3f6b0c4505f4a9ed35f6b9d150fab82ddc16be08bf4bda75ed6163afb34cbdae40642f5de7b585d6a5a534f6b17ad63dafa7142ec28734fddac254c2f5aa81974e28d2adf5c1abb5ce8a85eb58fd2e9c5652a85d84149eb864f1dac30043c7a1741060c8346416321719054b87a5c196e16b704e785f3c165e16af0bc087ef5936a1e4f33b78b1443d361df30af985eb45db2b624e4dac2ce5c96a8f010f2aa7ad41a9e1e454e8a85eb56c4ae0290bb082c752d699eb58bd6b80a4163af6b57e2a8243bed6b9d156efc8288c145d96b58bdc8201c180e0a070b038781c1876163b049d834ec2e76097b0fa385f9c1b761f070f238339c168e167b0ef38271d94aa08c31f508243c6f8e1e5314778312410929d1526f7aa723c96b082f05d6af7a3896b9d150506a3a2555e1b8b5df9abc2d5116a1ed704bf829fdcfd188b585d6a38d3e16b0adf479a82eb5822990b58422b02d5fe6a16d6e05ae7cd419eeff3585d6a5fa37e6b093f05d6b1fa33e6bcf3520d782b7d6e69cf35db9aa3cd615be0bad731a6dcd62f5a776f0f6b825fd0e69a735864b85b3ded118735ce8aa0cd3f66b0a494e8a82ce5fa6a16b10b1482c5c156e09770fbb877dc2f5aca557b1a82e15066b9c6574e27f4d76a6a08e506ab879dc3d9e1f5f05ef85eb594aae634da9ae74551d12d13505c185eb5b26a1e2f045fa589418fdd935ce8a831156c4ae7157fcab78d42dae171d5f8a744d73a2a0c450bd6ad8947282e7157fcaa78d5bc6b98554e32678d73a2a1fd70b6b9000d2d298e358b8eaac53ec6b0a494e8a878a52e4a09b6f31ac29243caa0d53059487b9413ca0be50bab835dc11be163f054787d9500aa0b1d77ea82e0c188a9fd505d79916c2e3a1e554e8a82b7c6b022ed904338319c3ee616f30af98dfe41876163b047987bcc3be60cef0b8387a1c2c16165b0f6d87a6c12c6419706e18228c3fde0a450bfc826142ca20bd1045867f5611864f1af7eac79553a2ab5d506a683115f952171d056fb455414460cef540c82ebc3c8aec4169ea9d0bd3a2ad1210ff7ab04412eafdd4e9eae74559052ac1104baaf7543fdefdd5e5428ee3b7bab163d0b2e820f414ba08fd06668b29c2c06c320daeac7b7d8baa0adf062285c75f951c5d58506aad54175e0a910622bf2a539aa9ad558eaa74551c82f704d8eac79553a2a0cef0f22bb10456bead2904ef8d61c17a26ecf047982e2c11d61eeb47888c2f41b92164d15868228c3d46082d3b3282024152a4beecd6ae745414eaf7050fe6acb5419bae9e0d96ac79553a2a0cef3acbbed05d8821fef04268ee3d2982eee0ce6ae74542c92d0d50479823ac3dd6089b0b26aa35414eaf705066e9b125d3c208f50677bed05d882084cd46ae7455ee0a163d066e955945e69d0d5ce8a8596d1eaa0a757b82833743cba8641572087fbd7a22a941047a821331eab1e554e8a829d5ee0a0aed0fe6938bceb2e0cef1ef187fbc771eec4177709c07b56ab1e554e8a82ce4108ad15548aa8592590e2e9c504ef8bb646956ad290fb9833cc2de615f31bfc82b1c11e60af30f79877cc19de163b0b058596c14161edb0f4d87c1c832e0dc30ff79e15c148a16510bfc745562ec2e9c4c8aac79553a2ac87174e28277c5db234ab569487dcc2de637f97e708331c11e61ef3067782f4418761ff30b058596c3f16168704b191a3c114626a90ff7729561912fc550422b89541b9e1f5f622a789572e621f350be787c751b29fc55ce8aa115528aa1f35066b87ddc2f9e1f5f065f82efd20aa17aeca2af81541b9e1f1d402a711563e3afca8c22ae5a54113a8a950fafa015330ab9d150f9a8335c3eee17cf0faf832fc177e9055e00ca3653c0ab1f1d5fca83115c05180558622bf2a3ff2b0c977b446fe57f72a0991058b8235c3fae09370b6b831153a2aa79504cbb3a551d11a795859ca74559d2ab048fdcac20054b2a0b390422b1fa51b2aaaa904d882ec42e6e0a65300f85a2c131608f30f7987fac11360c5b056d82c6c12b62c5123d7636573a2a0cd705bb87ddc197e0bbf40a4696573a2ac9950f9a8335c16ee1f77065f82efdf31217aee4cac31158fd2b69560ca85c5c1b2e8f01674ab5ea3832b1e554e8abda555d2a16b10afb8303dd031ae95c74aa40a39d2b17615b1263a57324ab624fb4ac7addb691b6958f6b833dd6e9196958506b9a567282171d694aa2a55212a0d0f0bd78593c3d6e099706d7b5d23152b0c1904e785f3dc129d2958422b725418320a97065b8273c2f9eace10487772573a2ae4950f9a87d5c19ae0b770fbb82d7c197e0bbf7a24792561002163d4e8ab6524143216190f0c82464192e1697045b82adc2d9e0bcf684ac24bd33899095859ca8253c12b0c456cc468257ce2abf15044e8225d9629bf158b1ea7455762a1f350f5e87d5c19ae0b770fbb832fc177e9018f38ac255c12ee175f06ef83115a901bb158400bac541102ab14f58afda25562b0c456ad072c563caa9d15044e87c5c149e1e8f0f0785a3c191e1f370fc785d94188aae60ce8ac78f41aa6167d0f3e825f4158616c30f618270c12660d33051b858dc2fee1ff70b9785f7c3d7e09ff0fff836f410fa08330bd68311417d2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xe634f886e043411ca0d570f3b87b3c17be0a3f652a60437dc1a0d2f05578311417d2e3b4f706c3004149294f50b2082504132208510628829441a5217170b4b82d5c19ae0837069b82cdc10820829062282fa42f5ab6250bb0bf0343daee6951d62b53d3f81b0a0d5a7a8225c3caa9d150fb287a751fea0b391a558bb6505c2c8717dda87dcc2de615f31bfc8375c2fae0865047987bcc3be617977a7a8295c2cb61edb0f4d8d6042c2a419704338370c10ae0c3b052285c1c2ff18ff586cb92f750dea0dd70576879543c7a9d153c40b8945f3ea0a230bcb8791535520a7959faa28442ef9b3f58f1e8354d3a2a086706338299c1876163b049d87b9c3ff61e87040b8fa843ca616530bf187a0c16665eaf0f39825cc130a0d38fcfac79543c7a16634e8a8288c2f2ed1210f22a6aa410ae0a7919eb820e42efa086706338299c1876163b049d85c1c11ce1ee70fdd8205c11123ea104248794c186a17e3541461bd73a2a0d4d7a7a85f5c15da0cdd053abfa05c4a27def047aa8bd42f2eacf574f068bd63caa1e3d4e8a8791535520a7904c1a33d41819acf5d7208308d7a218cf5cc488231be9eb9d154ad46d3d619128f74ea7ae42d5716994f5cc7a8235c179e175f055f85efc188a17ad63f4663d62c7a09534e8aafdd4157a16bd06b182b4c3c6e0c4505f485eb56c4a17614e326fdd7f2ea0c450bd682fa5cf6af77555ba63dd63e3abf94fbbac20042c7a9d150f40828642c321e19048c8325c116e) (ReplayFast.packedGroup 0 0xbe90bd6bc435021a08e506ab879dc3d9e0dcf0faf82f7c147e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124)) (b8 : f 8 = true) (b13 : f 13 = true) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = true) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 27, 65, 84, 87, 93, 97, 106, 109, 113, 120, 128, 144, 213, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 27 ||| 2 ^ 65 ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 109 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h27 : (2 ^ 27 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h109 : (2 ^ 109 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h27, h65, h84, h87, h93, h97, h106, h109, h113, h120, h128, h144, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem Packed34Bank.L0Proof : Packed34Bank.R2.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b13 b32 b42 b43 b46 b48 b53 b54 b56 b60 b64 b72 b106 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3f781f7a07bd0dde05de80ef61dbc0dbd02de866f026f700de0f5e83af40d78357b055e015e872f41978097bc1178017a1f3d079e06cec0b38333a099d00ce0f4ee0e9c069d0d4e82a700a761c9c0c9d024e822700277c3e381e3a071d0d8e058e80c761d1c0d1d028e8247004770f0e070e818743438143b010e0e0e830740838103bc00383fda0fed03f60df6c17d807da1ded06f602f6e19ec09ed00f687bb03bb606ec1aed057680bb073b7e0cec073d0d9e813b023b401db0fb607b681db436d816db80db015b412da016c1e6d839b019b434da0a6c026de1c6c0c6d0236821b001b61fac0fad03d686eb02cf7019e05d6876b41b580b5b0cd604d6806b43d581d5be06ac1aad055680ab072b4195b02560456802b43a781e5b81cb06cb4165a032c1d2d834b014b4125a012c1e2de0e2c062d0d16828b008b61c2c0c2d0216820b000b70fe607e681f343798179b01e606e6817343398139bf807307b341d9a06cc1acd0566c0598399a0ccd02660466e00cc1f4d07a681d306d360b4c034d0ea68353015378253005343c9a0e4c064d8693029341a7a024c1c4dc1898089a084d00260fc6c1f180f1a1b8d05c601c6f8763036340b1a098c018d029ec1d180d1a1a8d05460146e1c8c0c8d02468223002361f0c0f0d038686c302c3780c3074341a1a050c090d8043078341c1a060c1a0dc1418041a1c0d06060206c1018001a1ff507fa03fafc37e817ea03f50efa06fa817d619f409f500fa87bd03bd7037a0d7a82bd405e839eb027a047a803d43ee81eebc0ee836ea0b7501ba0ebac1ae80aea0975049e00bae1e740e75033a869d029d602741c75063a811d021d7c00e83f6a0fb503da0ddac1768076a1db506da02dae19b409b500da87ad03ad606b41ab5055a80ad072d7832d012d4116a00b41f3583cd004f40e6a1b340b35c06683a6a0d35029a049ac3c681c6a06350d1a051aff011a0e1a830d40868106a003587f503f540faa1bd40bd5c3ba81baa05d50cea00eac3da81daa06d50d6a056af016a0e6a8335409a811ab006a0faa83d5436a816ab80d5075541aaa055409558055079541caa06541a55f052a012a8715418a808aa0855801507e541f2a07941b95c1728072a1d9506ca02cac3328132a01950f4a0d4af054a014a872541928092b044a004a83c540e28362b82c500c543a2a0d1405158385018543c7a1a140e3df828507054182a04140815000ac3fc81fca07e50df205f2e03e40de502f286790279601e40ee50372818f068f7828f06b9415ca02e4023d87390339409ca08e400e5c3ec81eca07650db205b2c06c83aca0d6502b200b2f8799039940cca1a6402650e32c08c810ca00650fd207d2e07a41c3d05d280e9076960da405a50cd282690069787a903a940d4a1aa402a5872903294094a08a400a5c3e481e4a07250d920592c06483a4a0d2500920f12fe0e2406250d12828900894384b061202128209400483f8b83f1030f40f8a1bc40bc5810f00f143b8a0dc405c5e19c409c500e287b103b1606c4083d0d6282b100b170e620662813141188018b0fa207a281d1436883a8be0544094500a28791039140c8b0d220522809143888188b811102114008a1f840f8581e106e14170a03841d85e0d84058504c2806107a160e8406850d4282a100a170e420242800f41108010b0f82078281c143608160bf01820e82834140a08120a01058781038140c0a1a040a05c0408180a040504020002c3ff01ff207f90dfc05fcf0fee01fc83f740fb81bf302fc0cfc827e403f03df383be01be435f20af802f9873e033e409f208f800f9f0fbc07bc81de436f01cf3033c0d3c829e404f038f3831e011e410f200781fb983ee01ee437720bb803b9e1db80db902dc866e026e601b81eb9075c81ae06ae7055c015c872e409701173005c0f9c83ce40e703673fe0b3803390e9c834e014e437bb049c05ee80f743bb81bbb868e028e404721c380c39810e020e400721fd80fd9e07d81bd905ec80f6077660dd805d90cec8276007670f6c076c81b6435b015b3016c0e6c8336409b00bbbe08d800d90fac83d601d6436b305ac01ac875641ab00ab38256079641cb206581a5982960096438b20c580459e085800590fcc83e601e661b980b9901cc87660366702cc0ccc8266403303d33074c034c82a6405303933f064c024c8226401303e32071986c600c643a320d180519c123002321e19070c030cc3430143202190e0c060cf020c040c800643fd01fd303f40df482fa407d03bd3837a017a433d209e801e9867707ba41dd206e81ae9f05740174873a419d009d209dd807703da436d20b680369c3db83ad20d6902b404b4c02d03cd20e6903340d34f05340134831a408d010d300340fd483ea40f50375383b700ea43b520da805a9866a026a403521ea80ea9fc0db80d521aa905540154872a604a808a9005487ca03ca703940d9482ca435b80653056e0694814a412500253c3c501c5206290d140514c045038520c2902140414e00280fc903e486f202f2603c81dc906e4817206727c139003921ec90764036486b2602c81cc9066481320232700640fa483d240e90369305a401a4875241a900a93c129002921e4903240d24c149004921c490624016ee04481cdd0424801207e260f8807890dc482e200e27e1d880d8902c48262006243d130744034486a2419b8151380a207224191204880889802207c241e1207081b09e0b0803090e8483420242601081e09026e82370382703040d048282404103813060402048202400103fe3e0ff007f10df882fc003761df01f5d06f8817c027c700f80f7883bc40de035e305780178873c419e009e3c11e001e20f7103b80db8c16e006e21d7106b802b8e0f5c01710738819c069c60a7002710e3881d706d77f82d700d7418e21d5c07b10dd8c07603b620d5d06d802d8e19b009b100d887ac03ac606b00ab10158872c032c7812c022c40aba1f300f3181cc06cc4166203301d31c1a600a62093100980f18c12b81c62063105180118f870c030c40862083000310fe8c1fa00fa21bd105e801e8e1dd00dd102e886740274601d01ed1076881b406b4782b400b4439a20cd004d18234003443ea20f500751c36a016a203510ea806a8c0aa012a2015107280328fc34a014a2015d01280e288314604500851002887e403e4703c80dc882e4407203b2306c802c88264403203d23c1d200d221a9105480148c39201922049104480f2ee00901f11078881c406c460b1003110e88834401447c3c201c2206110d080508c042038220c1102080408e00101fe107f081f806f860be00e5d01f087780378781780678413c201e01ee183b801b8435c20ae002e1c39c00cba0ce102700470c01c034ba0a5d0fb007b0fe07601b6105b080d8075841ac302b004b08058404b83cc383980198434c20a60026187180318408c208600061e1fa00fa103d086e8071760ba003a10ed083170368702d00cd081174134003430f50075081a8435401543e02a01ca1065081280228401430f90042e801741e400e4386c802c8406421d200d2187e701484124201201e21e0e2006210d108288008861c200c2102108208000870fe007e081f043780178301e00ee0837040b801383f00e00f6083b040d80158202c1873003304098208c000c1c3e801e8207410da007cec168006821d4102a004a0f0f2007208190434801483012003ce87104188008838210001043f020f80078186e006e74170203801d81f06c002c082604173803030f40074081a043500150380a007204190204800881802000e743e020f000701e1b000b0101808740034060500090100808780076770700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad505088d2a62bca082e9254c59cc17360d529454c5ccc1aa530a99c948864241531e5b061d4fca62ef61e5b063d4dca614b617869394c2d24765316730f054aca610020aeb04f587ecc12e617b305f98874272531e8704c382e1c14b61e5b0fad8316c12760cfb0bc38371c18761707047d8ff22685309f30bf987ecc16e61deb064d8f6427f93364905578cd4449a2082f16648c32415aa17dd05d885ec410620b510fa88d4042c620a31059f821bc135a0dad060687d1417ba1f5506224b3262fba1f69186482ec4106229489864c5fcc16e60c9b0fd182e0c6691274985a482ba414792b4984618cd262eea0a9d05a64f52618020cf9047c82b6411720cc094a4c24c4167e09ad06d68303417b93649860082b5445620859168482fdc6112082f11c48599416ca096504778207c13b20a9504ce833041a0a0d89045a8332247130ad517b8880442cf2323106c585e2c176217b10fd9859cc106231310685858ac12520a6906a887f5469221795043785d1418893089860085b2415aa08c5046c827941a0a3f61066082cd46b2217a89684c30042d920ad51a78820bc118a1f59046c834147ec208ef066082454106a17a90bb2832843ed23bf10fd9827cc176208310622821bc1a622591059f4efc6100217b306858332c1b0209290fb8835442f6215f30ef982fcc18e6167304b987b2c3c161e2b06e2879243faa1f2506624d3c63eca2f711008859e41b161fb306858bcc25ee308010ef585fac3fd61fb30b3982dcc13e60d8b0b85835cc176217b10fdc8c4c417422e718494835441b012671860082b5415c20b191be882abc49621fb304f982ec42f62083104a88f3443d0e0d8705c38296c1ab61f5b062d85e1c177608fb11588348419821f110f3087764135a0a95059f834141a621745043748ac64d220ad49e58c3004192217110660492c61a161deb1618820bc40222f309f98cc8c42f612f31991882ec42f62095110c887a1c170e0a5b0fad824ec11f631311498c59a4125131318b6482b543ed21e310bd4821bc2e8a3f609518c23a4125132318bf982dcc19361fa29618c30043e220a9106608316c14b61e871fe8c5dd45fa30a5d05e64df46180215f919a889344105e1f1105488330418b60a5b0aed87a1c4da2219090e8c2ec42f620c311b68c2d441b0126d18b6485f4416d2177505e648b462bba0d529e68c27cc2f62095110c84934610022011122087ecc2f660d0b0fd18326c16e63b518bf98f94256a334411d284cd4610021deb0bf587fac3f66167305b9827cc2e160d731f28c2ec42f620b510fa88878274a308010b1e85ecc3bd61fa30f8d859cc2f161679053c829642cb20d810b1c826f26f230aeb04f587ecc12e61deb044d8f64640221fa296c8c22742e9135918b448c6424b23160d04d64e646112a0d5294c8c25741aa531918b4e83322432317750fe64fa46113a0b489748c7ea412513691865a8364a4d230b05069a82412552308d9067c4ca463bc2229185fa8263279231fb304f985ec26923080106c585e2c3f6616730bd9877cc1b020a3105d849c46137a0d530bf5859cc173523118f0c8246412512d119a208342a6a23086114c0494461a2a0c590fea830ac2c561fb30b39877ac2f162011043c4a8461a960c2b0bfc87f543df208550f25824a412e61f0a9808c7ecc185520118b1e87e0c73412fe18400877ac3fd61fb305b9827cc1ae60db10b18836026bc30ad5067c87de43e8a09b898f0c31cc10d521e18494830c41b012ee19050827aa6dc30ad50b4a85da275c3175d0bd44ab8673020cd10b8d8c08418092ce1856a82d5418ca0913058682ab4195a0a189fb0c9d8415a92f6184b9827aa6ec316730f7549d86132a0d049db0c5cd41b252b6185a68296c160d23618bd9836027ac30cc90670820ec14b60ada9cb0c5e4c58420d9304c98238c142617d29b30c20ec3c760a5b0fad82e9c1b4e3d209e30c7fac58c30b7306b94d1861ab61fa716104e1863c7a175b17d087d6c184e177c97d0c5e4c18b6095b1b908296c1ab60a13055387e9c2fa608e306c94e686188609bc94d0c2b2463431df10660486862d920cc9056487a242de217a89d50c7ecc16352aa18af0820441b0122a194108e60279430d5b0fbd4b2863f660aea9a50c5b6415b238a18bbe8a28615720cc09850c78ac41431fa304b98226a5e430cc11b90c316c12b60a5b06ad82a9c3f4e3d2196108264a5a43177d0bb082f1c61820cc89490cb0841b2531218fa6827324243163d0fa5877ac137a0c030f018361254432c210b5a4c88611361fd504b9878aa58430ad50bc982ecc1b6617d29410cab0410093021863982d2a40430ad90b6c88f025f830d5b0fe34df063be208a093e0c30043c7a08d9066c88f0619823dc18bbe8b7062eb61f5b0613497062d120ce09ce0c296c178d29c18faa85ea2638309bd10e0c7ecc3bd53ec1863987b2a5d83087b047c4db0614b6087a9360c5fe43f462ac185a58cb0618e6171a9160c5b2415aa093b067d85ea43eaa17849460c2f1c61830a5b041d48306124617a306c282c6c3f661f4a9da0c296c12752b4186648cd062d1217a891a0ce5042c793d41855c85df25a831e3d0fa18350c2ef9394186c68263412ea21418efa826f27c8334410ef54b9061002163d06c68263458820d0306c0825d413792c418bd98d1063f662441858d87e8a70830b1b0bd14a1062d3a0b1e9820c5ce411f1204185ce82e4a7f030cc90564826244f0309f10bd44ee0617261e5304a9824a247031ddf058f824a25b031e3d05a18790c2ef93981843687e8a53030c6d052187a324303174304a185df25d030c01041d821ec19920cf906bc8250c2ec2388106604d2062c76248185ad859ea71031e3d062d85d6c14b61f5b043d8309c19f217430bbe4ac063bea098c9980c3304460317a904ad8356c16753501840087a7c11be08bf11004c4063c7a179305618270c3c0a0aae9300c2004159e1ecf0be7888061b02092905398d0062ce6170a9200c20042f660d0b06c08357c1251) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5d179a4aed616fe177f0fbf823fc19fe17750fdf496d62c0609bc9cdac2004646234b5175a898d41b612eb58418834c4442a086f0b9c8211419f60a5b0f438c0d2696b393506d8858c41a62093104378d1046e692f358bba820b26e6b0801060085b2415aa17b306858360412520ac10fd48a552726b36350fd182c6c3f6617b306858f3526c6b0801131ac2ec42d823234951acb0d4100132358400891043f662c358bd987aac14d60d810ba68cb52606b1f8d052e820b27fab08010ef582fac2fd61feb0fd9831cc2ce60b7304f982c6c2cd6170b06d582e6c1ae6174d126a8f354176216c106c08cb5613420cdd05964f3561002163104988b9c249ab0c010b6482b545fc217b106d882b042fc20d310498820bc10de09290fd48a9542f460b83110a8a5561982165b04ad8796c1ab60afb059d8a70452f12a559a4a82e4a64ab0c01056a82e4c12a215cd0ee68b994534a0ca105c0892543bd617eb0ff587ecc2ce60b7304f982c6c2e160b9b06b985ec41b6223691e34834c41262082f05fb821bc125209e51c8a82e0c2f46349586918a642492b0ad5180a82e0c4022082f0af2888541b6209f30fd987aac14d6174d1c8a821bc6a2b1723066e87cb2722b0c010b9c823e410f61e7b052d87d6c19f60c87042282d84129922158418834c410de17390422823e4502b36c1067d4c056646217b106d8820c41a62093104378f79417ee23e596208f1a27bcb0ad51672830d4126a09e50b728a5e4105e0cfb0bf08296c6a0215db04dd82dec3f523d390be84b3962d921fa3058d87ecc2f660d0b11b4824a4105e1fa90b9c88b04108a0a5b057d85bec10f61e5b06ad823e41a7616db0bc6897042f512e65856a889946f4a32310bd88cc641b612265856a877ac3fd61fb305b9827cc1ae617b106d888da41a623b189bd2c2b544022082f0fa2821bc1a62172306d88d6962fe60b73064d82e8a534b0c0119fc8b51415820b210ae885c845fc23e2505fb88c94170620110417833e410f6167b0f3d8296c16b61f5b049d833ec120e163b06438c412464b080112fc8c8c42f620db1154c82a843f6608f306884f8964c4a32311f7c85ec24c4b08010b6482b54170620110417833e410f60c7b0b3d879ec14b61e5b05ad87d6c17b6093b055d833ec3df61ffb04838591c3e8e09a7064385ea419da1eed04a6835b43c3a09e304fa834746d0a0ac50f1a82ad459c22979050c8207c1b621eb104f987e143f6617d90bd987dcc78d20d810484831825a8b0c010b648330418b6165b04ad8296c3cb60d5b0aed820ec1376087b058385d1c15f60d07059d8c41417ee2285055785f443f520d690f768aa146b0a0b831008820bc19f209e305ec4d6167e620be1154c85b846a021fb30498827cc1b61368585c182534123a09929542ccd4417c22fe09142c5b2415aa0bd10bd487da4410a0d311c9c8a5e2410b0db104f985fcc3f660b730f55829ac1936174d0fd182e0c129a09f5059687b747cf131058b6482b546ff217a90b8c833243fd20989040c83114161a29790437825341b62172305c185fcc2f460b73064d4dfe62d920ad50f8c835a4159133f9856a830d4126a2ef911544d7e668520db092fcc2b043ba22fe10557893447df33441154c4bbe615aa3cf90560877445fc20aaf1e548eee279f30c01056a8330418b6165b052d8796c13760b7b057d8a5e41b6209f30fd985ecc3bd63c691ddc82b54567231009cbcc31a42e9129798418834c4188a086e9f3cc2e4c1a16099b133cca64412513a798b8e887a254f326711574825445a72233905fb834647b720ad50bba8aee43ba20aaf1e548cd44777324d11a544aee618020cc11f4c8316a7b7332b90b8e88ae4147a0a5d046e85dd4179a1e87066e8296c167e17870b0685ab2657330b9115cc2bac13d61fb304b985ecc17e63c690bd84c2e6767217750b2685834167e2739844e887a276733cd90b834ace62bca1ee50eec48ce63bca0ad49e9cc77643c092d39960c82fdc163229389c9cc7d5410dd2939860085b2415aa169d1f2c82abc3ba20bd1136c858d4116a17190bd4824ec1a760b3b052d8796c1ab60b07057d8256c19822e590600827d416c2160d062282cfc10de0cdd069885c8c1b6208ad04f98db663f660a6a936ccd96471b234d90664830ec79b31e5b04c38ff4269b30c010fb08b96271b30c010b648330418b6165b04ad8296c3cb60d5b041d8341c3f0e0b3b066485ea43fd20989060c836b4161a2e589f2cc57e450b12e598bba859326cb30c010b6482c1c110e0a5b05ad8316c1276163b15a08330270b3168906644a1662d920ad519cc8d26412d217190be885ea4768215da99ccc30042d920ad5047a82c842ba236990b8c85ea412763e99852d87a1c5fa1369985648b7a418753a99962088da2553308010bd9836043f460aa110744d2662eea169d178c8796c18761707128c859325e3325e90b644dc662dba0add1f744ec6610de1f4504174cc661a62086f0fa2820bc6a332ce911b449466180216c9066482b243ec20d69066085f4418b60a5b0aed4a866169a0ac904438f06616b6163a960cc34645fd23818920cc9da4147938198bba85ec42fe60b73064d8efa25fd30a11041785dd457d13be999f487e8a57d308c311f44cfa6170623e999a485c1c5bd31e5b04c38bf424bd31ddb04c385f4416d20bcc90f4c337414793ee984948354c11160b730fcd4eba6554208009574c2c6461522aa912344f3a6680217ea9674c5ecc1ae61fb305b982c6c3fd63d909074c36c419360b730bf94dda62dba0a3c93b4c2e4c1a16099b1168824a246d308010f7085f841b0135698f438261c170e0a5b0f2d87d6c18b6093b061d823ec611222b09534c261c3cb617069134ccd0419813c69840082f842dc20d809234c5dd43f9a1e8704c38296c3cb60c5b049d830ec2e0e2da905fb828445692082e96d4c5b2415aa169d0b268a6a67d5231a98b8c87c642f513ea986008332415921f6118d04eaa63e661fd49554c2b54795222a98ef282fda7953) (ReplayFast.packedGroup 6 0x28ac9bd1cce8c2f5d27a3961085f4c1826099299d1c868c17d617eb0639859cc2cd60dab14d1c5d341a62351490d1c34c45a453ea38f1e824ec16762983052d8356c10f61fc7067c823e419b23d409251cf3542f6138a3849d8a60c61470a5b0b9c8bb027e470d931791c5b8c2ef937238b9185e8c16361fb30f55829ac2e9a35149691c2b54170620110ae785794163224c3151187ecc6c470cf304f98e88e6e8608009511c58f41726099b05d18288c2e460d230f1185ebc1aa609bd1fe1c7f4c3efa2bc30b9c87ce470052bc3856a85e4c11f2087b052d833ec174e0a45046a85f4a63870cfd04de4870e1726165d06a98348c523926c39d7e85ac410f60a5b05ed48b0e14b60b5b05d38269c7a4124c3840085c6c19360c7305b982bcc2fe6374385d8836c42d8216690f684cd0e16361fb3151a4f50e16ba163296a1c28f43dba09dd1fc14e50e3ffa1e5b0b134c50e19b20cf890a1c2e4c3d560a6b04cd85d341aa60d230f964c90e3ed60d5c9121c5c6c18e608eb06ae4d10e3ff60807052d8796c140e17a715104fe0e793a0b1a97c1c2b543bca09f1056485da418761e5b045d4f60e3dba0d5296c1c78242bd13583859185954170939839b8c82e4a53070c01049d82cec14b60d5b043d8256c78f93a83851e82b745b7a1e191bb44f20e13360d529641c8c44147934838fd982bac6ed138838f918354c1a360c7306cd4fc0e2c7a0aeb04f587ecc12e61deb044d826f410860da29681c79744ed13503862587d2c2df20b849481cdef412753103842187e8a420717d511888c80c2f453603851e82b745b793a03867185f4a54071fb305054c80e75420d0a9101cb28414793c03851e827745b7934038bea82e8a48070ab506c94e00e3c7a27c10bbe833e46d820bc697fec2e4c18961f4b04cd85be41aa60b2306c24f7f617261f4d0f5582eac3f660973058d85e6c7dfb0ba305918354a6dfb1f4d0fd987aaa75fb0cf9047c87ce44f8122fd862d8256c2eb60a5b06ad87d6c154e1fa70613878f42f26372116108584c18260d930bbe8238c2fa52d7d86c982d6c134d257d8600878f42f26096306b187abc3d260aa704d38296c16b60c5b0b3d8f1f655220cc0963ec296c1ab6087b04ad87f1c19f2207d866087b642ef92fbd85e385df26f7b0a5b055349ef63cb616a69ddec2b543e8a08c50b1748ef6497a09311cde4b6f61726165d0f2e8fba2737b1e5d12664a6f62c7a0a6b0ef5896d41a592ebd8bf18207a6d7b1739066049af6180229dd06828330416f61739052d833ec108924bd85c98348c2cba1e5d06a987e6c16e6088b0498824a2767b163d0bc18210c137a1deb0fd982c6c17460d23164e4a4f62c7a163f166e8df742f06084304de877ac2fd61feb0fd9859cc16e609f30b85835cc507b08010b188f3541b021fe10bd84df7615aa17df0b18834c41262086f0fa282b542bca395d14668dcd253bb0ad5062d8596c14b61e5b05bd82bec1a0a083506224cb7613d60973044d82e8a59bb0ad50b1e85c8c3c460d230496821bc3e8a295d057587ecc3bd609bd0421857942fbe163104988dcd472bb1f11110a4a57610020ad5051e829742e3a1f1d0bef8a9e42c6209311f3c87ecc13e6339d1fce82e6c2ce60a7313ce836027f3b0ad5152a8d4044f3b0ac10bba857945b39339d84a88c95415c217b096cec3004105a1e87052d8316c19821f11175a4fa762c7a1eab0535877ac2e9a09bd0b0185cb2453b08890af44f2763f663e78964ec58f41726084304de85fac2ce60b9b1e664fc764f9a0b92978ec280c1965371d856a82ce41aaa08f9140a87e12463b0b9306858322c14d6099b1e668a4763dba0a3d04568797412521e550af6857a2743b28ad0bef8bdb41b6209f30af982fcc2fe61fb30639825cc16e60c4b0ef58266c169609eb064d8f0b4180216c90b1e858fc5cca0ba3153c8e4b42e461e2306918b9b43e220a910f7c826f419820afd1f3c8256c3ff21f6906ad82abc16760bd10bd44bdb612a2242d0b1f8a9e46b5a3a79173682e8c16360c9b0fd982dcc3bd617f319c682b8417612e6d860085b2415aa17230691821bc3e8a392d057087c441522084d05d88330413e60c5b04ad87ecc14b60d5b0f4382cec7cf2082d0fb48eb826b5b08010575827ac3f6609730bd987aac14d60bf3044d85d3417620ba30b608348c1b0209a105968e2b613ba3e789456c20042c7a17830421826f43bd61feb0fd982dcc13e60d7306d882ec42d82252d84f083602725b170d1d3c889342c7e242d06d8827cc2fe61fb305b98266c19363c2d85d182e4c685b0d231e66490b61726175104688fd34599a0d231de68df363f6627cd84cd8f332779b080105c9823cc13e60bb10688826846d9a165d0b668354c165a0d9b0639859aa6d9b0b9304ee824a411160b730fcd8f3362cba0d529666c833413ba24cd84948e3361a1628cd8fd98c33616360ba29066c5b347a993f4d85c98b9344a9a09dd0b2e85b341aa60d231ea6c2e8c3e5a354d9b6c82c6a4a9b09291a808342c2dc21fb304f982ec25c9b099b05cd87ecc2ce609f305398ae32449b0ad505668a9e464aa338d0ef587fac7faa1fb305b98279413e60d7305fb8ae3678d20bb099c6c20042c7a0b93197a8e7d43f6608f30679827cc1a960b1b05d885b04174617230f118348c137a0afd1386859ac18e60a4b06cd87be41aa61669061985fe43da1270d840089fd41a2209a10b5083374165a16690ba687b44441a09ab0bd5831cc16e60a8b04a5857a43df216d50bfc48836172609290f6887c2c1116097305b98792c3f361ef906a98dfd6112a17f893facf1a42dc20a730b39836ac2e9a3ef504ee859a46a0139f58f55829ac2e9a0cdd1f7ac2cb414ba09f50bba820b454d2094c997ac58f4177e0db104f9857cc2fe61fb3063982dcc2f660c4b0f5582d2c1936174d043f82e8c2e461e230f7c826f418fe17bf067e82bf43ffe1ff90bff82abc17fe1dff0aff827fc3dfe16ff057f8aed41afe097f0f3f859fc14fe0dbf1e3482fdc6ad2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84712bdc79b41a99397b8bc98316c12b60a5b06ad82a9c3f4e17d316108ee6a54f71e131c304c9ee1ada0aec913dc2e8c16361fb306858322c14d6092904988a47240f723bb063d4feee5d362fbb856a87d147bb527bb86008224416220cc099ddc5a9c47771e5b0efd4f6ee1b360c7305458ecea4b77083b0f1d8296c3eb60ba706d38baee584216929b5dc5e2c4d7716731d5dc7c6c3f452abb915d8caee2cba233a915dc348c3dba17a3058d879743f660d0b06458216c12521e550659877b4767709310af44acee147a1edd1e0148cee17260d530fd18ea841335253b86918354a727708010b3c821e43d423e3b8608836025c770b931d9e8f0ec402217eb0b3982e6c62353c3b9f8d8ae6a587709f105644d0ee180216c90f38825c411920d56901dc78f41076163b052d82d6c178e167b0bbe87ce411f13ddb859c823e25bb716c90bc9878546e3a1eee94edc200410aa0d651cad4fb6e1a2a17f8976dc2b5411f22bc30b3d82ecc19c62d7c916dc78f418b6175b1b908296c3eb6087b0613823e47eb71e830bbe4bd6e15a21ff89badc78f412760b3b0b9d8296c1ab61f5b055387f1c18ce3e1a9cadc58242d4a15e905d0878e27cb7163d04de8590c3bd61fb3060d4a96e113a0a3c992dc78f410f61e7b052d87d6c178e0c870bbe833d41299205b8b71823b27f370ce305538364a6f370cf91f948581277370ce306c94ae6e477a289a99cdc300415aa1e3d06cc82e64151e164f04a787d3c2ef215e5174dc21ec4586167a934dc362419913a9b8f1e85e4c12c6257d053787a4c2e7209a71c4dc920411f1289b85d182c6c3f66231c9f8dc348c6e352f1b8b50857a26e370b931f8e87ecc13e6165d0f2e8b6f41aa6093106d88b9342ea23bcc988dcd0b46565211b844e879da7c37177d170dcb0842c260992930dc2b3467a62663058c82b542c7a1e3d11b58a9ac17be2aab0fe782a7465d60a230f118d82c137a1f7d141987ce411f2087b0b3d879ec14b60b5b0fad833ec134e0c870522878d4132616831df14cbae19ba30cd0fd985dd43d560a6b0ba6834b4537a09f50fbe8253450660c870f9c87d6c3cf608f891b5c5b242f260c15050a87854555616cf17358a0cc3e723bd29735c5f0c19b20cf91f948781254d7280b1f958aaac2b9e21d30498858c4100216c9186687ecc2f660d0b0f55829ac1b0209291e6a85d3415821fa90bd48c6ac3cee099d1f554c6ae17c235a50bd84faae15aa17191b2c8337454960d2c9555c80444da61deb0bf587fac3f66167305b9827cc2e160d7313a94fcae14460d230f118c4ac402226d30ef585fac3f66167304f985c2c1736240b05d84c4ae100216c9056a858f43c7a0b930ae78d82c137a1f7d1fa58354c13360b9b0fcd87ecc2ce60b7304f982bac6c460a730445824c4125a16311e6a824a4147a0d810bd887ea42e3a0ac11e3485ea43cee1f550bba85c646cb2094d1a4585df4178e308b052d8365417660a070b5a4fd2e3fa63f8b0fd98342c3d560a6b04cd85d34429609eb04b982fcc629609311f3c4c52e6b5a0db090a5cb58c2e3a240b192583374165a2a4b84fa8ef8a64971e3d0bc982c1c110e0a5b05ad82f1c174e09a7114585df27f171e3d0bc982bac6c4609310496858c4147a095d0b8e8980415821775184585df46916094d05838221c14b60b5b05d38269c451717d316108204c1325348b8600878f41a1a168317904c22e18020ad50bc982f1c2f8e1fc706138296c3cb60d5b0fad82c1c15f61fa70bad825342fa60cc1046a823841489360b8ef585fac3f6616730679827cc2e160b9b1d118902e12622a5504944a02e1b7216c9056a878f4172622b319598c3343f6617b3068587aac14d6099b0ba68d5cc1aa61edd14de87cb43efa0931141982e8c12521f39044d87ea411f209730bd4821ec2cf609eb0faa8296c16b62d43067d82e9c134e171d05228b084190609929ab9c58f43c7a0b930bc987e4c3fa62c73049e87df47666283305418328c11f237d30be94b1ce10020c010b1e85e4c134609bd1f4e8200c2c62283306c08336415820cf91c408330410f6167b0b9c8296c16b62bc30f9382e9c134e16a305598b0842dc60a929959ca3343bd522b385c98288c1a461e231d99877ac2fd61fb30b398306c173616431fe18354a766716c9056a858f4172609bd0fbe8a0cc3e7208f915e1821ec3fa60a5b06a9833ec13361f9b052287ecc16e61f551b118222c2f52093117484a0ce3c7a177d1c018c28c178d2fd38f8c8be0a6fa7087b13e9c296c174d3bd3847c8a0542f0933d392e98fb4c76a60dae96e9c210c2f0609bc92e9c7ebc2e462d5318e9c34c443a724c305d14fb4e4cc637a312a98ab4a4da720111e3088da255a73b530467880443bd617eb0ff587ecc2ce60b7304f985c2c1ae6231111b489d4e49460bb09da9c5c8c619a1fb30f55829ac53452d5391888c54c1a15255386dc8af8c16323e5298a9c7ecc163634029f29cd14c15d609eb0fd9825cc113622529929c5c8c1745225384988f14e17460d231f3c4d14e100216c90b18824c41a623a79138987ecc2f660d0b0f558266c1b0209291e6a85d3415821fa9152a85ea46d2634130fbe8337453793693860082b5417460c9b05b98d84c2fe635631b9085ec4156a0cc11e3482ae41a1a0d770b448f5824e270c01060d82c6c17461e230b2187df4682636131ab18dc8458420ba7052d821ec7cc536138f1e85a0c3d0608f90f3d87d6c2eea0c8704a64d04e18021e3d0bbe8e00c178e0a5b043d82c1c11f208e11df1c5dd412992be392f182c6c3f660d0b11888930a6bc73ce30bc94978e163236230fd982e8c2e460d231971827ac6b5a097305f9836c265c73a7918718b58a79c70bc70fe38296c1ab60aa70fd389e8a61c716c9056a822741aee0a5d1f3c87da42f5209950f8c82f445f052d639c56828f26ac70c0104c98dc84134e0b5b0b3d8f98e19f208f9046c8a2824cc7163d042185e0c137a1deb0bf587fac3f66167305b9827cc2e160d7311888be8e507a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89b04b9827ac4e71356f8b1e8788c137a08431881879d45dc21f1b051e859cc2c5a0aab05464c9be180216c9056a858f43c7a27390b75827ac2bd628471770831cc12e60b730fbe82bf41696089b049585fe417463d8704978288c2eca1e6f0fac82a5416f2087b053d8296c1ab60c5b067d87fec178e0ba70f038d23c148a177d161085ad43c260be90532825844d85332f972789ce2465f0cfd06ba4f4be10020ad50b32888bc19020a810bc882144145216291d17857942dcd3a2f8b2e8a5dc40222cd69117c2b54579e27cf192787ecc3bd620411f2787c3c2dde264f067282b3a4f9f0ad50572827ba579f0801056a857943dca3ccf04c087c3c109e090f19278c61c3f6615eb13738342c16e617150494824ac628d3ccf9aa7820042c7a0b9306da82ed42c3e0d5f17278acec2cba1fdd16bb8348c5b7a0d53042a858247b75354f992787ecc3bd6364f0be782b3c7c9f31871727c59744dcd364f95278993e7b0e201118504a93e6f222c4e9927c30ac15d63d871627c8104630d344f8b1e82e4c14c61663062b85edc3cba3e8e97c7c300415aa1e3d0fa2833e411f21f390b9c881f25b1f0ad505e38d78c14b60bb31fcd4c63e15d633a7060e4fa3e4e720aeb0fd98342c16d63b8104ee822743c120c1c9647c58241949348f860082a443e220cc09447c79741251308f85c982e7414ba165d0f2e8c83c5a1e08630bfb8b51c75ce240e9687c2b546c1e310f0ef28eb9c5eed310f84ab82d9c3eee0cf71f734d83e14ae1fb705cf85b7c7dcd320f8fcb836dc3d3e08df04df8fb9a481f2f77062b8595c2f6e08770ba785e7c3dbe16bf0fef85a746b6e21f691fbc21ec2cf60a5b05ad824ec2c762577161d85ea243ef16c9189b82e0c5b021fa305e387f1c16360a5b06ad87ecc10760b3b0685895dc77020ac90fb489e025eef37b71d3b8a1044dce169d044b8217c166e318696bbc2e8c6a9a0d2c92bbc5b2463520ad494bbc2e4c3bd617eb0fd9859cc16360b9b1dc34e9de58ee0be50f0f82a7c676e0b1e963bca79c40ee2f3706cb85adc16be3ee6903bc585c106e091f1f734dede11ce1757064787a3c7dcd33b7979b8785c186e29b71adbcf2c42eb62ee7194b4a6de626e0b8316c08230c3f460bc7061382b3c11360a5b0fad825cc1076175b0f158f61c13da0b6516ab8278c3cdd2f379e4b8fb5c426e3d371a9b8217c166e3ee69e9bc359c2e2e3ee69a9bc9b9c626e1fb1049b8c61a626f3e671bab484de17061fa3058d8226c3f66097304cd827ac43ae0a3d04f68f75c506e0b37155d4a0de5b020bc70fe38309c14b60d5b0fad820ec3f4e175b1a1d8b75a7baf0d67155d4b75e1726179316ab8338c2fa61e3306a94875e7b060b929f6bc20041b22179104288259c112e34d71f3382e0c59af35270fd14d35e19ba375705c187e8c46760b1b069187ecc424d3757994b8895c5c8e2d570fad8369c18ce292096abc30042d920ad50b9d82d1c198e0d6d047682bb415ea09f1066085ea42e323858912bc5b2415aa1e3d0b718338c649623970bbe82f1c3f8e0a5b06ad820ec108e0b3b14d48ba5a472f26970fad8291c168e0cc706b68ba5c69161df1057a833b25d2f09a30bee895ea4d2f179306d38319c45153297856a89f9c3c793c97840082b84762e2a17064082a04172208970b4885b9c685217b0938bc804464613b178f1e87ec41ace0b371e588316c12b6175b052d8356c3eb60aa70fd38309c58422d8117e34e85e2ea217b0950bc200415aa163d0f1e89b9c630e0db505da85c5c126e085f12738f2c4170627e7862d85d6c72f63721052d87d6c1b66081305538309c7e4529e78f5a82c5c3c6e3ee793738c61a5dcf1f5b06138b6024dcf3b2705c94eb9e1002163d1ab3836d4176a161f056f8dd9a49cf0b930fd18b444163609290fd98277446cd376785c983374744e0aeb0fd988d9e14d6099b129d834b26acf163d05c98c29c14c6166310b3c33745f4d3e67856a878f4474e171904c488f1c199216e30671820ec3c7635e3052d87d6c2efa0ba706d38b86a5f4f1f1d0afa8e89c3fda2ba785758ce9e3f660b6a91d3c5b2415aa1e3d155385b8c19c6375b1af185ea42efa1f1904f88584c6cc20ac89553c5b2415aa23c7055a87c64428d34a7852c87964192938a78f32834543fa930a785c98f89c3ece0b570f878c61c764f0aeb04f587ecc12e6099b044d8ee1a6a4f0b1b119d87ecc1a461edd1093c29ac3e593e2793138210c508e3a269313cbb84744f1f1d10f44a89e3c7a0c5b04ad85d6c14b60d5b0fad82a9c3f4e0c2716108d71c5f8f09931cbd8364c10262f2295e3c96ec3e9133c7864a87f52478f2e471da382e24199135c790c0878f24b8f179305e387f1c14b60d5b055387e9c584227470be94eb1e3c7a083b17238296c2e86094317de4d31e10020b1b064d87ecc16e617b30bf9836042c620bb093a3c304c2d253b47860088bf45c8e29a091a3cc10475f93d47866887fe25a8f0ad50ef285fda4a8f09e305f88b91c15913147842a87f52428f0d93148185ea25c8f083b0f1d8296c3eb60ba706d38a482448f0c591f6d4f11e46d20bb09623c82a43bf53447864387d6c3cf5384798f085c6a508f163d0575827ac3f6609730ef58226c570d3b87929d82e8a570f09bd0f1182e8a470f1ea504724f61e172617e50ff287f524b0f0ba70be94e61e14720c3904aa4c61e1002163d159d85c7455760b83171d82a6413320ce70fab8223c2d1e0c4f0f2782d3c1202173d065e89ce44e0d370786398572a4e0f0a77056a82e4c3bca09ed0f8e83374131e0a5d0b2e8797461f60d5316de8266c1b361f690fd9831cc13e61ff30b658306c1536166b04788590c3ec637fb0570824c4176137fb856a8a7ec16ca090f05f88278c7ef60a5b041d82a9c48060ac894fdc5b2415aa1fc50487824c41b6209510b6683344165a0a0f04fa82a5446f60a5b049d8bf4c2f5130fb8691889ea41f70a5b1fbdc591c174e0d6d16108edee15da0d9319bdc9ef43e8d237b84d185f74160e) (ReplayFast.packedGroup 6 0x97305b985ecc18160d0b04c5820ac3cd60b6b0ef585a6c13360af30f0585e2c13d617f30b3c829e440820a9920b09258410020b9325b099d84f1c21e0104e487f241aa639872cb094e82f1c31fdd0400858f47cf20a55042a833a412da7761049e834e410c25ba0bbb0cac7c2c795761bdb082002cec308010bdb9ed862f620bb10be09800296c30a3d04f48e61cdac217b71dc0975862cd217b0b6b0c200417263e790f0082724a7420d532cb0c59642cba69a0a4b0c2004172217b0a8b0c2e9c2d4e2ebaa0b0c2e4c14a60b330459879542caa0c55051e99184c4c2163d2630826f43e0616393630589861002087106388792412ad6c61844e91e8298c308010b1e824f4b0c16461840083124a0c25861869c82c0410c21fa13dd0541862c7a1f030b1c93e82ff430cc910d08362419814fa1840091e8418e216710b0e51e8615127ba184b685872b743095504f4825b43fc6161ca9d0c20042c7a0b1b0f8d87ecc2ce61deb0bc5826f415321678a2d0c7f54f3431e6906ae566866e521e86b4d0c7b442f6149a1861987f52e3430b930ef58266c4c9e0d52bf50cc70448815ea18fd98266add43163d05c982af42d7a086306318798c2cae179f0f6f85afc137e0d3d0f9e8294cf8422f1f184f85b543cba35b70fef9b08410020c690b3495c8412361fb306c5834ac1156167906c68288416e95721b690831cc3d161ecb3a9085f143f461f1b0b3985e2c155616791d6f83632da430b8b0b8d90002ea430b4b05959a4842f461f1b0b399a882d2431f23044282a1417f20a79052c8212c16ea0b730b5583632ec43093b059d8296c1ab6174704a38c9ead443178b0555859e41b1a0a5905ba508863cd21fd4be10c5b74a9826c218f8e8d6dc3fbd742184008202c3d9621fea210c2b54156a163512bb824ec1a760b3b052d8796c1ab60aa70403827ec12260c650b498278c15897bc184f4828f2b78341810f1f9e10417060c010b64827b4bd8221670fef8b604178e1fc706138296c1ab61f5b041d82cec2eb60ac90664907063be209f1113457b062e7e6cc10fef859b45b020bc70fe38309c14b60d5b0fad820ec160e0b3b0bad85dd45b515cc198c7828f2d9831f1d32609d3062dba54c19770828f2c98308013da087ecc1b1616cb0695822ac3ed60d8d05ba830841aba1e69051085f142cf20cef1e4f830baf6830c010b648342c13963b810fd49090410760c3b052d8796c18b6093b055d8591c178e1f470bd4835b46b8e0c2f3d208bb84147a08dd052e9990419821df10f7a833b2cc8316890f9882862f4830ad50bca87d5416aa0c6f060f87f6411494241856485dc417e20cef058a85f143d960c730b8d87e8af0830c010b64878f4652e68810564833243be209f1066085a24e5014f8185fa83602ef031e3d041d878ec14b61f5b05e382e9c1b4e2c2104c98e58487031e130bbe5f6062e460d3105d8827cc3f663502aac0c342c2e161fb30b39827cc14e64981840085ec4176216311b6850606159a6e812f40c28b44e3d6e81a88082e0c2d921e3d0f2e9cc043ed268810564827c4e50317a9049d82cec2e760a5b06ad87d6c154e1fc706339920658420d930b718338c9e0168818f1e820ec3c762e47052d87d6c2dc60ce305e393c064d2e177cbb80c200413e60b1b1d0b82ec43c620c3115af82e8ae6033b81068582c2c2e161fb30639859cc13e60b1b068d829cc8a0308011d0b82ec41b020a310f9182e8aa20337ff0f2e9680447be3b81068582c2c3f660c7306c582c6c1a364000ad00c20043ed24801052a833a410aa09e91cc082c6c3e361fb30b398262c16d6178b053c834e410c2161ca400c8cfc62fe16aea800c20e4513d600185d08360280030a790bd182a143e4537ff86178dbfc47be16d504008797477023c9f0685833bc3f661ff30b65887fe178a17c50410823c26dff1f69127f85abc7302233f064d85ba416e617f305d8493fe2d920ad504628e67c5efe17a89fbfc7ecc2f652f7f8f1e827c41592083b0f1d8eb1c14b61f5b0b718338c178e177d1ae389a5a62ff0c010b6482b543c7a0a5d12df830bc544e08c51ccf89eec2f52099504f88be0c159209d1041d858ec758e0cc1052d82d6c2dc60bc70b3d85df46b8e0ab9047c496fe537e30a10fea4a6fe688208010bd98246c617e0d8106188f11c3be617f30b3982dcc2f160c9b053c85e8c10721f22985fcccfc18e617cb1a53859e42f1616730ef98e85a667f15f31d0b48cfe73020b1b0b8d87c6c11361fb30639859cc12e61eab043585e2c3c561f4d0fea824541a2a0cef052e8f27c13c60bf10617859e410b21df90b92827342ff616750fad8331c3dd923df9b6f85abc73020b1b044d87ecc12e60d0b0f158ee043e2a1fd49b6fc57e445bd26df8ef08f8ea75bf0801051085d6265bf1f1d0fef48b7e10022d5f06178967c3f6609f306c582c6c17623a17053c85e8c2d0a0ba115afc7c8c1b020d1b0639821ca5abf0db9192f87ecc1a163b81046885ec417e609730f1587f54162a3c9f06774c97e13e61ff30b4585b2c17960c2b0bd88e85c3faa08d106ac8325411e21fc493cfc27cc1636359f05d84ce7e3faa17b10f15825cc17e5359f849685e8a4b3f0d0b1b4f4e67e16760d5b04ad87f1c4f7635c71f514da7e3cba3b80934fca3045b013a9f85f88278c2f12091315e34f27e17e209e315138eb1c4f760ac8944fcd29c1b01309f985087f543cd22f1f96888ee026e3f1fa106c049c7e16322d1e9d8fc7ecc1a152b1f84de85c0c3e06161c9e8fcb74c2c792d1f98478d13c423e082906148ccba623f37610f054847e6c3e0bc90be48ccba6c3f3d2f190f8587c1abe332e990fc8104683e1f670f878f93a683f0b93199782f942fca1fe5040a8285c3c2e0c3706478787c153e1e9f05cf8a7bc159e1f65132788704649d29ef9377835943faa092b05b9857ac4e7126ef8b778b3bc49de1deb0fd982bac4e712cef85c18bb844e7124ef9877826bc2e46336e9877c2b541aaa1f45059c8c9bc163e0c9d1ab78cdbe1746)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1deb0b998880abb931fa336e4c200416360c9b0fd982dcc2f660d0b0bf993a22d39309f90b02527261b2609930f418bc8ac3937b49045b85dd4f19256c9056b97624a91156c98f1e85a446876083b061d858ec14b61e5b05ad82f1c3e8e167b044385bb419f208f904a685ff41306177cbc64d0324a9120ad716a085a44178e30c11a1d503265b0208c305e382b5c14b60b650ba399d263bae09e30b765ed2697124d4916c08230c178e0ad7052d82d942bf61dd704f1834929a9379491a1d82b842d224549b2c482b5af293083b052d82f1c5a824989056b545263c7a179304d185f742d22343b041d830ec1476163b052d8796c1ab60b5b05ed825ec150e178705638371c178e1ddb0bbd85c9c188e167b0443823343fa20cf9047c833642efa203b0f418260c15060ab104fc82c741a9a0d050f368208c175a0b5305ee52e26d102343b057085a4415ae65892ec4c2d943bae09e306928ceec1b2565899918947443f4579898f2e8e60ab3131fa31c238273293131fa3058d87ecc100217b3068588da464624e898bd893224176156899008877ac2fd61feb2d44c7ecc2ce60b7304f985c2c1ae64289840089b4c788e17b12644ce85c11a221e0aa44c300415aa163d0f1e82b343d3a663105c18290c18861f8329789a4241b321799046b87a3c1b1e09bd0bba877ac3fd67f710fd982dcc2c320b35045a895dc13e60d73049d88da414b617b105bd825442c096909860085b2415aa163d2404879c412e20c37049b87adc9ae209bd0ef29a2042c321deb05f585fac11921fb30639859cc15c22aab04f9830ac3ed60d1b0b8582e6c176272f131985a02679626cd0a404c2b543bca32972bf8895dcfee263f10bba8786412325e70abf8c24ec1676173b052d8356c3eb60aa70fe38319cb0e163f18400830042c7a7f713a9885dd43dea0ae122988217c3bbe0cc104de832843bd60beb0ff59adc43f660c7305b9827cc18561f6b068d835cc17620d8106a8979c4e5e31e31348854bc63c7a179304be82b0c2d861ec304e182edc3d3e08df045f836f410fa0ad30bef8a9e42cda0b19155582cfafee3163d26b882c6492e2095135b887a3c137a1deb13698f242d6e3163d3a9882b84ac62085f04de9f5c62f625d718ef59b5c63f6609f2a6b8c30042d920ad50ba0879c412e21de5344087d2292e30b1904f6959c2a2e309290619827a43fa97e71ab189d4c2bce3163d042f88e0479d209bcab38c5b24fe627eb1052d820ec3e760b7b0553957442f520d3b059d85cec3cb60d5b0fad87f6c3f8e0c673838961c615aa1e3d0ef299202e0e30c01056a858f43c7a179306cc85e64191e1e8f052785904456209bd0ef28b0843f861deb05f585fac132617d30fd9831cc2ce60a1304f9830ac16360d1b0b8582e6c10920cc905708aaac95620bb0bf58c5b24127616470bd4835b413e2175d2ae8833b419760d5b046352ac62d920b930f9d82a9caba217a90b9d82e8c3eb67b51063387e4c58421f2306c987a143c6209e30fea824a4162a0d0ebf98c58f43ed25d31064787a3c149e09bd0ef585fac3f661673061585c2c1736633184948c33412ba7b50ae98d94c4ea616d3184f985c2ccfc17531856a87794f081653185709a4c28a630b1f042f8777c55556931ab18858f410be09bd0ef585fac3f66167304f985c2cbac22380ab18d70c415a96631856a98e44408267510bba93d44e3a209370f478237cd8625c318ef28d6dad8630ad5119c91f44156a2577049d82cec14b60d5b058382a9c3f8e7fd0b018c27748063093105965ff463c7a2d8104a68364c132616e30b4185df28fa316c938089e1045b020bc70fe38296c1ab6083b059d82b2419924dd184f88cd02eba30cd50be95574615aa099504f892742f3a31fdd1f3c8348c1a5949d18bae85da2e3a30b1927685474616361f1b0fd9859cc2f664c50b768cb604d1014ed19a2095b42eda33b4112bb55b462f660d0b11b48c8c4788e17b10400859a412520c3106c085f04b9a336bb0b3c5b34618021e3d0b3685934169a0a0d0b0685df419820bfd0ee88df02a1a3089b1121825cc3c564220afa8c58ac19d645a0a7a8c2c6461423d86aba8c7ecce3416751aca89b14475317b5185c99cd441aa56b518b3985c2c1251735185c987ccc3faa1e6919215f546180216c9062d824ec15760cc1332085ea28aa30b930419827f2b2a36c51191887e8c16361f1b0fd9859cc2f660d0b0bc5859e414f257610f0c824644702445129d082c6c3e361fb30b3985ecc2f160aab23c85b1463e3a085ea628c5e2ce8a316792bb0829e2c8a35ea106a9511461002163d058d87c6c3f6616730bd98342c2f160aab11c08e4ec14f21f030b1c9dc44530147919c9d829e41002163d04ac87bf46a220d80b1c8c2e4c173a4d90bec8cbb84fa215d9185c987e4cf3214d9185c99ba443f260c532f489e64617260c330fd18226c7f0609730f15827acf7821fd4af48c7864d4216e91a44899a4412324611118859a4668826a90a348c7bb4178e0a5b0ba35aa461726099b06a996c44147a16eb04f5857ac18e6097305b9823ac1136092b06ae85e8c3cd23aa8a448c2e4c2fca1fe505e482c64ce221fd4af88c3634131a08613b88c28841b015711936f82002ce230d5d0515831cc11d55b1185c98354c4ed217330459879a4644217a2be88c28f4ba230add0b6e9a8429a231e3d328885e4aaa231ee904945944612c60b630b765e4461ada0a5d06765a446172630cd0f9187e4c3e6645a0a088c2e4c3bd60beb0fd9831cc619a0d1b0b9987c8a8c230d0b3d08c35743f661f6ab508cfe0c3f454a1197e08b602e4231e5b0be354846793a08aab108c330c3d2542118fd985ecc46d15c1186008332412421f48ba08c59b4169954118b368a9e2c8231e3d0f2385f1c1ada177d0b7185bb2e0230c011adb9e1045b020bc706138296c3eb6083b0bad8a682cfc35d61049451f862c7a271105c956f862ce617eab5f0c2d24623e0a3cb9f0c20042c7a0b1b0b8d87c6c11360c9b0fd9831cc2ce6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9f0b6f82afcdcf26b79053682d14163255f9a97c820fc14863d1f0517877ac2fd61feb0f4987ecc2ce60b730553827cc1416170b06b98296c18b627bb0ffb83274e3b25cf9145654be6a2f21ff73ebc933e4baf15cf98bd891564aa214cf9900887e0c3bd60beb0bf587fac3f660c730b3982dcc13e60a0b061587dac1a36170b06b982ec485122aab044e8e5e4e5e20928b5bcc2c6414da49790ffb82d14daf26578bebcc7d94baf34d7905175b5e6eaf24d79a0bc8d23aeaf30a2f044e9c5a2caf3083f064e9c562f2f30ad5054a87d641249497985a2985e4a2f341791e58585e6d452083ea0bcc316c14b60aa70f495b9e62cca6678a73cc2d2472f20ae90494599e615aa1de5057287fdc143e0d190536949e6113a0b09318c509e6135a0a231866571e63dc615d90be187ff2e8f3257739ec551e62f260bd30fcb8215ca0f158798bc98774c17a61f97283cc36dca5e2163ea03cc2b54a3721e3cafdcc30042d920ad50628859443dce1fe70af3823143eb20a951bcd5cee616327238a9dcc2b543c7a0ab5045a895dc12760b3b052d8356c10f60aa70fe3833e411f2099328b48364aa3737ab9055a895dc12760b3b0b9d8296c1ab61f5b055387f1cb3b17ab9a01c8b084dbb27bd90f1e820ec154e73d906c982cec2e761ee305718356c3eb61fc727805e2e612b6346136ec5a2e618be09df04e785a44180216c90f1e87ed410ea1f17069b8347c18be1f5f066f8790414fa09cf05b79dd64129a0b0704438321c14b60b5b0fad824ec2f760ba70b1d8269c3cf6257716108332415920d930f78858942f521e891af05d8e617be16910fe7598e6192e16910f735e8e615ae16910b9b5a8e6145e1691041f5c8e63c7a1793056185b0c3d8609c305e9836f410fa0ad30b1f9a0e4105d7839852d82e9c584168398bef8a9e42cda0b3f149e8e87280730ba70fd38319c14b60d5b0fad820ec12b6173b39ec5ef6614b6093b05e39a764e7b30c010b6483324159215f10f78889a2dbb31e3d062d85d6c14b61f5b05538309cb3b3689906c95a7663c761f5b3c4c5c7663bd617eb0fd9859cc15d6170b16415bb662c7a0c03178e5db662c7a0afd0bfc59b66649657a8a36cc327caf52089ead6cc77c413e23658a56cc33a43fa972d9a66c824a2a5b30d4b05a587ecc18e616eb36ac5b3661a8e0d6ca66cc7c543ea20bf8aa6cca80c3bd564d98fa885ec43be616730f058e5e291b30a0b06a582bac72f237f5398c5fd6614b60b5b062d859ec7a91775984ce82bdaaeb3099d0f3b59d66133a0b66a3acc267412ad7b598f1185fd41a596b5985c987e4c6575735996ed836baa6b30b1b044d87ecc12e609eb36acc28f415ba16dd1f3c555663d3a0a9d0b7b5156610020d510434836041b420948b8acd7444147a0aeb0f75827ac3f66167304b9877ac1556089b292c85e8af4b3080106a8821a41b020d0904a45496645222e40b12cc8d049f02098cbe2ccbf043f4d5c59860085b242e821f410f38825c41ae20b71055485aa43d520bb7063b85e0414820d290b948bb84147a0a5d274c90e643d3a0d570bb28775c15aa73a9268c82a543dad4399856a87a743e26089306ab835942eca1f650beb8775c15ae35c705e385f1c14b61e5b0afd8201c1a4a0835063253a66893217650fb28775c15ae62991ae382f1c14b6174704f182bb2c533749904f1992641a4a2c2113e9857eae9330ad50b9a9926613c63b7aa24cdc2641aad78998f1e8b91cd1330ae30f7193c02e13360992f8c87d22c1330ad5059a822d48dd15f19861d8796c3e8e61e9067685cdc2cea0d8d056e85b74a4214b1984cd96c42e6333983051e54c6668860ad4b18cc2d24d7c20a0b0b6e82b7479394d19856a878f42fba73a90f6b927a488321e9d06ab835942eca1f650beb8775c15ae08c50fac878942bf61dfb052d8796c178e0ba70f5d831ec2c0e16a716108226416f216b5065c85e942efa1ee305495106615aa5fe906ab99ba4116a08c50fa482b5c12ca77810beb57fa615aa17dd0624835942eca1f650beb8775c15ae1f590462878942bf61dfb052d8796c174e1ebb063d8581c2d4e2c21044c82de4132617a50b5a527a6f2d26ae9044e9bba2c3d30a5d2ee4833b42eea08b6b774c2b541aae4549046299ba69ae246e9856a82ad42c6a6868b574c2b54b052173727b482bac3dd609eb1bc887ecc2ce60973056b8342c3c160bf3046282ec42f627f690ba482d2410d22a30bfb4c355cad92177528a453da615aa0a3d2ec892da41aae4d71055a822d4c3914b69b1b4891043f665b10b1b4c266c3f362e4d0fd982dcc3dd20a0b04458e5e4125145698f7482ec2f2d3171d2c1482a742e6d496985e083602e2d337913e88545a62ffa3f5ab0b4c27ac48314169ae9482b5c16ca09650eeb85f5cd8d2343b3e34826445b020bc70be38296c3cb615fb04039e1a2f8d31edb3a348276ad8d3083b061d9d1a614b61e5b0ffd877ecf0d30c650b8983492d0d368a90f6b9cea415c2343b041d8296c178e67a934409bb44ce5157a98bba9d042cf5375a9056b926a4d102343b05709cea63f4653a9840082c6c19361fb305b985ecc1a163b50bad4cad4415c265a98f088d0ec2e6e083b1ce09bb42935335c705e385f1c14b61e5b041d857ec100e343b0570879e412f21fa50f1285f5c3bae0d150fd182c6c11360c9b0fd9825cc16e60d0b0f1585fcc3faa17b1042a87d44125168a9b0e485cdc8c527e29045b99ca4a9120ad71ae382f1c14b6083b3d1459ca6ba520ad705b28775c13c60d250efd8796c13b60c3b04c88d0eaba5335c705e385f1c14b61e5b041d857ec100e343b0f3c825e43f4a1e250beb879943bad7e298fd18200416366dc90fd987f8413c22360a314da204f453343b05709a8a63e3a5828a514c7e8c1002171b0f8d8326c18e6167305b982cac155617f306c685ec43f820b74ac14c20043f460b1b0f8d8326c3f66167305b985ecc155617f306c682634176217b10fe085e841b016bc98ff0894b29793163d05c9826f48fc2) (ReplayFast.packedGroup 6 0x89d39ea828f478d2095d056e95cd649520a72b39ac58f417260d3d0f9e8294cba6a73358508930d2a66b0aeb381a90cd63f6617b31e34574d6ec6a16432a9a8f1a4986955358bd9821cc3f660c7304f9830ac16360d1b0bd189ce43e4616690f34836c43d0a1fd4bb1ac32742c2273d4b31ac306c2c361e1b0fd9859cc12e617b30ef98242c78d27434be1ac2e4c147a095d1454530d6113a73d4ba1ac5ec4886a08690f24510d6100217b120f2835441b420d80b81ac200415d61eeb04f587ecc2ce609730bd98782c17e617b120f28354410d20d8106d087922e7ab39790b348782c2f6216730ef957756100220110ef587ecc13e60a6d20f285ec42f22166930ea527562eea0a4cb8eac255c3eca6260b0eac2004b1aa0aeb0f75827ac3f66167304b985ecc1a161deb0f0582fcc125220110536907942f6208e9061883604178244d52b189e3543ced44d5994b8d23af1ab089d04a456356d62a545524ca824a41a160b0b0b8587ecc18e6167304f98282c16360d1b05399ed5614da41e50bd89255412b637213c5c8356c113a1fa716108a9ec8aaa0d650bb2859ba8aab080105a485d241b424968a4aacd23c10020c010b1e822744e720a3d05e78e60c15ba1fd30b2e82e8c3b9e0c030f9185dd42cda3e5b051887df41b02324b0560829343cc20cc0aa2acca5c691e3cb10f3b5e1561002163d057487ba42bba09dd0fee9079413e615f30ef985fcc3f660c730b3982dcc13160c4b0fa58246c10160b4b0f058326c12920ba305788300c3e460a01041082f0412720985060285be2932b32971a478f2c43cee0a6d2d8a5fa5683ca0b491d94877ca9d2b08010fea830ac3c561fb304b985ecc17e641e50bd8823a4186270e506c05f2561002163d20f2827cc2be61fb3063985ecc1a160c8b0f55829ac10b6086b0475857a4ddb20d5d05048f96c43860d81067e87d342ea209ccad8ac5b7454b56b158fc1880443bd60beb0bf587fac3f660c730b3982dcc13e60d1b0b85835cc12520a6d05c98aaac851241e5308acc3343c621f230fc98c90adc2b0c010b6482b54163252e5052187f7c112e0b1f042f85f7c1b1e1ddf0b8f8263c166e20110ef582fac2fd61feb0fd9831cc2ce60b730679827cc14160aeb054585c2c1ae67ee50b7b87794d3ca0b6504b285dbc3bde78b93bc0829b466a242890bd895fc417e225770fa4829843d120cc10bd482b043f521ed0b4f2c29b466a242890b97952242bbd41e5853682ec2fdcb1f652b7292014b5ca08e91f4855b968dca1fdd1cbc51b9654b60c3d1cbc56b96900a16dd16c1833a47d2152e5aec2829b4c54a1fdf044b82c7c10be17df06c78777c2e3e098f059b8573c113a5764b872c200417260bc10ba8879243c1616730b1592684bea157658b1e9a59418066b650f649cc92d6cb35a505d885ec4faca0aeb1fbf93592facb0a3d0f748e33447014d65840082bac3dd61fb30b398342c3c166aa4b4b2c200418020ad50b1e82e4ca6b252d93ad287ecc13e60c2b0fb582bac176217b1051e89ce412a216dd056e859a45b7a0d5d11c0979c417460c33058585c2c15fa15e533c2831cc2ce60d1b053987c8c2e0a1e850518832143faa0d810bfc85d941582172f0bb783304118a0a950fac8278c2cc20b792f92821ec9b4b783906c95d6962f660d0b0b95879ac16d66d5904b687bac13d6167304b98782c17e60bb10bd89e96479aa23810b6e823a41862080d040e5aa9647024aa58474830c492d20948b152c20042f060c9d32528320415020b91062b96a12c94b0801216288104fe4a16810f40821c418e209492a6c8f47afe4b55c52d9257c96154e16a7052d8796c12f6177b34e451c961a460b230b9856c96aa4a1ec905e49cc96fa4a09eb04b982fccbac17d25851e82b742cd217b11e4e827caaa4b0b933d1287c3c18a616533492cf47c3bd60beb0ff587ecc18e60b7304f987dac15d60b1b068d835cc744e4d44bd12c2004d04a0aeb0b7587bac13d61fb30639859cc12e60d0b04058782c17e6092905d885ec42dba5ac4b412c20042c7a0a3d1d1385b7415ba0929068582c2c3f660c730679827cc1a960b1b068d82ec42f620ba30f919ee1473062dbd064282a64120237f50f68557161002163d04da836d43d7a161f068087c042d1a08ab055587ecc2ce61df30f7582ec42f620a3d0f74859a448015ac584749af841292176505e082bc2c58b4569051e50b1615aa163d05c982af42d7a0a630b318794c2f6e179f04df8214c14a60c2f0af29fd12c18b0cb905bc503163c621f22bfa2c27b442ce4c45051e85b7414ba75451dc09ed161a160b0b0b8587ecc18e6167304f987dac16360d1b0539935168a020d5cbaa2c31a42cd217b10ef9859cc3c160aab1cbc825242eca17ed067785a3413c6167539228364c58420ba70fd38296c1ab6174704a39b112e48b0aa70b538296c3cb616470fa39b1161ada08eca622c2bac3dd609eb0fd9859cc12e617b3068582dac3c160bf305d885ec48ab23b810f0487ba4183977858fea830cc1ab96785856a85794544d7b8585c98f47c2fd671d90b3985c2c173643858b6e82b744cf15d85a4c28573c185e0acf0be785b9c19ae080f0f67831b4aa094985856a9ba142e9e179f04df85fdc13ca4884b742c200414da6a85064082a04172208972d42df5c47a3d6a85ae4287ddc2bee0a77067b8255caa0a16f6ae42c2b5413ca44850bab820dc1b6e4884a242dc2141932088f0f2792216652e27bab842c8104da0a0be506478587c3d3e0b1f13dd8f47c12b61deb06ad9e2e46e421fb30fd3879bc18562c211ec38799454f616eeb682d94143d1e0d8f2a82c5e0cc209650593dd9a4142fbe171f194b5a4162f066105048f8237c652d6105840082e4c515a3d1f0ef582fac2fd61feb0fd9831cc2ce60b7304f987dac16360d1b0b85835cc2f622fa3149887b2418621e3106c08e85c1aba0ba30fc987c8a900b0c430fc18290c3fbe089704c782cdcbce16ff98f1e85e4c1afa0b7d04318258c1ac60a570fdb831dc169e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f3d04298294ca75a59ed1d4c99c742e3a5f1d378e87a74e8da17f6af8ed3c74de3b1f652b8e53c76bd9a7d6d2b8ec7a742fed671db7f69ac742cca481d16a35ac76c83a1f6505b2825942fee0cef060f97b343f522ee10b6482b5413da47ed051e829742cd21e5d046e833742f621e3f0b9f857cc3be60bf104f1831cc2ce645ed3b1082cac15561fdf12bb85ea41b1a1e8905aa82dd43e920ac1041d8296cfaa1641da80e8ee043cd277ed0b348ce7a903b089d3a3697b32a03b0d0b0b8587ecc2ce60a733df65bfb6e98257ed39d65dfb6e7c21fa2abf6c2b543bca47edb6109afb2f7db09f306c59d142d7db32df0b649cfb65b020bc70fe38296c1ab6083b059d895dc19920ac926e89c0428bdb2d810bba91a42b3db606d3276859943eca0b6504b285fdc19de0c1f2b7682b843d3a77acab76dd3043d3a77811770828f485da3b81068587ecc4f3e6ecca176c5b243f5257f105f8933b64aee17a90f4487d22c9db436d0bfb9cdb45a8e1e9d2fb687ecc15d60a3d3dd689e7cdd415f6d8bd98eaec2ce6178b0555859e414f24b6d0fef958c4f7594b6daf8882002e6db0ae10f4e98db6d75a7530a1b6de334d8d97d6d84009a334f8da1fb30bd98246cf4da16730fe5858ac3dd61f1b0fea828f42f4609dd057487c8c1692090b04b987e2c2cf25001053c5e9b610021e0b0bc585d2416921679053c820846e3d7c6d850582bac4e916c6d85088bc7ce8db08011d5d859cc14e61e0b0bc585d2416920a790fb88dc7ac0db171d2fd6822745a8d5fada5d69ceb49f5b6bad3c205deb63eca0b650bfb901e419dd7bad8bfb96f04d75b57f112bb52eb6d84273ad844e85fdaa75b0ad50617947342fee09e520d689eec18b6095b0bad8296c1ab61f5b055387e9c184e35c70f4e961c2835b76ad0b8e93ab4118632dea756d4ee4ea6176ada4569e2b2ad5b083b1ce0878f41076163b0f1d8b91c14b60b5b0fad82e9c2cf60da71610833e411f2516904c9592b6180234a10f1e5e2b6d15a1e9d3a985a2b63d3a53b8a456d54b4a65a4f2d12bb902b616760d5b0fe38d71ade5b1ee9051e53cb66b8e0bc70fe38309c14b60d5b0fad820ec1676175b391654cb611861fdf31e68d20c2f655d2d8bd4833241592168918d0554b615aa08c31ae387f7c178e17c70fe38309c14b61e5b06ad87d6c107616bb059d85d6c4aee77cd051a87d1418de5c2d31e69c8b63d3a73d929e696f04e79a0ceeae16c30042d9217b3053987ecc2ce60aeb058d85c2c147a17a31dc0823742e461fa90b9f85ea4cc821e9d14d05df36cf9a1e9d39ec59f3619de43cd31e687a74b78253cd39e6c7994183d53cdbfd083002c79b6bc9040050f362f660a730fd9859cc2d96170b1dc0879a418d208250f4e8216415921df11740547361892089d3c6699e34bd9b2d1104945bb36f68a0928a766d8b3412520d0b0b8587ecc2ce609f30505829cce59b17b122aa90792c59b54cd051e9af8413d608e904b982fcc83c954cd857487ba4fd2944cd84d082032f19b16dd0f0497302d19b09e906749af82e19b49c9047c543363d460bacb066c2b543c7a179304d1824ec1a760b3b0b9d8296c3cb60d5b0fad8249c154e080704fd8319c5842169304f1857f419c60ac5066185f4c1106175504325653611860ad6b4a6c230c3dcd494d856a85794101d514d856a857943f9d414d866c8236471415e4d8b3692752dc9b4a4d0bc9539363c7a179304b18358c3d25464d860085b243ce20b7133a452936160e0887052d82d6c174e09a716108264c1b260c131d015513613c60924b226c7ecc3cd5444db9f094342f09b08f9065c822e440f9484d85539fd64134d504d847083302c09b0b9306a98266c17361fb30b3982c6c2fd63d90b3c6c2e4ce76a16650aea87d941aca176523468294c8b1a0c9d0b089d6349b1b17832d925d6365dc27d24aac6c2f7c11861fcea2c6c58f4113a0add051e87bacc6ea16730b9e832f42c36164317705ba361b863d42a746c78f43cfa097d042b99bd28d1b6a8d064c85d3cf6e96a8db4fa85c34193a16113cfa992341706163d2bfa9edd41a7a1e5d251459236100257f531ba9edd4147a08630b2b821dc3dbe16bf04df830bc19de0c1f0b34831a43cba09e30bd8878fc13e615f30ef987ecc18e616730bd982d2c3c160aab04a4834242fda0d810b4682b042cea0a213d06830142d5d610d8b6482b5412761ffb0bd482d5414c9760d843d859ec14b60b5b36065e83615aa08c50fac9503410f6167b28068296c16b61e133606c2e9c134e740d961082a4aa81b0c0105bc833e411720cc10f488316c14b61edaa806c78f410f60c7b052d8796c178e16272e3c85df2afeb08010b1e82e4c1a9e09010b9e832f4a4227d252d9282bac2dd60d8d0fd9831cc13360b2b06a99ad6416e979f5844785e7ca1e969f5a0fa8223c2f3e7b74a8fac249467761e92a0fac58f4aaea1f3d065e9edd29deb32311a63835442f6166f585db9cee28deb0ad50f1e85e4c1afa096306b187b4c3cae0c77051787abc15de55f90f4982314152a1f591d4d85c14be4968f58b1e82e8c18061fa2a87ac2e4c2cd2095d1f3c8354c3f660b9b04f9859cc2f620a731e345edd61726089d31ba9f49412ba57351e3458dd615d609eb0fd9825cc2f660bf31e3497582aaeb09ed044e9c9d4d2ea3c9d05755a5d6172627393e92825742dc20a4906a98366c17360c730b3987cac2ed61e9b04b5820343fc6096d050e5c9d62c7a0b930b5e8218c14c616630b2b821dc3dbe16bf04df87f7c185e0cef04619aed44e720a5d0f2e85cfc13c60a9d0f1f9e2e42cda17751a478ad24e48a4da505835aed615d6433526225ced61002163d245a8353c2e02173d065e9ccd4e36975b5867c821ec18f60a5b0f2d87bec3bf616c53cbc5c6d6113a535939ea85844c96a0aeb0f75827ac2bd61fb30b39825cc16e616f30b0d82fcc12563e79265a829a41b6247250b2185e8a996b0b930fea87ccc174564b5b6ac828f43f665d11060d8590a916b0b93331a94cd4ce6a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd56bbd1c227411ed57a3862c97342cf47089d0b3b51e8e3f52633d0b3287b543eca0b6504b29e68ac7470ad50b1a82cd482d24d18b6d1c78f42f260bc705d385df42bc617d2bcd1dcea4defa6ea33d119c28c2eee1eef050f8207c182e7bbcb751c30042d920ad50ba087d043ce20d710b5482edc18ee178105208775c3dae0a9504f1834942bf61dfb052d8796c13b60c3b0b538d0ec84ba0990b851c5b242f2617dd3d119248c182a0a150b0a8347c3f3e08d3047b825bc17e209e30692857ec17f617fb052d8356c3eb61ffb0b238271c198e705d06b685bb415da6a7d0fae5248e180216c90f1e9688c3f6a1f1705b782bdc13c60bf13ede85d1c933a1f46bd11d4e742ced5a23856a9f90c3fee0bf70bb3825dc16ee09e3054a9d70c12260a130f0987c742dee4a83052d85d1c2d8e0a27053397f0c1ab61fa721e157f0e3c7a17930bee8251c3f8e0d6d0bbe8b6042bb20cf5102d971e43ffa0a330fae50f0e2f2617d326e1879743ded4dc38fe19c2f2eb870c010b6482b543c7a4f3d2d9e9d30c156a08b50b4982a9c2d4e0a5b0f2d8316c12760bc70efd85ea43bd27943308685c943fe21e5d066087bdc2d721eb904fc85df42f861e04ba61d4cf4180216c9056a92d74817a0aa70b5387a9c134e0a5b0f2d8356c16b6093b05e382e9c3bf61e07044385ea45b022c2105aa85ad42e8a0d773ec0827dcf28617250ff88797419821ef70b0697932f2870c010f1e8576413b2177d066087e243d72610cbf21c2b543c7a17932a218258c1ac617630f2b82ef418fa0aef0f5791174152a0bf106929ebf43bf60a5b0f2d830ecc9f95443ac219e10c13c67402bc21c278c3fcd5843856a9120c10ae1fe70af382fc4152a5d8321c182a9c2d4e0a5b0f2d8591c3e8e7d830fd19b7242d2e17750b76827b41ad94383a05e9f60e3e3a0c96aec1c2b543c7a091305098784c3e3a0c9725418296c107615fb0ba382a9ca0fa1725069282ad42bb20ba506c985df411920827062682d6cd9b216eca541c78f42f260bc705d3909742efa2d810be985a9c2bb20bc3067a8e50a89075403056a85e4c12261e133a0182fc48a061753055782a543e3a17df2581895dc1276493d052d82e942bf60d24a581c5f74e4fa507d061d8296c3cb616470fa387b1c1ada0aed242e85bb28a0716c9056a878f4feba7a0329de82a54a0fa0a5b049d82f1c2f52177d0f44857643e922c470b925e80e15aa1e3d04d182cd44aee093b2bf88296c2bf609270b9282ff419857403847797ef2a8070ad52ffe878bc11de25bb222e993f4cf7a0a5b32de82a9c196a1692affec5b2415aa1e3d0bc994bf42d8609c306de821f4155e445d05f882a54f5fa0a5b049d993f42f520c3b0f1d82d543d121e5b0fad984343bf60da70bec85c942d26085904ec832d418f2787d06c5821bc3f66095d17fe5ebf61346083b049382a9ce4fa6210a97ec2b54feba445d12dd993f414b60aa70b49832d4957964fd860085b2415aa0c5b049d87feca79a17a905aa87a2414ca5c11223e5bdf6180216c9056a878f42f26179d042e85e5c136e164f0faf832fc3d7e1df70fb787fbc195e09e3054a82fc415da17470fa38331c14b61e5b0fad8316c3ff60bc70b5385fec2e4a15d904ec85df419821e1306c487ae4fbb96a7d8f8e85dd42e3d727d8b6487d2415921e8911808f2c2b8fb1e3d0bc982f1c174e177d068985f4a88fb166106605e1f618020c5b067d833042d721f84a83ec20ec2bf61f4905d283492bf7b55bd33de895dc16764a112bf859ef6fce2269f31de5eef62bde166f05f8981743e3a1deea9dec7c742e5d63bdab1889a6ce0217dbd8600878f414ea0b6f05f885bb2ab7b1f1d0bb7596f62d920ad512dd91174957a0aa70f538296c1ab6093b0f7d87fec174e1e070bd48b08416aa1e890b5a83194152a0ac4a55ec5b2415aa1e930b49983343c6a1735161085ea4a6321fa70f448356c3e920c6504fd82fc4158970bd8bc98b0847a8617d2a05ec5a4c3d262c213e2c8b6029e7b097b06bd8296c16b60aa704338baeab67b0b7b0bbd8296c3cb65160a99ec7c742ded633d8fd1825743cba444cae9ec20048a7a163ca69ec227414ed753d8400858f4dc7a453d854c85a646d760c78b49ec2f44aba1493d849d82cec14b60d5b041d8256c796208c8b71ec2b54e4ba5a3d0b32877944082723d332e568f68fba5c3d0f4e9c572e47b0b9306298594c3eee1f6534ae570f6987a1f5f241e530f61802643d0460920f2c87b583d35ee8347c9079583d8f1e835f4907b603d06ce82a7cfb21603dafee82e7c157e7d90afeeddf74191e0a4f3ec85df76a7ba0be50b4f9f6428fbb0c370f5b97164ccb96bdda9ee8787c2ebe7d90a9eedc57440827add3ec85f7762d261e3505325b776180216c904f182fc43dda17470fa38231c14b61e5b06ad824ec13b60c3b065d895dc2f520ac90fa48db843c420a6104c85eb7610020b930f0b87a7c18a6165334ae82d9412ca1e6f0b779fd74163e40dd058d87c6c3f6616730bd9877ac1556329111a08360281bb535d0bd15fd7696ba3cb1203c8b604178e1fc7052d8356c10760b3b35aec95dca7994b5d8bad8bb9cf171535d85f898174163e755d0fd9822ac7c825258baaec77aca4b20cab0639823ac73020d5cb4aecf61caea20c2ab8aec8104fb221f770fb28f61c1856162b0fd9859cc2f667a6cb32ecde44147a0b932ec898134833a2768b92ec7b24179217c9202e50976178e0ba716c08a482d8bb1eed22f6883ec2e8d545d861d991763cb61f46a22ec2b54156a2577148185a4a90bb17750fae5c176122617890632581766b6e6f9ca02ecde44fa497f9d9adb82fc4df3b407916c082f1c3f8e0a5b06ad820ec16762577056452e762f1244211d4f54e76180216c90f1e836643f320ae7054785c3c1a1e09e305f882c942bf61dfb24cec296c3cb6093b061d933b2833b1fb30b998e102bd3b163d05c982af42d7a086306318298c2cc61e630f298254c2cae17b7043b85d3c2f3e1edf0b5f826fc1a7a) (ReplayFast.packedGroup 6 0x1e3d05a68353415ea0cf50506858344781658b844d8bd845a85798b860082c1c110e0a5b05ad8316c2c760cc9056485d8463416e8b8b9182e8c16361fb30f55829ac7cf2174d04ee82cc43e59728b8bd9877acc5172011384550a2e17260aeb04f587ecc12e6099b044d8fbf2c917171d25715122e17263243112187eccd7663c82b845ceba4c5c5508bb78583574147a08eb063985baade177a1113b453c2e15ca15e5066755c2e14aa165516de9e8447cf15b0b852a824a2d6170c1b058d8590c3f45530b8b6485e4cc416179d042e82d7c2d7e1faf293985d943ede4e0b21f99ee1417be165d051f8278c2eea0a9d06c98cdec11d94e0bb4b982e4c2e16088b0b3982dcc14e61f9b1e348354c16464db2b105c58f4172663f3055e834f43e7a0853052985abcbd3a4ff3068585c2c3f66167304f9829cc78d249812eb09ef4cdd994ff3b73996fcc3f660c1b0b218584497e55bf38bd98f1a497e727392d8a99e34dd9963f3ab799f64287e72d110fd182c6c3e360c9b0fd9859cc16e617b30f0585fcc94e569f391f29cea293e70b930575827ac3f66097304cd8226cd7660d52a779c217c2c225eb2ab79c58f4b9e60b3d045e92bcc2c2255c4a579d0bcc3dd616730b0d8590a85e7164320d98306ab9e7163d05c99ee14b2e60d0b058585c2c3f660c730b39827cc14160d4b057582c6c1a360a73051e8f1a49b660bb13de9975841806173304968f96cdd9a2dbd0f9187df415fa1fd3064294ecc2e5e08af0f9782a74f6aa66d8acb9d79ccd2e70b933739828f415ba0d53172687ba4e0e55e73b9399b9ce15d61eeb04f587ecc2ce609730bd98782c17e64a739e349bacae4e7095d2299549ce172657331e3485ecc14e61fb30b39830ac15d6170b05cd828f4a0e60d530aee9c1cecf1a0928a839c2e4c12ba5170a039c20042c7a09810b9e832f4e7660b450b219accc2c221ec92a925aece3c8a0b230bd15cece168a1fa2a9d9c25146fe963b3bcc4828f2876708010b1e826d41b6a0a8ca6d9deacc3baa7eb2aad9c59745a0565b384618263a8b6751f50f4982a9c14b60c5b0ffd82f1cc95a0864a0d9c7eccdab17eb3a9ac82e8abd6755c5042f5bace10025d6120f285ec4954a0928a359c2b74ddb17ab3b119952cab56708010b1e82a643d32090105a298b34cf1a092906859af4c3f6648d8aa59c2d14174564b38400858f4153216990407835143f7170b3b3999c764ce661deb0bf587ecc2ce60a0b0b85939e2ae670b4528e959cce1b720d45100898b8ab6670d4529195acce12520b4533c65ccce1002163d04da836d42d197d33840085b041b8209cca699c2cec7d460d5b0fe38b5028a675b1504945e4ceae227232ac99c21ec12b61fc716a08be3aa2673c4711b487ba4cfc17e339123834541a960b4b0fd9831cc1a16160b0515824a495b20b48a519c2a74652d72338636948ce148652e2b119c2c6c3e36089b0fd9859cc12e60d0b0f05827ac9cf20a3cbc19c23e4c95a0cf8b419c296c178e35c6b819c5b043da150338400858f415020b910bc8826f4bae20db0bbe9c33143f8957d38fd9859cc3dd66d58bde9c27cc15d662c4b5e9c342c3f660cf304f982bac2f620a3d0f688597473054dd38ef585fac3f66167304f9830ac2e1641e50fea85ba4125151d3b9ea93b32c3a70c9d3dc25074e14da66d2bf69ceba4f4d95ed38fd9859cc2f661deb05559fb8acda70b191ec398b8c84220c2ab569cb5045b82348eb969d8f34fdc552d38600878f4c4267f13058f831b4fca617d9045c832e4167209af0f229d54c9aa61f77068c9c44c10f60c7b0b3d8296c3cb60b5b062d82f1c3bf609a7066085df43efa1ed93df187ecc18563d870bb29254c3cdd4d5392bb9e54aeaa70c010f1e82e9c58fa1fa6bca9cb0843d3a386129f15254e58421ee30549836943fe20b24bf29c2b543c7a1793047c821ec18f60a7b0b3d8296c3cb60d5b05ad8316c3df61ffb05e382e9c3bf616670f03858ec134e6d93058c82d14bf262c213a898284c3c2617d30bbe9b68cfa255f938f3795e4c3eee1e9d29e655e4e193a16110bb28f61c1856162b0f1587ecc2ce609730bd98782c17e672ccb6c9c2b542c320ab50b1a82cd44aee1f7705a2832742c2276930f3782b142eca1fa51ec3830244e52162abb49c78f42f266c930fac9d24c14261e130be985df4db460bc31cb085c9416da1632b649c24bca926749384f19d832a9271e3d0bc98284c3c2617d30bbe9b68cdd1a1f1f06689363445417f13a90987ddc1a327113043d859ec14b60b5b05d38269c58420a9d1cb08364c5d360ce32e3e5f44e3d2a16d90492826942d697513856a85e4cec1a0ae30be985d542d6a0a2504325c44e19f22fbb047c98f8c10b209af045c832e43cde1e4513e085d947b0e092f0515831cc169617f8a909c95dcf02562138600878f412760b3b052d8356c10f6095b0fe39e13419f178138f1e9cf8c18b6095b0bad8296c1ab61f5b043d82a9c3f4e0c27047c832e42efa099d1cb05ef8e2c7a1deb109088304137973e384ce94f8eef0253ccb1f1c78f419f208f91ea485b6419723dc0baf1c2e9cb8fa740cb2f1c200415aa1f450462826bc125e17b120f282d4414620d80bf71d896410015ee3a5ae8d23c7a92484d043d8ba6c14b60a130f099b68c84b94ae390209f642e5c70bed04c654b8e1b7262e385c99d4f42e3a57630f1482f943c2e0c370f878323c3c3e0a9f0f4f82e7c18a61653391e9a5742cca0b650f379fe743e3a0b1eabb1d74f4408247a32ee49e58ab6c73ca105fd5ad8e3c7a09a3061d858ec4b7677810f2d82d6c3c261f470693990443bfa0cc2a2b1cbb84e0c57963b9d497b342dba7162a4b1c7c742e3d71638400858f417261fa3058d85c6c3e360c9b112187ecc18e6167305b9879ac16d61deb05798206c2f1617f304b6907942f620833047487b442f821fc104fe8ac7c18f1686384988c8c483c9706385168c61aa0c76e4d2f265818e132e4063849890792ff4717f1069257e8e180233010b6453e8e113a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16730ef582aac560209bcbb1dcdaf41089563b8400858f417267b5b0ef195f6c11020b910428858041b925fdb36ed858f42cba443b0bd18240cfd41443b8b1e82c6c2e361f1b0fd9831cc2ce61deb059582aacd2355fdbbbed9166c44861fa2bbedc79d4b31157db84009036c3f62087105388359c2eae08370f1b85adc1b6e1fb7058c9c76adbb775db32ed85e8aebb7163d388d82e4acbb70b1b0fd9877ac133609bd05f18354ae3b71fa3056a82e4c1636171b0f8d8226c3f660c730b39825cc13361ecb0f05878ac13d6611b3b0d828f43bca0d3306a99a96c3faa17c50f4e8575c17e209e312dd9117415923c9f05709cf8419ad40dbbec882e4c3c32210304999a842eeb7163d05b5877ac42820a1cbdadc2004f5361fd322cd87ec410e20c710538859c41ace1757041b878dc2d6e0db70fdb87804eb361fa3058d85c6c3e361fb30639859cc13960b6b0f658206c3c16178b26cd9a96c94b60c1cb52dc30cc17254a5b856a858f417260a5d0419820f42f8a761b0aeb877943d3a0bf104f193e6c1b1a16750f7e87bb42cf21747066b8296c793e093b12bb53e6e15c240793ecd9d884143a25770f868f27ca3d609fd066b82f5c17720aa4becdc971c6b8e1e11066b5366e2cba559abacdc9aec1555559b8b1e9e66c3f45459b858c9066af3370b1b0b8d87ecc18e61deb05959da6c1379419baec89fa6e3f460c9b05b985fcc8fd5769b8b1e824f416ea1df505465ea6e17261fa3058d85c6c11361fb30639825cc1a160b6b0ef58266c10b6086b0475827ac1aa65f1b3f8d9026c147a0d5d06e492c628137091906ae5fc6e13920d5caf8dc2004b6360c710b389cdac183a0b930b999546ab6376d1b0400858f41722085104e6879d4137a16233a8d5b46e46224b19051e5d46ee6d6551b84ea82b741965451b84f5825cc17e647eab48dc26f416ea421ab88dc24cc120647e0b08dc2e4c147a083306998354adc3723471a2382532ec3708010438831c41a920956bd0dc24ec16764d33052d8356cb266162eb10ddd92c5f75421b858182a32f8370c8b0af48f9e2d83709dd0af45306e3fa617d2ba0dc27c42eba60cab20dc230c1299441b84e788da4c5c5581b9fc085b22d03715d7068a9b4aae03726bb0f055406e3dba233ab00ddd32c1251401bbe998e85affd717090618857a2dfd7080106c282e1417420938b3f5d1334100147eb840082e442f220db0b5f5c2e4c102a1fd72cf554fae18020ac9150c820ec2c7608f5052d82d6cabd70c5b0443833042c1a0d4cacf5d4b4c159d69eb85168c23a93d70c011010878f2a3d71e9d04f192e74bdd57eeb91b494b8abdd76b6305645bbae3faa0b150b8a824a44ed215e8a375c2e4c18b2576b1c5387be418aa53b306a958bae18da7f4aa175c5d5c3d1e174f38755b3ae2d920ad50bc9824ec174e75d10bd45e3ae2d92093b0ffd994ac2f5170eb858c829b4c1d73a993171503ae2bf617fb052d87d6c2c8e0cc7362255dae3f2a1fd9128851dae113a536abdb5c5fac2ce6170b05cd9b5aae6d75c6b05c954dae40221f65385987fac58c23ae8b6b5c2e4c870a71d8bab5c77543eca1ecf0567830bc101e17cf0ae7831b4acd6742ab0b5d6c546c05416b8bc18210c2cba4bc923f08fc0c8995566b86368290c159e0c2f040785f3cc3a54a6b863682444b665526b856a836cc14260992be35c5bd440b55c6b977087e8c147a0b1b056e8df32c8d756ab06c9511ae1002163d06da85ed4113a0a6d3d55541ae46ce0b92b035d2aac18920d19054e9eaac168a0ad521d5859943eca176506b287b3c1ade09ef2f7198eae118a63f2a1d5d2bcc14224db336d5dcf549b572401049487ecc16166bd304f987fcc14160aeb063982ec42e9227390f7985cc4190a7e3305785daae84ba56ab867194e2acd570a11316651aae12660ba2bd55d6c54574e16dd399552aae19ee099d31b654aae15aa170d052187b3c2bca0b193255922ac168a40aab255c5c74193a0cf73c5699e144f7548ab85709cccc115657d30555502ae9de678ad067b57cae75060aeb0b7587ecc18e60b6b0435827342da255b312009ccae3c12081ca995c30ac12561fb305b9857acdab16d2b862c837129a571f951c535d4ae17261e551e66594ae3d121fa4a295c2d9412ca6f7cac95c300419923ea90fb08596cc2570b0d0f2d8341afc5717dd0ef882bd41592083b061d8296c3cb616470fa387b1c1ada1f5d0676548ae1ada16ecb115c227ca8560c9ebe15c7e8cb31236fd058d530ae5a22288eba15c2274fd95542b85669158ac8570c0d37e5510ae178e1e7b3015560ae1726276906a9824cc2c4629dab015c30043c7a08f920a6833e2df970ad52831979343e6a0c35049a82c1c2e0e0887052d8796c16b60bc705d38799c2cce09a72ae587774939555cbace585e4acb970cf304f99112af39768632f665672e2fa60ce326e15272e3c7a0c1304d98324c11462f22bf65d3b2c5dc26b5931d953b2ed3e656cabb65da534192d56cb86249b32acd973b290f8d51b2e15d63b1f373956b2e15d61eeb04f587ecc2ce6097306858586c11364072b665d552c99971ec933c65d32e3dd2444aaa65c24a43c62444aa265c2b74147978cb84ce9fd72b1970c01062d833ec1982173905225832e1592545d06765fd2e58827932afa5c59cc104a0c2505659e12aae971e3d0bc985b0c3d8609c3043e9292a96970c010f1e8316c15b60bc72925833042efa1e830b4183382aa970b93284587e4c3f46171b044d8326c7f060c7304b982dcc15e609eb0bf99bcb48895764b843d859ec14b60b5b062d824ec2c766b5ca525c58fca8220b3ea925c30043c7a0c5b05e38789c1982177d16a08343415720d82a225d412c1001784b8f3283312b0970b1b044d87ecc12e66168a825c36c4e0660bb0a025c7b04178217b0afc5c20ecd06656aca7c5c34c46e45778b8b6e857a2af1708871e0c96e2a8f171f1d38ac5ee2e17066e14adc5d6b6415916b8badf08804297170a730bf598a2aa71716e3192558e2e1802) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd650bb282f5c2bae5ee3046285b5c19a20c05057e82d62b52f701b1770828f43cba165d280d9325cd92e584b0fd15b25ebe0e7516a64bc200415aa163d06249fb2c3c02761b0aea85d941aca0a9d0aeb82f5cbdc608c50b6b87e8c55c20cd10b8d9f0ac18e61efd0f4582d62962f0801270b831c42ce21f372f8382a74aa2e089d3a8bde2b412ad5517bc568255c2eea634704a695ea413ea0cb7139c8337415d633a7040e5785e2c7a0a030ff15385edace742b28738b104fb22171d250b82b84c30d4a17a37399b9cf15a1ef704bb9829c2eea094d320b821ecf0724816b20bc78f419f208f9066c8260c68254817843d859ec14b60b5b05e38269cffa15fe78600824343c1a27c11c01833e42f86087b063d8296c3cb60c5b05438236c130e16270660833343ffa1dd1041685db4114145e78600878f43ec2168305865279e3c7a6ee7052d820ec10f6592b04c1823e2ddcf0c5b05e3980ac69023ea8b373d3e2c777946e784008b4443f4673a9058d85c6c19361fb3063982dcc18960b4b0bf99239c16a209c106d8834c412621ef9396c5239e55323cd519a15439ecece7d910b8e9359c15aa0977046297c1cc14e52a6b3b3dcea415c24366bdb3c2c1c190e0a5b0fad8316c178e1e7b17c750d9eaab278ad31a394a9adacf79a726b3c5a44f15975678b1e82c6c542268f5057e8f96ab2cf1e31114e5a59eaf520b073b6895e2aa2cf0b9306989b99ca4ce1f9337455b99e3ea2095d06d89b5c442856667b3a3825744dcd7a678b7487f52b4cf08012025823c294cf52670f649899aa4cf224324935899e2c7a0c69058a859a4bf4e1fb306858332c3d56099b10a185d34481629bd057e823f478a675a71f6085c6abf4f08010b1e823cc13e616cb1866836c42f620c030b188a9541a2209c11f2d82e6c11fa5f4aaed3c7aac2e9a29bca6d3c7be4edb175a784129e12c184965a78f2a9bb628b4f63ab056a5e69ebe0e0a9d245382c6c11360c9b0fd9825cc16e617b3068587aac14d609eb0bf985d34854e6aa6ad53c2274a6b16aa7b1a394a9c99964532a953c7bdcaf5209f6a153cb50cf14e1ef70bba98d1c19ba641b04fa900c4f3a178a7a6658f1a480c60928a453dd49c2baa4d2727935829e160e0c87052d87d6c18b6442aa793c2e4c3dee6b2731a395ea413ee0c3324935ac9e15aa1f15058a825dc16ee08c50fac8278cbdc675b4a693c2274a4e57527856a9589c196a1f4504629449c113a530aa493d6dec1a460ba2a893c7bdc1aee6e272bd48c94c13ed6e27844382d6c134e646aab13d5d1c3dee4a330bba9289cf30e09f6a513c30043c7a179304d1828b419ba6bc70f648f14c3f6608f304f9859a42f620db10418834c42c620d77068882b0419821739047c8bb6c10f62e9b052d82acc19061f270b515af1e958e092904989551c10020b930479833cc13e60d4b19219112c1b6241e50fc982d44d1ea0ba33745834447cb60a2306bb85a84edb20af90f7c8dc7414961777063982154151615e8a563c2e4c1a16170b0f8587ecc2ce609730679827cc1a9632430bf58792c3f2668f505d19ba2c7cb60a2306bb87be4edb209771d119e86c10623b32aba3d332cdc8d67478575827ac3f660973068582fcc1252093118a558d1e160e0887052d82d6c174e09a71610991aaaa8f1fb30f55829ac174621430ba68788c3fa60b2d1f2d827d43efa324b320d5b91e10020c01044e949cc1aca46cb051e9b5644e725b153f599422c15ba1fb304949a3d414461fd304f982c2c2e163e5b0639859cc3efa1f2b0bb58346c3d360a7304b588b6c64961f230ff18f1a412da0bb10418828c41b02080d05608287419820c0925a58296c10f608f9045c8238417de5e4d0bf75e61eaf520b0704438296c16b609a73b555861ef3964ef50fd15fa1e10020acd22b18e60419a27c2b058d837043f662a98ad43c2e4c17ca17e50ff2820543c2e1fd70f878323c2c3e1e9f06cf82e7c17920c530b29827b416320a6d3d8399c1c15c26f073f83dab4cbe0f4a331a475bc1e163e1f1d37bd85e0cd2496707a9fd96c1c163d7b078af282b52b60f08c3298382274f15a1f76a983de2b4153a1f7728839afac2dde0d65058487f541856162b0fd9859cc2f661e0b1e3482d22a20f0ad5065a87d14118a700704d7824bc9ff67c07052e87f542eca1e6f04f18364ce48a17750f8f8334445417c078b1e9db647cb6212106018780c3f660d8504f98232c18e6087337fd5c01e1a960b4b0fd9831cc2f6615f337fdcf1a4cbc54ffb8615828ac3c561fb30639825cc1696089b0fd19db64424153fb8b8687c74def63d1f0bc1877ac17d61feb0fd9831cc16e609f30fb582bac16360d1b06b98e89cc79a4d44bf7dc2c6482d650332b7d82724dad556fb840082b5417260d5d0fc99b5ac3f6208710638859c41ace1757041b878dc2d6e0db70fdb8335c2bca70fb3c5687a7415c252e4b87dc255cec360d6504a487f8c111a0a1cb7bdd6cec2cca1dd505ea87b542baa7e9b29bd56dee17260d5d06a997a843ed5537b840097cec3f6208710638829c42ce20d670bab820dc3c6e16b706db87edc3c020b0104e487f24ecf609570b0887e8ccd960948bb3dc3124a0f60db904b282d9417ae15d704f687e8c3e3616730555829743d3a09e305f89ad8cec42257728f587d2415c21e8906c6859d4dbb9507b8b1e8335ca3760ae10fd182c6c2e361f1b044d8326c3f660c730b39825cc16e616f304e582bcc3d961dcb0555827ac2fe6098d06c6828f42f620bb10f66878b4f17616fd395d546eef15a1e9d1ae38a89c178e1fc7052d8356c10760b3b12bb8f27ca79a15d70f3282f5ae577163d0bd882ec4131a0d8d0f6885cc417da1efd1360820943e0a2386bc5ddc4ec3f460a3d058d87c6c3f6616733bad82aace5c55f3bab9d87e8c16365ed30f8d55cee3f460b1b0fd985eccc7995b3b85c982e741726493b0bf287f94142e1fd7058c82d143faa0c2b0b1587ecc2ce617b30ef582aace5a5493b85a2958eae277163d057587bac3f66) (ReplayFast.packedGroup 6 0xd4b058d85fe4180a0ba3057c87be416a20a230525888346e3a0c73049887fbc1516085504449b06a88df0801293387b243e2a1f513733858c4f75e67af0fd9823cc13e617b1068882704180967af8f5585d34a0d57baf86a582d2c3f660c730b8d8f14aa75f163d049e8300cd1ea3aa12ed35b6be18020ad50657823149a6660a7130d8253416c226c324a75c6be159a5e80a8d7c2b541a7e76cf051f9dabc195e08c53e975dabe2c7a0cd12c9b859743cba62af067e8f96cd1ea3aa12ac758abe2c7a7677285787ecc18961eab2ac787be43e9a3e5b04e682bf418d63d4705b985d2aa15f08010b1e823cc13e60d4b0fd582c6c1b6209cd347a82a843e9a3e5b068885eac15fa2f5b05b98252c3df17d2f86579829cc716462f05c6833d415ea442f0fd7924bc10065c36a497c30043c7a09a3192d8e00c2efa08f90be3835843cb61f870453943328c5f0ad504a6828342c1a65d713e082ad4902e0cf8a117d68dcd86d7c2f86458262cab1e2ffd2cb3857a43e120938a217c3004468e2833043d82a8c14b60c5b0bc39073c19817fcf860082b5413da6ccf069f9db3c147e44d716888b104195e7ed7046287ebcc14e234731c5821ec2cf60a5b05ad8316c2f0e0bc704d39fb3c171a0af5192d83304154641cf845882eb2fd9f0ad5370d9ff44156a6ee6bb67c2b54134617752bd4859b42e0e1e5b04c387d1c2e4e0bcd102d8308c118a544eb667c28b45882542b30c383374147e1775246799b9cda9d48cf8400858f45a221fa3058d85c6c3f660c730f55829ac3bd60b4b04758206c2e9a48e73dac8370416a209c104de91544f3420c04b6a7c2b54195e4f8b305387ebc129a23472ca7d279c156a4816a4a7c7ebc2e4631d2a8a7c7ecc1a16288ea0a7c7ecc9ba61f6b06199e6829c9f1fb30b3982dcc13e6170b06b9944cab49f536b3f655a93e17260d530f9997d42a49f0a733f695893e14b61f3aa127c2d14eb1d7c4f856a87d64152a1e25103d833e2a89f6f8f305395ea2889f1f3f0b36824fab09f658b139c9213e15d61eeb0fd9859cc1a16161b203957e3e118a60a6b7c7d829c3c9a0a0d0b0689f0470060cf90be1831ec86ee1e5b0ee88236c130e0c2d05b682282db1f73b938bb5363e1706606abac7c29b4a4e5558f85c98342c1336085b13b4824a4cb4e0d52b8c7c787cb50d518f9c4182e4ac31f5e0f0570937dc166e0b1905369ea3c189227bb2afb8a89af51f163d0b7b9d0ac170652e50b8e9169c9b660c031f2d87df415fa52d932475523e1aca5278b247c200415aa4ccb293991b2ceb4a176506b296c544e72616b051e87ecc2ede1def2845824a415ba09f304f187f4c1616170b0bd89079418e6167304a88346c14e61f230b8283214146253b306c085cbc15821f59054a95034be4a600f043d5783e16320a6d3afb82cdc801e0b833c5685bdc9996089d22d396a9c113a5273236585d941aca0a3d0bb7877bc730668f504f198f8c909a1fd31f2d821ec3efa600f852d9d78a801f742b27fb85bdabfef2577205694ee29fef0c010b6495564544e78ad1ae382f1c3f8e0a5b06ad820ec1676257717bf974b2bbef0c8d2a825b7de193a45f6a6fbc31b4ebef1f1d22fb557de2e3a555922fbdbdec1706178304218f47c3bd60beb0bf587ecc18e61673050587dac2ed61e9b0b8582e6cfdf57af78b86829b4e2ed6af78444824a295ef0c01056a878f42efa1e83047c87de4118a1f2105ec5d3de3c7a0a0d0b0685df4d1ee2b6105e35a3de18021e3d047a87dd4478160f78f1e85df417b260c4afbbc2c1c190e0a5b0fad8316c178e1e7b3c195edde3c7a179305e38789c174e177d3cbb85f4a86ef0c01043d879ec14b61f5b062d8321c1982160d0f265e5de141a08a3065c8344c1b057177846182c64962e0acd3c6b85c749ace44d52d3b5d9de2f6209f30af987ecc18e64536ad3bc30042f2609ed044e8255cd3d609f7251998d1cdd6e65b7359b833e411f267b704bb980ac19b227c1285b82f1c2f8e1fc70b068358414b61e5b06ad902daaf6f0ab305d659ede19a244d70600964dc1aee54b717c783304178e0827057a87c8414b60b5b0ba38351cf22165b7860082b54141a5ab7320d8338c17660af506c983304134e0ab91c4d5bade15aa1f450462835dc12ee0cd12c9b9135ab56f0c010bc982834c8360af5066082ae411f2087b174d8296c10262586aa5bc78f42e7208b1047c8bb6cd66e0c83174d5c2de145a3ee6a85bc22e419723802a05bc2a9c3f0e0ca70b4387e9c119a2c2104c982c4c156616b305d65acde3c7a087b0b3d8296c16b60bc704d385df42dc6425ca69bca0cc468e0cf5240b594de7e3632dca29bc7aac10d63120ac9bc59742c7a0b932d1b8f96c19fa5fd70fd987aac13361f4d06a9827341646086b196082e8ab46f0b93347a82c6c3f66099b042d8354c2caa46b2ae1bc5974d86f0b932feb87ecc13160c4b0fa58266c10b616f906a982c8c15ba165537f585f8c19655fd7840082e4c11e609f30fd582c6c3cba0ba31cc182c8c1aa63dfd2b858b6f41b36401b3b80878c418e60d1105458bc6acbaf0c010f1e9475c19f208f9066c8b4844f8151d7843d8c96c14b66ee6bf6bc20043f460b1b0b8d8326cdb921fb3063982dcc18961f4b0f55821ac2fe616f90fa69f4cc1b020a310f50836c4130a08d12d855135efd0e73a8bc6bd6a5cc4ae52570b2e8200418020ad505c985e4cc7660aeb0fd985ecc3cd60b6b04cd825b41aa655590f199e62485164d6706bb928ccc68e1f451a479b95c1b020ac1066085ce411f2087b0b3d8296c16b6615785d38269c2fa60ce3212e5b95e18020ca1066082bd4c83609f5040e87fb419121de31fdd85ddaa4af46cb30b55895e10020871063887804d92e0a9d3acb828f42cba4f9705c982b741aa6099b0fd98282c1a920d650bb282f5cbdc615d6a7cbc2b543e8a08c504eb85b5c19a2163d05c989ce415ba3dfd06a98266c3f660d2b0fd588cbc13997597856a858f42dd61eeb0639859cc3d160b4b0f05835242baa))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9d724068a06142e1fd70b0f8367c159e0d453e9f8f61bd9031deb0bf587ecc2ce60d4b06158592c173646eaf240fa2041a2e1637056f87b3c13de0a6d05089523bd1030b450536b0205210217b7061782844ae659081a9398335d4103717f3b0d702062dce47eb040b828443be60b0913947bc0640829d010f678203c2dce0cd70567830bc153aa701c38083465360187018536a2c04168aeb014d80d91fc3cedeb0186249349b56030be10ba89d9db16031dd5323f879dc113a7ecb05c198d1dfa0252570ee77f406af520bcf6e80d1b2c4e719d018b1e82e4c1a8af101055e85af412a60c570bdb829b54a030a9d648097a74170677ad323f85fdc1422089d2b99724061a32647f0bfb7c40614da52ff3cff82c6410027fff5000b18043d020a9d67009c06cc8fe497f04ab73806170620110ef587ecc14164fad04ab82274ec35c60184009d9fc1002c801068087c04165e0a9d52008297ca9120cf70508a30042dd61eeb04f5831cc2ce6097305798782c17e617b12c9f87b43180327390f2f859b4d27e0b832d5387e8b480316c9223f833ddb002b801844e985abb0030aeb0fd98797488d62400e400de9fc2d925559223fb8003a00356893075640065556733ef000daffcfbfda001850b87f5c2c3e5cbebfffc7d9412ca0b65299f97cfcae7e5bff0fbb93bfc3cdd5bffa5ff9affe1706733ea5ffd8ffce7ff7d9129ffdedac402163ff8b8e93eb4fbff6347399f8804455561deb0bf587facb51252a6bcffc200413021f6705ab87c3c163276ff0fb282d9414ee090f277fc2674e37d76ffb57f83124113a4b7ea37fc2e4c3f261e5519e35abfe2d920a7704ce911faa5ff08010b1e94dfc15321e990f8782c64e1fe0a7704ce9c6fc121e0d1527d682e0c4d8170ff8fb282844c9660d8b05c585e2c3f660c730b398266c16961f1b29d98f51cd49e0ba2a5bfc2844b565737f9b5d821e2a6ff64bf363f831241a32457f050b87f5c2c3e3d8718089ca2a8aff0801373f87a04e2fe497f850898982e2ff0a0b0f0587ecc2ce61deb2f3fc7c6c7b216e7f8400919fcecff0a8105c885e446bf1467fad3f9e9fe8ed6742aad3fc20041a021f01044e82844cd5664d93119936aca9656c7fa95f9e1fc19ee099d323fc5b2488ff73ed27d65e1fe957e56bf2adf901fc12ae475938df966fa80ff7bbf2aac9defc16ce71bf0bf35defe462253bf162088da456a17bbf868a83164db7e231122df94efe40221feb05b9835cc46d23350b6dfc200417221f9105fc556fe1a9646bf05a5516fe588223692bd1566fe1002087105389a06ae37f407925ae8b604178e1fc7052d8356c10760b3b3a3c55afe2d961ecb235fc7ecc18e61deb0b8d8f642957f170b35c58b442a57f0a170feb8587c16325cbf9ec3830ac3f661deb10089074ac97f0bd50fb28259416ca533f2b9f97cfcb67e60bf8b7787ddcf1961e6eaf9fd9d6416ce08173fae85f9aae7f09570aeb82f5c8eb27f5cad9fdccfc402217b919a85ccfe58827eeaa99fc33dc1ade78cb04f75f4fe1856162b0fd9859cc3bd620112927594fe169a0d4d0fba9d3dab27f086916c85a4fe153a634719a45c4fe15aa0db90af28230cd03e66df1020829b41002543f0640828a418ae0b1905a291fac17e6097304f582a749d5a0b6731a395ea44e72591eaa1fc58f4168a5a87058c98f7c157a16bd0bdb834f43e7a5e9d0b218306c2c361e1b0fd9859cc12e617b30685877cc121678ad0bfb8227494e563df8400858f4153a41df38bb836d42f6a1637068087c04167a08bd3c569687c113a5aa726c787e8a83bf0b573c5698d1cb43e57a9044e9613c3f1d66df856a9617c2c8a08b5046287d1440820a6d058c858f4172648df2d439b57c883e58df31af8267498be709eac6fc5c74113a6c5ea46fc200417260b910bc887e4414520c5704f38779c1b6209f30af987ecc18e61f4b04cd82d2c6b063991040258d7e2c7a0b932d439f17cdabf0abd0b5e8318c14c616630f3185edc1a7a1f3d04298294c3c7e53ad0b5797a042c860cd135858286c2c361fb30639859cc3d560b2b0435877cc3e9a09cd200d835d2f8bf441f262f9b17efce2709ea62fc20042c7a0c492b0f9287c1b6a7176ac2fd1c7c2f5a0b45054e99a7cad3e0c49068c88104873e0a29054b822741726165d228d828f415ba0d5304cd87ecc13e647eaa1cfc20042c7a5a87044e9587c813e717706da85ed42c6e0d010f8082cf4117a0a5f26c79287cc2d66b59220f927cc468e0baeab4fdb87ce13d669f8b1e82e4c157a0a630b318794c12a60c570bdb834f43e7a1e3f3a4f9387c2fed749f868c947342c860c1b0fd98342c113a78cd14475c27e16ce15f70fbb9687a813f1793043d859ec5d366b37052d82d6c10266156a38fd2c7c3c520a1705a29c63a963f5e1f102082c64a23e491f05a29d47cb23e5e81328f5d47e3f1e5e8105c75947e14be0a970f9b9385ab23f1e5f0f4b9c5da923f1fad0436830faa23f173f0f1f87eb4168a5e80af0fc2a74ec3d6e1f84ce9387ebfee7e70bb0fd8d1cc715561f85ab82e3c10da5acb30b55687e19ee0a773d7b5287e1002163d3d7b826d4176a17b50b1b834043e020a5f067b821b4be55441f85978279c141e7af6b40fc5b242f260d9d0bce87e7410ba0c5d06cb85adc189e0a9f05af85afc19521f530b6982a74e7dd4befb90885df2e7df5f6f0efb8346414da65ef069f9d7bced9e0a3ebaf7c2d14113a5256b2f7c28b4fede69ef2cf7c2d14cedd69ef856a828fc168a4ccb33a385dd4db5e76ef0fd787d14f5dd76ef8b9182e8c5a861fdd28b35ebbe2e0a7b6704a6827d491de1fb306a582c6c924e089505d19a3d414463e5b3b6c82be46e3a1fef06b29d59a91df0d0b0f55829ac1252174d30185fdbe168a742aafb7c312416320b45053691dbcff9d676fb29b8f0ea8edf0ad50b1e82e4ca35e0a2d066e9c6bc147e177536d79459c3f5e1f453db38253413ea446f0fc98225412ba53af1f2d82bf4ecde1fb30f55829ac7cf2174d20185d9be19e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a70f3d895dc58420cc93a0d8264c1b2617a9067187a2410321fe90be98d78415660bd90462823e42d6a09b905028311333c30acd78f08317d63c25e8104af7c786bbee7e28d8f0c5b242f261691320d8230c160e0887052d82d6c1276178705d3858ec134e25771610833241592099306c9827c419c617a90be987fa4183257b6cd70c227415edeae18400858f4172617b304cd9563c1aa6752b1f2d9f25419fa0c3155808360379c3653738317738615fa0c24ce70edd8415c294e1057bb33056c82d7a10b488317b29c30b9306249693ce856fec129399332c8d964db305c18317c3daa15d50bb283594147a1733054e82dbc14ba785504f18b6f411da165f0fa389ce43cb6095f0b83979336ec30ad57bd0836e42bcab641062f8230d26c20c49293985d94153a0b6f052e8253413c61707322e823b326c3d9213bac82534160e0887052d82d6c1276178705d3858ec134e25771610833241592099306048778d52c2165d3cc4828f4b9820aeb3226825b352c3165f0b64acc8413e2095f0bd4859b43fd20c190f56705863c7a179304b18358df581de61860085b2416820da9042b8795c192e76cb493083124a4e646cb0bb283594153a409f31a397ee4182e2fbb05f3b2a842d2e76ef2bd48265b24c3176704cea0984fb21c2618b369a4fb04c3dfa10b2e9027c15aa0b9338d79e624ed5e0a3d0af397ee485160aeb046282f9c3f6608f917dd8272c2e561e6b05b58266c10b617d9060b825b41aa61e650bf1831542d4a1fed2359832241019dfa18b4b98d1caf52b32104cb73e8615aa08c518a17de872f4253ff6bd0ed9054f4197a1cf60aad054f431ee705178273c105e0ad70fe7a5d03374316c90bc983054142a16150f0a8245c146e0d1f04cf87e7d0b42ccc10b677f686402226d30ef585face3b233510fd9859cc619a0cf304f982bac2e160b9b3e1a9806b0b430ad506dc857956c82171f0461a3a84691e16910f888316c11ee0a5b2939857ec2eca0d65054e825bc3dde09e32a26927ac3c2645b2c750e2a8418920a9d292baaa84110e0b5b04d3b6a8412de1765212776a8615aa09e31b4897ddb5543dd01236c72a862cba4e0ac550c23dc133a92a13ec874a862cda653ec950d4cad6e42d4a10b2e9c6bcf312a521051e9dabc85160d2f1dde836bccbae8d2111a37528618020ad5044facc848db20c9f05838221c190e7b6762909e62c2cda53eb052d82d6c3eb60daf0f9082fc418b6163b0f3d8330412de0cc9047c83624118a1eef2695834bb6e430ad50f1e82ad4116a9321599091b64160e088706438296c16b61f5b05e38269c3cf670ccd990c3374ccce0a3cc990c5974e35e79893b57a9484147a0d2f21459829c1b5e2347269ba348610f6f521855187ce414b60cfb0fc27948610460d04d290d67bc193dc52186439e62c3eb61e7b0fbc7648615eeeec0cc90c300415aa1e3d046083664173217990fcc82b9c11ae0a8f0b278253c3e9e1f810fdea4f05a7820db95b208363d9f82167704f28230c133a1f79174d821ec18f60a7b0b3d879ec14b61e5b06ad82d6c3eb6093b048382e9c3bb6177b060385c9c3c0e163b04d38321c4aee2c21066482b241b2609ed2995a4085c8430ad504d18951c13e21f6d067182d34129a6ceb22f385ad42cda0b950fe88208c45619021856a828d4118a1f450b078783c4a8e09f106879e3ac9a56170ee7e0c2b542f260c493a15949cc8d964ccb05c1857941aca0a3d0fbc85c3c153a087b174d8296c1426398305d39306ba78373ff060764f0615c283c10607b7904ea7983c1856a82e4c1b72b64106c785a442cee742b293991b2c9b664ccb05c1859943daa15d50bb283594147a173306879e15414ba2dbd054e8278c2f1e177504f6903ace48a3b612a26607062e6ebec0ff60d874d3d81bec18bef820fdcd819ec18b869bdebdd831ff706ab82fdc3bee8e40fb60c28bc105e0ad70fe7a3d03cd830bdf746069b06197e558d340f87f3bf5830ad50ef2a530599820a2f5b20820fc133a08c30f499117525830aa706d38296c3eb60c5b049d878ec15920cc90600907042d91ccc1da60b53031983170d05219bdeb698326d355a075306f6d66732ca60c2b8531820db92d9998b8c107e0b8304ce957e33183b641351c7a30610028e4147a0834043e021ecf06a2ae90410becb410570bbd0419ee4db30fb299aacdb55ef41856a87794133a35b6c7a0f5d042e1a7b8537bd75d06168a9741856ab8d05968215cf2d2785bdc3bcaab4105c1955649f59ab419d4c9d4f396830ad57780859943dca1de50572a4603c6830ad50570a15042b9eed413a159922cb8621e76f6a0c2e0dca820c49266591b2cae661665054e96353ca830ad50f3b95d64b8618541b17188044b49e1f83062182e0c3bd617eb38ec87ecc2ce60c2b0b8595564f7165dd50b32941cc979230ccef20c80443bd617eb0ff59393ce3b18e4186dc82d15ac81b6418b86917dbac830ad50af2a190411865f07752061906c31e085f5d20e6904eb3643b2cd20c2e0ca555ea418b869c4fb548308010b1e8260419320a990b4c8339c16ae1f57044785a3c189e1e4f05a785cf4197a0b456620e41042e3ae8410407a110415c262e33dc5958c49a798441a69e82b543bca1f1d78808263bd0830db90f8e82274131e0a7724a6996cc9acd9041d6c08203de7020ae1056a85794168a535953c0a5e0414ee484f36ac87eccd61655250fd165e064f761e9d151369e063d927d250f75859cc2c367d910b2185c34f7161e9d33c6829dbe7030ad50af2bb604168abd81053b94d643f46fd8185c19e2b37b0353590b08936343f45ed81b89f8263b5b030db906a2829b563020a774cc08599412ca0b6505878243cf196098f0f089c8cb3303737f119c8290c131e099d78c0d58c5de01b181862487d9496fd9181e940857dc3cee0b7716a385ddc3eee0957067b82d9c1a8a0a6d1bc8b400520020a3d3ec887e0c40221deb0bf5bb2043f66167318669044419e609f30b8582e6cf86a54cae940c2e4d4502) (ReplayFast.packedGroup 6 0xaa710b8e9ef4c3f661deb3399b5e856c8281c104ceae1c5dd81aa71c538b29c62ccac530c538f14c43daad270d938d893cd279d271860085b2560e21e7104b8835c416e21ea905db85e0414820d29723882b5cce661f6505b28cd44dd45e47186dca21c5b0e20d5727d1ae1c68d965b14ec38c312411921f493d1c95414c7458871841d9a0ccd101b0718b6485e4dc762179d042e832fd67621fcf4fd8b7ec759a21df6cfd8c78f4e856176506b282e0caa0a1f6f0ff782f7d4d8209e31a478316c2eb60a5b0fad85d1c154e0c27047687a4c19ea4380d9d8d9ccc3eca3351229578ec63c7a1793765885b0c1386cdb104179c8cdba2254792971736c615aa0db95f5882fdce856176506b282e0caa0a4e8d04778207d2e220acd36e4af38546220aaf046282a543eb2310105bd8296c18b616dd1a47a9ac37d630ad50b6ea2ac4155e08c55158823bc3cca081f6668a5c442d22a6b18b868230dba62371d2ee4821bc3c62165d5558d0794dae27c2ec558d4ea4e7520b832a8293a34e35ea310d158c2b54152a09e305f887d642e4a5b6318807b2c789628cb106dc9863b1963756b6668ad2c62b9e16f7297182e0cf7164face258c5c3531620db92971bc2c53a0198b1bd7bbbc04ac621e773a15bc2c6170661d4d858c300415aa1e3d04608366417321f99046b82a3c2c9e094f4c9085c75ce62dd1178f08303c1b1e15e54d9879cc62f1ec5310b32aef442eeaeb310607a6cc7b7a267a2f598c2b543eca096505b2859dcf446170f068782fc43e32175d1d4f8278c81d60b24ee98c78f42f260ac306de82b4c2fbe574b3431a4004170673b8f298c57954a637af730c7714c7c262171d0f4e98b3411ee0af70efb829dc2fee1ff70bb38355c2cee0bf77460784c63c7a17935018859f43cfa097d056185b0c13861dd305e98215c176e1e4f046f826fc1b7a0ad3056abd344105e15e5421898b34193a742b0fee85f7c170673b9056685974db92bce15188a7445b622e2517f4882abd89220bb10bd882314103e08310f188254410de29dd1a478dc7308630bf7666885f7c118616915818a9a4536a261872ee495d2b60630855052a8207cc436086ed018c300415aa1e3d65e8832641b320b9905738235c151e1e8f0b2785d3d3242f4d1060785794113a16776de8aef4799a20d8eede8c5b241186169111fb87de397a38ed1048b828dc111e091f068f85e7c3f3e9ba1056abd3443fba16cf0af28227411eef5d1666885c7beba308c30b48ba745c4a29b512ee49861ce752448b236c834bc777a60a6f4e8c2b5417260c33534885975e22208550b74829543f660daf0f55829ac3e8a7b670ba69cd648db20a230f9663b4618021e3d596887ad43f6a0875063a829d43e2e0d370b4787d7c3dbe09df5568c21043c8217bd053eb704365a3a4d10bcb826dc189e0b5f0b5f87afdb3220ad50efb87795e9a2acd1c668b3346aa0a478ac668f934417bdf4d185c999ccdba22414f0ef579346ec72a6c0d268c2b559b22aa416cc8a43442e2e09370b6fa444419eee8c10f8e87795e302085ec868c2e4df8a2e2514da889104c30e5dc90fd99f644de1622432dbdbaa442e561e6b05b585e8c1762096d0f8e8588c126608e90618ae64336a30b932a82bc544176208e90f74824c418628d5111218c90cb6f61fb30b95879ac16d6558f0406825b59aa346ab0b0e6354610020b9336e48e85cd1ea0d8105d1a724410e61e730499831cc12e61f2b0bb5835ac101a7ba0f8a8c20042c7a0b9304f9857cc17e6ea910fd9831cc12e60acd6e88956ccdb92bce1518885ecc19160ccb04cd9563c10161ecb0be5878ac1aa63e5b237f82bf419fa08fd3b3b85d441b0208f13ff59df4bc4a30b930b6a87954c8a2f110fe28c20042c7a0b930fc9830cd4d22165d0419bc4449ba608550b74833a413d20a550fd999ccd492241e50bd98312c19961e6b05b58246c2d3615f305f985fcc3df20cc504b6831cc12e60b733a1085dcc10160b4b04f58326c19e20a3d0fd182e8cd1ea5df705c19785c7cb61f230b0e82bf419fa76d90ffa836042c420951237a9a2057b229d9106ab9e8e46875bd918bb3998e4bf719d91cb889b59cb1aaa700e6c8c218c2cae08772f4e82e0db322e59196a385fdc652e4fad1e589ee2b7323080d0b0e76646113a62ccccc8c2b543cae0c770ffb824fc3e7e0a2f0ef2b05843e3a083f351c8230cd2cdfe9184f9857cc17e61fb30639825cc3bd608eb04f599ccc1abaeae105669c2db4d230b930fc9830cde2221fd50fd98246d2521ea9185c9857cc17e60c7304b9823ac3c567784c948c78ac12e60bf3044d82ec4d1ea0ba304989031339230b9306a98266c3f6609f305d8878c4a31e0ba2ca48c5cf4197acc40d248d3c2c15a9c4918b04bd445a1221fb306858322c131609cb04cd9bbac3c62582b05d17424610020b9304f98282c17623a170f24878c4186268f505d182714a31e0d810499821cc6e0e0ca4cb88c2b542b9e15e5730871c4615aa1dcf045baec462bca7176ed88db72579c2a3110b2e83254179617cb0fd9831cc4ed216eb757068c462c7a335106689a3d463867676ee88c36e5a0019d1185c9bc4449d2a1fb30f2a89f33ea230b930615858ac3c561fb30b39825cc1396099b0f058226c1aa61e4904e282e8c12662c8ef888c27cc18567a6705d86444782220a6d058cba30382230ad50b8ea384419ee0c9d042f85794544e348f7520638463e3a085f0b48ba903ac230b374b08c7c751981e6118bef9863c2b9dc6118600878f43d6a1fb5043a831d414ea1f170f1b834dc1a3e1f5f066f8277c10821e410bde829f41632dc10de08c7c756c81dc11ce7085c7520220db90f8e8317da002165f48008257c2cdad01105c1880444da60a4d0ef582c1c3f660a5b04f985e1c17620831213c740465882441ac808c2b54139e9ae106248279533c2165f0f8e85b2415aa1793062f85a44c83608c3058385c1c3e0e088706439a2e414b61e5b06ad82d6c3eb61ec5049d85eec19f60ba706dd8781c2c76)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d30ae9831dc18fa0cd37e94828bd5552caa937fc6aaa7a552caa985c19d0acbb9261874cc874aa6180216c9056a8268c2fba1e93055385a9c134e0da7052d8796c16b61f5b062d82a1c2f0e0ac706e387c9c3e8e167b0443878ed99a2083f639482b34db925dc95e70823343e7ea3110f578231411f23a9b12be85c142c1a08b906b085d843d460a1f058e82eb417ba548f0bf4833243fedc729849f82b542eea0b4d320d93444889ee329045a823147d521eaf0ffb95604e0e5e3298600833e411f21f2128267f4a6e46667336e8894b8d2002083f0bf5824fc170655f90f9f859ccd2ce170b383987fdb0a5316c90bc9a572417520c15050a858543c2a0a3705478347c133ebe297094d9ccc3bd617eb0fd9859ccda61be298b67a168599a2ce28f714c21edea422832e714c5c7c1186d6290b489de8bac5377a3040082e4d3852c629b6e4b70a4176217b11d0b8234412520b0b0b85831cc2ce6176b0539825ac1b02096d0bd0836843fbacd5116de770a6a29e09f2ce14c300415aa1e3d044f85dd5db928fc90516aff25a0520d2f26998b9acc14e261b320d82d84bfce49e71c0182ad413064817047c740a6ab0253a9049487d442f6209f30fd98f14b7f930ad5046287d141a5e0daf29d48c94b1f930ad5064f91b642cda0b070b838221c190e0a5b0f2d82d6c3eb60bc706dd8269c3cf6daa17ee4823e4116a0cb529f58264c1b2616e3257b7f72615aa1e3d3cc582ad49391edc9856a9cea4c30e0d2f064f823142cda544ecae4c5b242f26d8c90bce8217418ba09b70b2787d7c197e0b2959649c8ccce66dd11480082f7c3bd617eb19a8828fc1a7e1fb30b39832bc2eea166d59d8827cc2e1617b1049482544916a17cd0efb87a1c130e0d87052d8796c1ab60c5b05e385c1c19b66808d964c7f3d79925dc92a82a33443bee9fb1044e9474b79930a3f5c649541417be8cd1389f85dd4691e0a91062d8296c2fb617470676823b413c60808dc64dd0adbf61d8c98600878f56c9208c106cc82e642f321f99046b8253c3f021fbd4c9082b541346d1490607bf524159a6dc978f09772579c2a31105c18583c118a0b79043d831ec2cf60a5b0f2d82d6c174e1ddb0bbd85c9c134e2c2106c98338c104622b10f02826543fa1fd498bc7822742ceebbd176a4c2b54118616910bbab6f443ef21719043d859ec3cf62e9b052d82d6c3eb6093b0483858ec190e581b066495ea48bce094ce8a4dc8ccce66dd1106c785fac66a2178f0b398583c2eea170b7598824a4e66a54890b3b6d9278c22a24906dc9c8ccce66dd112971bf68466a20b832c3c82275e492b4b12eeabbc03e4936ea3045b87b5c9f460b652a4468926180216c95dc4879c412e20d7105b882edc2f020a41056ba21c508920c490fa482324c13255053d1c611262c7a0d573a1599e3417065505049485cdc1a16170b0fd9859cc15d617eb5c00b1c442eea4fa32a4789ce4fd66424f051e85f5c156e0c030bb28e60c137a464d0fe987df42e8e0a5b3dbb6ee2787120c493a1599e34170655050494a5c441a1698b10fd993a3415d6b800e1c4fb6254a621e776668ad2c4ac628700f6c4c78f42f260ac30b618270c1b7a0ad3041782fdd0b12ccd14b886162615aa170d0b488230d25120acd36e49772579c2a311055782315bd121e5d04948342cd7a61fb304f98e85bbd1308010f2e824a41a160b0b0b8587ecc18e6167304f985dac14e6096b05d88e85c1b02096d0bd0836841462086f0fee8b6f46e3a2ebd0b0e64a26db1e61872ba568a263d6a1717049b87a3c123e0b5f046f85b7d2222e8c10f6785c75f1121f1d042f8227419eec4898b868d6dde201f889856a87794113a0cf6cc44c7da43d92f7090f5a85c5c126e1e8f048f82d7c11be16df4888ba3043d9e171d6538b2f443eca096505b294cfcd8a1f709860085b25f812094106a082d0413520da9042b8795dd612ca7149847ac262e3a7bd30fd9877acce66b641054e8325b2613cbd10f6aa242599a20c97748487b9d200267336e8894b8c16ca1f6504cb8cd442d2e0b830ff39e10c2ece15e70bba82fc4c8560a5d362e7a4262d221767044eae1c31213ccd1064baf8243dce90016e8894b8d821309970b4b82e0d84c1be0986dc8230cc68e409f450482b34db925dc9056aaf3842cbaa3110af397ee4118a1e650b6e823e4182e0b3905f3878c555618a098b4b85dd4af52094d04cb9818c13ea09f30fd9923bbf8131e3d0bc9bfbc41afa0b7d04b18358c2ec61ed304e98574c18eec4096538aa0238813171d3de987ecc3bd667335b2082a74107da8098600befc4145e9001391999ccdba2252e30f9f820fc3bd63351049f82e0cabf2166d0fd9833cc13e64e4d0bd882a9c134e1ed1052d82d6c158255eafdf8c36e42d920ad565e8a17c56be2083f046193934154e16a706d38296c3cb61f5b049d877ec3c7617a97af887fdc2eca0aef0b4a9fe8bebe3445d161d6d7c62e1a45f72a82bc784193a68634cc8617c6dff20b8304619cea4e856083f3ec887abc3feef1e10588822444f76445d049f97e8d64e20c5aff78c5b242f26b0b16308b59c417520c15050a858543c2a0a3704cfa6e842e3aca7105c9b0bc42d9e90013399b7444a5c61f830ef582fac66a21fb306399972c1a366114e178c36e599a2171f046182b5597a21ed5044e823dc2d22df7105669b724bb92bce15290a8c441a5e08c5305398e2c8c5e0cf505c6a43c43dde1e6504b782fc4f89d90f1a85b823e410f6325b052d8784c3ff60864efb8c227c2eea09ed5f38825bc3cca1eef70b88297536e20a5b043d82c1c5f7646d906d79dbbcfb019b71860082b5418b61ffb0b2382f1c1ada9971069794ea5dae208b53065877c419820d89045c87e93dae3f971236c85c1c190e1e5b0fad836ec3e8e1e7b06769f1ac3be260f6fcb8ddbbc17460a2339ac665c615aa1e3d04628b9acc14e50b70bbe825342d060864f0b8c2b5456526747069797e3c8db1be7184f182fc41a4a15fb0bfd8296c3eb616470663948abace3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4d9048fb0f63b7b399590f5a85c5c126e1e8f048f82d7c2dbed3d9e088ac76327b3089d6eec82d153241c3d985a2a6e8307b3163d047eb73837bb31f6755207776773b20d9104b382c5c1b2e0a57044b82d1532b2c5d90b73bcb65d481c5d986dca6565e5b2cb40dcece07641b720d456308ac765ef4209570fb2a820363b399590b8b858dc126e0b5f0b6fba30303b399597b6c87ad42e2e1637049b82d7c2dbe8e410f677db66168ac611496cbeb641ace1ee73d83bcb65bcc1fad9856aa6565a5b28ad90fd885adc3f6ebb10c56cecb65b241f2d98570ac7a365b39de958f474b6619aef6c0c96cc325c166e81c0d16cc5c3585b320410f8eb936569b297590f3b87b3c101e0cd70b7382b3dfd81b4d9864c8323c3d1ee758f26cc3515d1b20c99047385d5c191e1e8f2d27859dbd1b39959606c87ad41a2e17170b1b824dc2c3e0b5f0b6fae90381b308010b1ea656519820a990b4c87d9c19ce0b570fab87c3c2d1ed7598627aeda32eb30db953ac79d66168ab640d3acf8d6576b20c9d0bb3b356376b3163d4cacaf5643d6a1ebd068b85c5c2c6e093705af85b7d2221e359850b830dc3c3e0a9f05a296a1b7ab3080176ac832055ab1ed59d520ab566168a45f6e6acc2b5532b20c9d05b387fdc15ee0a77067b87ddc1aae1df70af282d14c31d99598f1e85e4c2cfa1e7d04be82b0c2d861ec304e18774c17a61f97042b836dc176e1e4f0f4f8237c117e09bf06de821f42ea60ad3053682d141632fa596d2c6196694d66df6fd2ce47a41486bc10ed2cc5f7c2c7a0b93482c83124e8560b837b3489b4c99963c690b7082f849d1a17b30439829cc6a020acd0fd9831cc2ce6bce10fd582c6c1516170b06d582e6c3e9a752b347a8f96c19fa09cd0b2e826c41aa66973056e859242bd19059856a82fdc3bca099d7b3482b846a32082f0461a9c649d1a0acd5e7082cfc10020b934ecc85ecc10e60a730fd9831cc2ce608f30fd582a2c2e160dab05cd87d34fa660d11055085a843cba165d04948354d606215dd0af467667d332080104f9857cc3f660c73064587aac10d61f4d3e9983604154216a16e14956cd606215e8f4ccc58f521320ba3347a8f96c15fa08fd7a4c87ecc3fe616cb0f2e9699c2d920ad504f69dabcb86e0aaf04378eef47146371d5158895dc103e08ef0f3283094122a0a5d714c85ea4fc561f5506589632c4d7a0a5b0aed87f43c5330c0104f88be0c1592095104e8820ec1b620a5b04188316c19f6763afa4cc2e4c1a16172b0f3582dac123667eb04b69dabcb86e086f1dde87c8c6e3a173304998207c3cba6af70b0e6426610020b1b0b8d87ecc18e60d0b064587aac10d61f4d3e9983604154216a106d8823441252b0313bc569c6658822ee1040082b5448821fb306858322c3d56e91905669c18c64621fa3226b87d342e36089b0557831cc12e608c50435878ad456208ef3f6b821bc6e3a081f0f329f4cc1b020aa10644836c4ddd608d15818824a3d233574b0b1f828b48dce2a7933738c95473699119de0cad8643f6216b76f0cb7fa42c22e418ef0cc2b541b720a110f088255c166e1de577806d8662d920ad5410c828443c2223690539835cc2ce60b730ff5ac8643d520d572aac87794cb51b21985c9979fc12a616bf0fef8b51d4a018219eff485845b031bc198600878f43f6a0875063a829d43c6e0d370f0f87d7c3dbeaad0f20cf60643f6208290b5b85eddfcd20956ec0cd8f342f660d730fd982dcc16361feb700c821dd15d19019afc58d0ebc033d1e90b5f97a74185e17f716a3bf603bfd3f7e973f4821dc3dbe1fdf7520830bbefd31fb10f1b82cddd4820cd6f3f4c30043c7acbe90fda821d418ea0a75069b8787c3ebeaad0e5f4c5b2415aae5e90f54830dc2e6e0ad72ca6857953bd20d5704ce9a20468759de986249332c78d217b3053987ecc2ce60aeb0b85914cbcbd3c5e9054fb0da38bd30ad54cf485794e27e0bdf5298667a615aa1fcf7b608573dde021de5108d6c7a64082e1e8e8f4cf47d23d31f1d4f60787a61002f2e9064082a041b22096704738585c162e0d970fcb8315c14ae47eb04f985fcc3f660b730ef58326d15d20897056a89c5c2dce15e53f839c4fb15d33d1f0fd17cba62c7a0b936fb482af42d7a086304a98595c2f6e08770ba785e7c3dbe16bf04df87cf410a60a532f4e82e0d91d20a430fefb63a41892099d72c8763a62fee4ccb0fb2822749d99c8e9861782b542bcaff690bfbb03a43fbe5f07389f703a6193a46cb25f97fda618921e9d72c877da61002163d6db48260419320a990b4c8339c16ae1f570f878223c2d1e0c4f0f27aeda6169e9490edb4f55a417ca1e170feb830dc191e161f0f0f82a7c3d3e0b9f41b4b0da6e31e0acec1b4dc8ccce660b1f0ef587ecc18563d870b3287d9412ca0b65305f755a61002f6690f4087ec41ace1757041b878dc2d6e0db70fdba79a412aefe6906dc82b543bca81690b8e8267519820b36c0b4f1225ac21fe69856a8335c13caa530cf34c2b5418928e6972988335b1cd3717f38ea7d9a615aa98895144b11a5c8d2ca693d838303cce6617eb0b39877942e1670730b3b729a78c220ad50af282b543bcafc690ffb828bc99966b5125c57f1a798d20bf704179d0acacd6dd112c3c731a7c2520ad70f3b945342d9e089d7460791a6f60ee1290f73711a6180216c948d48350416820c5105288794413520da9042b8795c188280690b8e82a75bd520c96c034fcea5c2521ee776d485a442ece4ccb04948342c3f660aeb73d4ae0042d2de7a98bbaa1ea44e720996c3d4c59b4113a7eb3051e8288c11ba0a5d06d6966842f99f3a9c1d487b9ce466dd112971a400582120c96c1d4c36e5bb52ccd13b65776a6c68eada976d4f3344192dada9840082e4c2e1a409f6f30b96a58c521696f2d4c2b543c7a57a90bba8265cc836d0290af3823159f4208f904c185df42f8e2d8f3095646a73d52171d4c90b18453742dea9054ea0703bd5372335b2067aa63c7a17934294835f416fa096306b182d8c3da6) (ReplayFast.packedGroup 5 0xcf79060790bac40221feb05b9835cc14da236958f473de61b72de790b869ec1c15aaeb790b078231532b20a6d58f4a648415c2171d5ebc7ade614da99210b8eacde500721676d9bcc312532b2dbd176a487da42f1e5e813b57930ab7af30d79043d831ec14f6167b0f3d8296c3cb60d5b05ad87d6c1276090705d38776c2ef60c070b938781c2c7609a70643aa0e411862c210b3b8ce6c1b26257705648332532b2581b7210779e61b1e0c6d5e087b9e732b2170d7520bbc031cf38a79633ca99e4192e083f05efb98434cf30c6d7edc719e62e3ea2790636a196374f30d45753cb29e4112dea79d93c82cdd94f30c6d4b08629e618be0c6d63086c9e7c4f24a6b0b8fa09e3c4f38279513cc5c7c18daadb8c13cc29b538f20c97041fbd1e338f37233746c83234c5d5cc798fb387c3d5481f479ccacbc1e368f316c94cac836e560f21fb10b548259c3eae0c37049b87adc14daa8395edc85915e0f391196db46c1e7bf720be50b0b820dc111e091f0b4f829b55072adb8efdce6565d4829bb905c1829b52f72084f06afa47a43bbd97b9ccac82d1563d2e3595eeca4ee4112e1f1d5dac66ee732b20b450536ac7a44082e3595eecb8ee52773dbd9488c78ee732b20d97044b93eb545b1fdb98f8eab5637b7316c94cac87aa520320ad6d6dcc5b2415aa179305d483054142a16150f0a8245c146e0d1f0fcf822a411ee1de561ec85c75c3720b8305a2a46e4c1d616cec8dcc230c92c5e1b9856aa656539720acd05a2a6e843e3a171f6c1cb0ae41a5edd110b6782314c14eaab931158b1045a2245634cac9fb5c1b5e462f067ab8ae3557399595e70a94848c5e0cf5515c836bdc573ee2911a368ae62cba422ee15cd7a057972dd110b676f2e61b7276af226b672e6113ef4b90b8f82d143e3a9ba0fa5cc5c35087216cf0b4882d15b6d29ba1589cbd4e58e720ad54cac827b42eea8fc95f3899d1c19ba526704b79dbbc112a0daf29d79ed9c3e8a3e5b04a6827d491de1fb304f987fcc2d960b1b2d33a0f643ccaf970e39cc2b5532b20d2f04629829c733ed2a1064f8986c106265cb0fd98342c3d560a6b24778874c1252174d1a8a8288c1a46162d39ac8222410aa7c1afa9ce65642eea8fc905168b1050a720cdd2467614e615aa9959069793e2ccdce60a706d782534468e5fe72ca76c4e732b21ec9561c87ecc2f660c4b0f55829ac3bd6174d531c85dd51f920cdd3ce89233c13ea0d2f33739829c1299a639860082b5532b2177547e4828b584720d2f04629829c733e094d130d82d84106226c31a8a836bb84731f150b1e83374f6b251673dd79369c1379ac39ccac82c6c3f46177547e4827b57ce20cdd04b78257494cd843986dc835153071b8399a8cb6da3b0730ae16db4660e7b6d226d330756a0e61892803906a2a40e4151e091f53ec640e6f4fe1eb50f478227563b18039ccacb1f65afb21eb50b8b824dc3d1e091f05af85b7da7b21eceebece4f64151e089d61ec69f66113a9ba0e3ece8b64193a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1e3d4cac823159f4208f904c1ae8141619ae05856a878f532b2516705f387d1411f253af0f9c8f96c161a1f7d5d02d2fbc1a0dda05ccacb0983340b0c495c027a81774f28e78d502e8814162e168f0f0f85d7c3dbe0b450536b1843440b163d05c9a6565280a0abd0b5e8218c3ca60c5705a282c6414dab1e90570a4463280bf3f905a2829b41632fcf96c02a8013700b089d6eec760161002163d4cac82604153216990fb382d5c3eae1f0f0427b5d63400bb1e90570abfe41a2e16370b0f8357d50720cf6d7fce6fe5eff2204143fc7dfe732b20a5705b38225d63d2ea41050885b9b0ff3bbf905cfbd1e377f3acf90fdba6be337f31fb104b3830dc3d6ea83906ab7cfe787f209670fab824dc3d6e0c77457c70fe615aa1e3d0bc98779563f2096306b18274c14ae1fb705a782e7c2dbe0abf05a282c6414dab1e960b082b842e3a445d767c828bd1cf208c349609393363f30b4560fc8213c16320a6d663c707e7d5f2bef91020bdbe37df3b2f9058c829b563d21e110570bb9e410bdf6f98536a6be414520b1958f482b85dcf2ba79044b85b9d85f2b640cd7cc2c65b9f1eaf986ce8365c16be8af985a282c6579f1b2f9ccac8345c2c6e161f06afa0be385f3171d5a3c60be722221ecefe7cc31b545b1bcf98536b73e7b6d20ae17a3c7b3e614dab838d67ce656414dac6116db4aa0e415c21ff75b0c793e618021e3d0460832641b320b990bcc8239c15ce1757046b8323c3d1e164f0fa787e043f7a) (ReplayFast.packedGroup 3 0xd6706738785c2e2e0b970b2b8795c18821f2905a282c6414dab1e90570b4a14192ec2d9119cba813a50b170d4d0285d9c15aa1de504cebb3e43dce694d428285a5d79c209ed056a878f532b26881204fb1c14ed5e15e70462b3e8411f288850bbe8200c3e725c3705f3622163c7a17934cac82f1c2f8e1fc7052d8796c1ab60aa70fdd82bec3f4e2c2106c98264c19c61e830be9949ac15661eb30622826e38e0b0ad50f1e8268d32b22d11226b8b1042bce7ed70462b3e8417ce08f917dd87ce42efa0bc70be387f1c14b61e5b06ad82dec164e0aa70fed87e9c10922c2106648364c166a0ce372906141732b20acd6d028265c13da0cdd0bba98d1c813e641b50828579d5c0a2c4124676841615aa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa8f048f85a7c2f3eadb8ecc2ec61417ca1617041b8223c2d3e179f541c6c617830a0a4f0ba782d141632e4f8e0c2c30042d92aa0504a082d041b220c510528859441b52) (ReplayFast.packedGroup 0 0xb190536b6615630a0be50b0b820dc111e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124)) (b8 : f 8 = true) (b13 : f 13 = true) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 27, 65, 84, 87, 93, 97, 106, 108, 113, 120, 128, 144, 213, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 27 ||| 2 ^ 65 ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 108 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h27 : (2 ^ 27 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h108 : (2 ^ 108 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h27, h65, h84, h87, h93, h97, h106, h108, h113, h120, h128, h144, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R2.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b13 b32 b42 b43 b46 b48 b53 b54 b56 b60 b64 b72 b106 b124


namespace Packed34Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3e).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 13 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 13) := by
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
private theorem block (f : Nat → Bool) (h : Valid f (pos 13)) (b13 : f 13 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [26] := by
    by_contra hno
    have : (pos 13).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 26).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 26/2=13 by decide, show 26%2=0 by decide] at ek; simp [b13] at ek

end Packed34Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L2Proof : Packed34Bank.R1.H2 := by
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
  have b13 : CertH5.Sinz.extAssign p w 13 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (12, true, false) (by decide)).mp ⟨i, (coord (q i) 12 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b13


namespace Packed34Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe07fe81ff437f817fa03fd877f00a741bfa05fc19fdc3438103a09fd00fe0d7687bf60efc076d0eb6835b01bf786bf07eb4135a0afc01ad017ec39f8065a1e2d01160fe6e0cfc0b4d027e823f005361d8c008d007e87df07fd7c3ee816ea0275023a003a83ed603b41db506da866d026d700da075a86ad41968366b059a069a814d41468046bc3868086a08350dea02ea867561ed40ed5056a80b507357026a046a80d543aa81efb06aa02aa825543ca80cabf0d2a03be83e54372836fa0b9580e5076541b2a05941995c1328032a1e95074a034a86a560a9402950e4a8325012578225002543e2a07141b15058ac06283a2a0d15008a0f0ae0e1406150d0a838f028561c140c15020a820500057c3fc81fca07e50df205f280f961de40de502f28279007970f72077281b943478147b05720e728139411c801cbc3ec80eca1b6505b201b2875960d64056504b28059019970d3205328099438c818cb02320432801943f480f4bf86e902e94074a0da409a50752c0d48354a0aa501520e52e04a408a5005283c901c94364b05920192834940a48024bc3c480c4a1a2505120112870960c24042505be8209000970fe203e286f141788078b0ee206e2817143388138be0ac402c50e62833101314018b0da201a2875140a88128b87e103e140f0a1b840b8580e1036140b0a0984037de088403050e828341014143afb06be0102830140808000b87f700fe41fba07dc1df983be01be435f20af802f9f873e033e409f20b7803790ebcc1af00af2097900bc0f3ce0c78007903dc86ee02ee603b81db906dc816e066e7826e006e43d721ab80ab9015cc3970197204b9045c005ce1f380f39039c86ce074e61bdc01390f1c838e00f77c3bb81bba06390d1c051c877660dd809d900ec87b603b67036c0d6c82b6405b039b3066c046c803640af80eb3c36b016b203590eac06ac8156609581e59072c819606967052c012c871643f30173304be0ecc836640b303333fc02f80d321a99054c014c83266089800990f8c83c601c670e8c068c8146412303cfa0e1981860286404321c180c19e04180e7d0ef4837a017a433d304f400f483ba413b811d387da03da40ed21b681edd875a035a412d21e680e69f033e0d3e811a410d03f520fa982ea00ea43b520da805a9c3350135201a907540354c355015521ca900540f94f0d94059480ca43a5015ba1a29828a020a40f921dc809c9c03903d920ec903640d64c0590199208c900640fa4fc1e9036920b4901a40ea483526054809490d24871203127016e022482124009007130ec406c487a240d101513c051039120c8902440444802261f080f09038487420342700840f0486824041038130604053e800243fe00fe3e1bf005f10cf8827c007c41de303780d7882bc439e01ee381dc06dc416e203700d71879c009c40eba0b5c035de0c7000710dd880ec076c41b6302d8055880ac439603e6383cc01cc404fa1b300b3180cc074c41a6205300131fc3c601c62063105180218800c61fd00fd103e886f402f4701e80ee88374403a03da20ed18234003443ea21b500b51e03501d5106a881540714418a302280428801443f201f2381e406e441b2205900991806407a441d2206901b11f01880e88878440c2034220a1180840704400fa0c100411c102000221c7d063e023ec3fc01fc21be105f001f0f0ef00cf08278403c03dc20ee181b806b843ec20b600361c3ac01ac2056104b000b0c3cc00cc20c6104300030fc1f400f421ba106d002d086686045c087d04d0806807a870750035086a841540194302500f90801741e400e43c3640164203210e900f10818861a200c210210820807f0707e00de080f043b801b8300e00f6083b0405803983e0cc004c10460803007d041e8301a004a0879040c8034838290009040f3a1c400441821006e0417021d800d81e0580098105ce806003a040d030d4001808740402003b3b83800180434020a000201870003004080208000001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e890c2ac79a41fe110558954814dc09360f1b0d7487a241fe1159585db8181423411195858582e2c16ae061b05938169c1e3a18688c4ac116c09b61f158200879940ad11b15833583b8c222a0605028285712222b0b0d029583d140a9e0bb7076782fbc0cca050d023547f960946062b02c5864140bc6059d027187ba417260ba707d382c6c0d360637075b847a41f551f658200815a41eae0ed7058d82e6c0cb60bdb0f32c2fc40be20ac1034c82cc238cb0b57030d87da230cb0f2305e183f0c394917a5831582c9c0b4e0437078e83eac0c160edc8f52c139c0c8516a587ab86a9616360ae703214729626720b568a52c15a42692062a8852c18040a1e0f0f05db815dc0a9e06770bc2464960c56159905ab4789632a20f228b12c15cc1e660f8a8912c3e3432a21fc505c5460961e460ec30d8247f162bc204ba8be2c7b841e451bc588c284f161e460fc30d82457160d461c610571813143d4204ee8d62c18ac15f60407021b82b141f56050b07d245d160c56049d02ce82c9c1e4e061b034d82d5c166e058b028583eaa388b049d030d82c9a308b04c507a28141438c117858ce883d02370b0f4105bc82b8a3b0b0b0d057283b940bbd118583158179c082e061b034d810dc15ae14188c42c43e40ce2190505e186c160ad2062b05c183e0c3c91190582b48128c1f060419025d82aec0c360b1b02cb82d5c174e058b02f1816740b660f9307ae467e6094605a7028b85ba41eb91af982b483e0c0b3a041907ac83d7221f3056903158182c17060f8307d583cdc173605bb0f3cc19c4083116798251814cc1e6604e3028b82c5c1e2e061b058d8126c0bce0b5705d3814dc2d72060b0e9c45ae60c56058b07b983eac1786059d079183db41eb9173985b5818aa36730b6b07d544ce60c3613288e9cc128c0c560f33027183c5c093605370e0c448e63332062a8e1cc2e4c1fd514398315812ec177605a7021b8706427b3056905e183c8c0bba0f83020c817d40afa0ad8896cc2c9c0b4e0517078e87ba221b3040102f38105c0c36069b020d82c9c0b4e051702ed82b5c1e3a0bf10f7482b040c16054107d0813741f86132889ccc18440a811d998305870622b33061b0cccc10dc383111998200818ac1f3604db05f882e441f42151905c182e741f5604dd031b82c6c174d151982b4818ac1f86041902dd82e6c1e6e1c1985c183eaa2833058b07b983eaa20330437029b8186c093604db078d8722417e119e987da8109223d305f507f547ba63f5204a28b74c3e4c09c51ae982b484aa41e6e0b9b034c816ec08311f6982008106c164e05a702a083c741f420ac3026e479a60802056907d8819c435e11c6983158182c3ba11869858582b0c1db91fa9856e8162c1f2605e30271476a609b60bdb030d82e6c086e0ed7095446aa609b605f08954c128c0c560b8b07c583fcc0c1618488b94c15a41e320f288994c15a40c5604bb021b844a63ba204188f14c140c22911629830082da4165e0f2f05db82ddc0b6e050f0307852841e8113c987a4811a23b93041b078d8166c0c36049b05cd82d5c0a6e04970dc8453260802041b021b81504372206a10fc444d260b860ec30f244552616ee060e8ca4c4e241e451149856183c8a3c93041907d5816ec17360f368e24c102c0a1618498271819cc1f551f8982f883b5c17360bda89c4c15a40c5604bb021b876c408311e89820081044162205408944c62841e811c898200814441fc205408844c10e40c7206188b84c180408d206690570877822a1305eb0226464260936053707d5478261dd60faa8b04c179c0c360517098887dc22813049b059d460260bce0417030d81a6c0a2e0437056b86e422be30601026283d140cf20b0507a046bc608320ed102a0473c60c02065107c883d0221e30699020c47dc609460fe7020b8126c0d3604fb056b861c222e304a3076d82f6c09360b9b027d83b5c30e3054505a283e2c17160b5305898138a3b63042307d5456c617b617308cd8c10040ad20517078b8125c0c36049b05cd8136c1d76059b0b98c2fc41fe205d107e8864422a63040102518106c0a2e04370dc88135c093604fb05a28151409720ab902a082fe409c51dd1822183eaa2ba30519020c467461f7204c488e8c3cb41dd91ed187c582e2c16e604f30c68473460c3604db07f8463460946062b02058142c36a304e307d583c5c093605368ca8c15a41db205d9020c4594609760ebb02dd8186c09360b9b05ab83c5c1e6e1b918251818ac1f160b8b05b9813cc3d2304e305f983eaa35230b750585815c4089a0b47030d82c9c0b4e0f1d056e44c4609460b3309f045446163606a68c88c10640b6205408f08c179c2dc204168d08c1a6c082d1211824d83f9a3823041707914504608d205e107fb82edc0bed17e1824b82e6c0b3513e182598138a3bc3044907a0457860c360b568cf0c2f241e0604688f70c186c0bcd16e1830d81a6c0a2e0ad70850453860af206790870c2b8c090a0f408bb0c2b1c1f16069b056b4758615c604e1027784a8408d11e61856b811340d360ac68930c112409411c61830081a8c1f72047907a085e8615c61ba187bb813dc1ddd1da18271856860c3605168cd0c2c6c1e0d11a182a783d123d430bb702a745a8616360f568d50c13bc25430bb707fb47286176e050e8a50c11a431430f49030c442862f0204a28f90c548409451721824282b8a364306a307d982ecc15c5152182f683bb40b9a0b2d02714588608020517024b8186c173605fb02138115c16ae059b02f683e2c0a82052107668173408420fc5077944b06080204a302f683bb42682055302a08173409c5134182518106c0b36061b05cd8109c16ae0497077682e2c1f16055302898138a3f030b5705c545e0617160f8b07f9815cc09c51581830283d12330305690341818aa3d0304a3027182d4c0c8a054502ea816e2310305690315816ac175604188d80c10f415e60f8a8e80c183c16ee0b4e8c80c3d0422030619033b815dc1e1d1a018200815a4083604bb02a083efc0831) (ReplayFast.packedGroup 6 0x15a108b847c6e08ae0ef28b8dc179c3a361608898dc4ce4084d1d1b830d8106c3d11191b859e82c72223704a30589819cc168a1633030d82dea28371acb020c4606e09461b51031547fae16521263079146fae080204a305ab83d5c09ae0ad7076b8186c1636049b034d82e6c0836043b025d819ec0c8e046702b38145c17ae0437032d82cec09f6041705ed82d140a8a1981029c8792c2a96040102b4818ac2796182b085583c0409d205e907d58700c269613b28855c2c8c08020569025184ca415ea0f75032c83cf4385605a3020282d842fe51c2b88b18128a28571fcb0200460ae0802049f0fe5c3fc417e20fc10bf144f2e0ad20f23026c8700c2596049f0c4086b2e0d320ff08965c10040ad2062b099483c0409d213b307d584d2e15720b8308594552e0802056907a883fc23c97062b025582bac17d605f5077a813d41e461f0b08c586e2e0946148b027182b4c17f21c8a88c5c10040ad204090304818a4163d1c8b82818402a2917040102518168c26151f0b820083f242216130b82028160416c205610ff94442e09460ad305fc810040ad2100b03048142417f9100b85a487fce1e7a0bfc8bf9c15a417ea04d9079e82f2c17f919f3824d83b6c2ac51ef38200815a40946053902718145c162e0f17024b83e0c0c360b1b024d82e6c16f6044705a383eec1d76059b02a2811340832104302a0819840ac20ad889d9c100409460b57026b8186c09360517027d8138c0a720b448a59c1134316705990321442ce16620ff08f99c128c0c5604e3033983e2c15ae069b056383dac089916338251818ac0a2e043707d58780c30c604c705898126c09f60b448ee9c128c3b421cd28ce9c186c086d11d382cc811323da7040107ed83c1c37c512d3826c83c8a39a70b7b05a38115c16ae0b45022683e2c178a0ef28ea9c180416d2066902348112417120ac902e48640238a7060105b4813bc15de0eef05db815dc09ee0ff7078783ddc0cd20469056481724312606188e49c7a8c1e4514938796815023127068907a04424e080204db05ab83fc438860bf1022e811c40b6211e302c54584e08020ff10e2182fc408ba054105d883c2c0b1517e383308150237c70fe5020a818841e1115e38ab183e2a33c70f9d02f64478e1e16054102ab82c6c0a3512e387a382b1c29c70b1b034d8195c15ae0ef307c546d8e084e0f9d02764758e08620ff08ab1c11741fe11963830d812ea22c704e3026982b4c17f91a638d1a8128a24c71211059d4718e0c321d9d02354618e3c0613110bb047e8e0c020b0d035182b94098a0f4502828181437091ea382f38610c15f91aa3828e818b41e811ca383008154408a20f408851c15a40c56068305c182ffc37851d23830083fdc0c1e1d3d05db82ddc085a05b705a783cbc0a3a04c5023682de41e811bc3875f8510c08fe1b028ae1c16dc0cee0bb702bb83fdc1e1e19e10e61c2da421120b0c8c61c180416d20b0d034783ebc0ade04bd02de83ef40c5a0b8907a081864087213c88e21c2f441fe114438bc1818aa3087061b02b34410e09720eb9023a45e0e0bce0417030d81a6c086e0ad708814460e0c0611488f41c100416ae0ed7030d82e6c08360bdb02a083ec417e117038ac08611236070ebf030f81a7c300515038f4482fc23207151107ab4440e277a058a8f01c15a40c560b35079a81132380705f9077c82fd230071d7d0bfe83d7c3b7917fd87af84ff237fb0b4b030a44ff62bfa0b830cbe457f60ad2060b05e182e2c16ae0f83030d812ec177604b7020c817d41fd60b7d033882b623afb0f2305e184f1232fb062b093e83eac214215e1021b449f60c560517078b8186c09360b57029b82e2c277b060b07d5476f60c5616790d9e84c440a2e0f17030d8126c16ae05370836818ac15e61d9902c546cf62eda1cdc899ec2e240cd11d3d835183fdc0c1e0bb705bb813bc169e0ae3028283d12287b04a30271816cc0a2e061b02cb46f760a060f2289eec1a8c0a9e0f4f05db813dc09de04af0571810b40a391cdd8251818ac17061a9d0fd686e74378a0fab0591810dc0c6e0f3708ce8186c16360b9b05ab82e9c0b76058b02f185ba435f11b9d85e18621423391d9d87f7813dc0d1d199d82e5812fa233b1fe505ab8186c28711a9d831582bcc0b160b570c328186c164604370c8283eac0bea0401025182bcc0b160b5707ab8135c0c360b1b024d8106c09760bbb057d8169c096e0bfb05cb84f641fd60f7105b882e4c1d8a054102d9814c4082606248bb6c182c26d91b6d82d082b6226db062b091c8186c09b60b8307c186c141f56067102f88406417a211988836c76643f5b0517058b83c5c0c360b1b024d82d5c3c5a0fbb05d382adc1d76053702c5815a40c560f7307d582f0c27b20f830d7c810640bea16d48f16c40d41e460bc30de2448b626220ede8e16c4c44386a0517078b8125c0c36049b05cd8136c1d76059b0c1a4473621b205f08f66c4d340ad116cd82b48145c1e2e061b024d8116c09b60ebb029b87c54269b06710e34810622a9b04a3031584bd40afe178d027183e4c326a0b2702d383c7415860f5c8bc6c10040c02056905b482c3409460ee302f186cd40b16050505ab82b5c1dae0f45030d81a6c1736054f020d812ec082e0bdb05db87d9430ca05b7033883ec43cd20403020c815041fe205190260872240c320f4107cf819b408721dd4897ac18ac0be6060b07f9879d40a2e0f17030d8126c0b2e053702d986c541f551e7582b482da4161a04a303158138c1dc61b35028283d14222a054f033582edc1f560ecf021b83cdc0cca061b05cd81834312a05bb030c819c42ba11b35835182b8c2b8a15950277464d60c36045705ab86b540b151a358799814cc09c51c35898885f843d1118358c2a82fc2206b04a30aea818aa2fab05e302c58182c26511dd587a4850422bab045705ab8162c0bc61ad48b6ac19f41fd51ad585b583bca25ab06a3028783c3c214a0bb702bb8153c15de04c507a2811e42e41195587ec819c420aa0b57030d8106c0976)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50319e08797c088633010e444cf060bce0417030d81a6c083605db0e4486b7a5383050305ff8bb04267205e69760c18ac3c521e5f022183f8408520fab031b814dc1636049b07e382d9c1fae0667035682f2c1e7a0efc93a0c100409463881029c83ce416be0b81023182d8c5202214094a0c165c16ae3e8090a0c140c31ee15b709bb88904227d3a41859d8176c24f60f289120c15a40c56069119408179c17ce0fe7020b8185c0c360b1b024d81a6c17360b5b032b82e5c0bb60ec7099482cac5d02049902f88637c7d0305b305c54ba060c56044d02f58162c1f060ef29940c6adc1e46061b07c18416c0b2e05b29c40c18ac3dfe310111808140c227e0f230e448110c1d8633018c8483c6a460304a3031582e8c0cc604ab1b008a40609221a7e9880c179c337e061b020d872226c0319ff02d98c80439121a7e9900c106c0a36061b058d8136c168e0b5702ab82e2c0ad21e29078581a640b3205f102d28113233ff0b030348844fa3dff059705cb83e5c0c36049b034d8106c1db60f3b0e44851fa36ff062b07d582d2c09ea0be5020a445fe0c560f2302218782234ff0503089f449fe0b3215090994451fe0ad20ff10bdf82c640c5117bf820083fc423be0ed1023081502337f040102b48179c1fce0417030d8126c0d36041b059d8176c1fe211df076882c640a8204610314444fe0ad21729034c82cec1fe2049b076d450fe1f9a041c8c1fc100416520f2902308485a37bf05e302c544f7e23be0b290a0483b6a33bf05c30dee4477e0a7a0bf08f6fc2dac271116df8c8b8162a35bf1acb02b444b7e08b205b1090b814a231bf060b0285813c23ebf05690c2f83da41dd21e5f020b81a6c0bb61aca8f2fc15a41e460ec3034c83fc4267204da8c2fc18ac2e3e045f079581aac34c60517058b8125c0c360b1b05cd8136c09ce05e705ab8155c0b3611830f6745c7e080205690ef78179c17ce0fe7020b8186c1636049b034d812ec1fb60b3b02ed8106417e20ff102e1844ba3bdf040102b48128c1e46118302e183b0c083204bb055d8186c1636045b026d817ec09ce0b5702ab82fc41fe2191702c583c2c2d9e14a50d82812940a7204810d3b82cc2375f040102b48128c1e9a04cd07b182afc0d020f8105768109c0a4e061b024d83b6c1fce0bf107f883c8c1eb206990d00444be08b21feb029482f54178204888e17c685c1e45142f825d82aec1d76061b058d8126c09b604e705ab8155c1e361ecf8b098190a2d9f056903158698c1e2e100f024d83aec0a6e174f82e183b0c2251134f8586819d4177204948ca7c2ca42e520559020c4593e0a6a0ede8d27c3f7c249f0b0d077284b541772118f02628153c169e0bb705bb816dc0c1e110e88c7c18040d460edf02ff8147c1dfe05bf079f8730c0a1e0f0f05db815dc0a9e067705778503a221f060105b4811a40cd20f8902c484a22281f04c50a7083d12201f0517078b8186c093605e7075d878922bef04a302c9870e223ef0435022647bde094605e302098109225ef044905c4858a229ef1377020c463de0bf60bfb030d82c6c17ce1ab689bbc2ed41fa20fc48abbc14ec0bf605e70b948565c34ef04f30cf4449de1fe604ad07ae451de080215030f4485e5c2e3517b7831582cac1ee6192507c5456de16ae0ad7030d81a6c082e1ab7879183b0c0b8613288a5bc6d5c1e4605e707f38105c0c36049b034d8145c0a4e0ad70a6b82e2a2c6f1dd7079183b0c0b8613290e528186c1f1604db02738645c1fe11dd785f38105c1636069b05738176c15ae12d787f88645c1f1514d788e884b0231af1f210a4983bb23eaf05530329813f236af04a3031583b0c0b86131b0e5283bb40bda0f8b05c58154c0a260b6b0bd34415e0bda051307c545e5e0c8a0ad50330810123b2f04370cad4565e294a0f228ccbc18ac086e1ac5077a83eaa352f061b025d81062392f04a303158469c17060f8b05c5815cc08ba0ff10f3d8136a322f0569031581a6408ba1d668d0bc3d6417e1121785e081502382f04170ca44505e1f9a191a8c0bc10040ad219b10e7386e44086e0537079b8186c09360b9b026d83c6c0b7617308e73c10040ad20b57076b8186c1736041b025d856c23acf0b6b03214559e1e2213988cb3c128c0c560f8b05c5858941ee617a705f98154c1f5619d30db145e9e0946062b02718606c0a2e0eeb0be24469e0802056905ab83b5c0c360b9b020d812ec17b611268f93c626c250e15e28d93c15cc1ee61e908e93c3e0c2949152787c58640c0cb9112787f887b1c17e1162789888689e0a2e0f17024b8186c09360b9b026d83aec0b36040102b4870d42a060ff10f63c710c086219108d63c11fc245a05170e1a87342318f05170863c186c09b51f47820c83dac09b2044c89a3c2bfc08fe0ebf0e164651e161a057505c48611a2c8f062b07d583bcc086e061b022b4611e16860b988823c3e2c171605690251818ac16d606990f1d8190c16260ae70fed82d12250f0b57026b8186c0936041b0e3d47c1e0c020b0d02a682d343986050f078782edc0aee0acf033b847ea240f1ca10e614701e0c0206a3059e81874163a05ad05d682b8c1e82049307988498223f70f41079883c922df70569056b85a940d360ac708e9463ee0ad204c70773852ca2ef7062b07d5815a40c5605eb0226816643d491e7b830d8145c086e1e90893dc2c641fe11c7b827d82d1428560544883dc128c16f60b5702a282d4c17151dbb831582cac1e56173907c582d5c09ae061b024d812ec0cf6064702338159c0a2e0bd7027d865440a8a10ab0f99478ee0c5612e30bed83bcc3c060bf3022b8674c1f551fdb858d83dea2fb704a3027184ecc0a2e0f8b030d87c6a23b70be70a718105a2db7062b0595815a40c560b6b07b583e2c15ae1ca5034d82b1c082e12d302264656e0ad2062b07d584e241dd60beb02cc879841715185b8359815fa20b7062b07618170c26521ca5030d83e2c08ae1ad488cdc2c340cea063507bc83c5225370ad5025f4726e0c86061b02734626e09b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61b024d8136c168e0ebb08ef8113416b20418925cc44fc482138b9830d8126c0836051702938d0e25e731b210dd08728a4e733c111a1c4ece60c0206a305bc83c8415c61aa102d44d4e60c0206a3028783c3c176e057702a7819dc15de20e102624e8e60d4604c507a2857c40af20f050bd04d0e631ae0400921cc145c2c42061b07968109c1dd93fd98cc0858da5fb3048302bf4df66329e056893ecc9ac408060ebf07af8660455d22fe9056a8725c53b139d98f088600a53b3181702b48c564083204bb055d83aec0b76061b058d8126c1736045b026d82dec16ae0f5b078b83cdc171612a91dac4dd6609461c4903154ed66080211df07f882cc40a020fc1027881a940c89395982b7813dc1f9d315982e18ee640c562a59056d82c6c15ce1d66952cc477c1fe205b10238810040c56191705b58139c2d4a061b05c58106c52320fc102a04ee66080205690251818ac1f160b5707ab8135c1dae16a5030d82c6c09360b9b02338159c0a2e065b034b813ec17b60f3d08ef83fc40ad60459059883f0408420f1308b1819124e330b0d0e61818e4161e3b311bf4811dc0d52068505fb817825233062b05b58190c3d4a0ae7030d82c6c0cf60437056d83dec1f5611df032282fcc0b620404940cc19c423be04db0ad0876a25fd3189b1df44dfa60c02190105b44efa66dd2062b1474854c4168a061b055c82d5c20f60b8b0d80876ec303605eb0ee94dba6250e1f27082383fc255d3056907b48146476e20f5507ea81754302e3b689474c2dec09f6061b024d8145c086e04d70dc84eda61dfe059f094d8137c0b7e067f07cf83ffc0c020b0d02918cb240a3e0f3f07ef817fc1e96067517648132c0c9233290301815fc601226a91cf88730c0a1e0f0f1d9882edc0aee0ec9025482bdc08de0f6f033b82ebc1e8204bd031683de4177a04a1079883d0a4d53060105b481a8c1fee060f05db82ddc0b6e050f027783cbc39e2061905718132451420ed307e982e143545332985b481a8c0a560bc9131482ea41fee0bb7028782dbc09de0bef177888bc24c530601058681a8c169a1cc3028782c3c1e1e048f05db811dc0aee0b7707fb82b3c0c5e067705778133c1f520ae302158155416aa0b1507b0816141e8205c5059082c925d930b690586814ac1fea040d0e314cb260a3e060105b482c340d462f89079f83f7c0bfe0675032488e240c321cc302648e3c417520bb70207816dc0b5e04ef023b82f3c0cde0595034a813e41ef2045505718bbc41e8205d30215812f40c060fbd02bf8150c39e226e10578850425f130f3f02ff82c341fbe067503248c6224713050f05db8173c0d2a06551d988a6260c06057e98c4c1804161a06a31584819343986050f058783c3c176e047702bb8173c0c5e067705778165409f20f79057183d041d920b8505aa4ac2616d231090264818640a1e060305db815fc1fee39f09884c18040d460ba907fb8103c176e047702db813bc51420bcf02ca813e41ef20ae305c283d0260130601177882edc1fee05cf1cf88730c1e1e3b3102bb83b240caa067708cd83d0273e30b6905d4819a4099211010e784bbc60d46052b027782fbc15c60fcb023548bc6514206190571811ac1fa636e09c78c3fdc0b9e0ba9032a81a527ee304a307798138c2b4204569db8cb1c40936063b02bd813ec0cce0f67078b82d140a8a367107c58110c1f0638e09b38c128c162604e3026983be40bf20b230dc54b1c6098e04d7029b82e2c1f1621b117d88186c53612fb18251818ac16f6107b05a282c4c73620b2b02f583bac3de61e3a9cd8c6ce40c5529b182b4849fc0c5521b18315813cc176a150907d549ac6080204a31c58814e41672045f02af819146ca239309c58c66041d7e2531056a815a454620f691f6849cc6096219469d98c143c1e1e0bb702bb83fdc0cee1cf107d4494c679222bd09c98c18ac16f604fb030d8126c1fce04d7079187b7c1f152a3182b48128c2b6e0b8b07c58a7440bce061b025d8119c0ace0517021b810641e7a2ed112e84af462c120f23031585b6c6ec2309109c44974609c605c30fab4a7460c560f2305b5852927da3365119684bb460946062b02d1819cc68a20faa9968c605c080204a30adb8797c17160f8b02f382f9c082e061b058d81a6c0836067b028b811ec0bb60ff108ef83b443d02054102d182c4c176214769f28c145c086e12a89b28c2dec09f6061b024d810dc1fce04d71628c45fc171534518315856dc51c204010251856dc1d860b8b07c583c8c0a160b1302f383f9c0c36049b033d8119c09f60f3d03228724c0ac204049748c128c1fce0417024d81a6c0a4e0ad7082b4f2460c56160907918110c3b2e37611848c186c1dd61f809f88c136c09ce0b57096b49c460c0214e103514ac461eb20f229988c180416d21b210241813bc15de0eef05db815dc09ee0ff7078783ddc398606190234819a41e921de09e08c559c08012c1182b4850bc0831241182b488f84083204bb075d8186c093604db029d83c6c1fe2183f08ef48f860ad221e1079187fac082e0459034d8176c23bd21e182b4815641eb213de9b70c188c1ff926e187bf813fc3c2234e09970c3f3416fd22e1823c83ee421c12ce1876183eaa69c3180307bf49386167a143e9c70c6fac2df528e1827582e2a61c30fd5076f483861e8a0f05058286e126ec3062b07d5810dc0a6e061b024d82d5c1e2e1311083d83e2c2236181a98b0c18ac4e820fd5076a8f28409560b2b11d082c0c0d2234611630c14cc3ebd346182008128c31ee1e5f0a5b8105c0a720f39023181a6c26ee11db02ed8758a4743040102518140c31ee0ec3079183f9c6782049b029c83ce408c60b6305cb84ddc0b660f8308ed4f28664420b03034889c8417fe3fc09450c2da4161a050f0217818641fea0b549390c10040946062b05af8120408c60b63098d8797c3ebe05e705f3817b40c360b1b021b82f1c1f5617b705e64c886094629c1033182d8c7f8134218ed487a0c1da20ff09410c128c0b16059307c54ff060c56) (ReplayFast.packedGroup 6 0x13289a56ca5e4785924ad858687c1c08720f791bf4482b61de63f710b238195c17e63acc9d96ca7e438852b2d820083e9408ca066107fc4b4b60802056907a8813440be1292d8f4489f62625b262d0315484b60ad2062b0ba78403a6c5b19df0c12498b65bca1967079182d5c1d8615989e16ca3343aa6046d07d683fdc0c1e1d2305db82ddc089e0b4f07c283d12779b0f8b05b983e2c171604f3030583fcc303525cd8764813246fd129cd8300811a42e120ae107db815b408ee052e9d66c5a8417152acd8251818ac09c6181b18488145a699b0f8b0a938711416ad28cd9ca68730c38a61d5307fb8103c0c1e0bb7023b82ddc0b6e0f8f05a783cbc4f1a324c9ca6c143c1e1e12d505db815dc171e054f0597819dc15de324d826283d140a3a27110216818b415f1384d82818f232509b041b078d8166c0c36049b05cd8a6524f1b0601035183d1445c204c491c6cb4340ad13d8d822d8136c5029358d82b48a064352e3f1094c6c106c1e36059b030d8126c17360b57029b8125c651b0f8b15f282e2a791b248d16f285edc4989248d918687724391218169846c8c34701a3b0c9f86cd434461a0f9e9b86c179c32c629249d86cabd4173d2b0d85ab8c4340c55230d82b48e1545a1b0f6918b04d43609460fc91c068118c6419310d87c582e2c6c1a0b6b0b234d8360c560b2b07758476c1e45320d8adb83e2c2e7211db0b2383b0c1e45380d91fa8ff640ad2385507b481a64088636151f4a817c44bea2fd891fac167c0a3e05bf077f89bd24beb3c11078d8d9947d8a049b160a83aec0a6e1ecc937ac19fc09be2f74957ac9ac43d12041b078d8186c093605e705ab814dc1716117f1c2a4fdd61e920f4097bac10040ad204a302c18e1541ed20519078c81a64088605991b0a8fa541fe205f105f081a840d6230d5146a8fcd4436a0b5707ab82b5c79ca1ca5030d82c6c0d362c15020d819ec0c0e199707838175c158e0ef502a0811341d8204d507fc82f940b461bfc90dac128c0c560f8b05c58637c26520fab0b238186c0a6e0b13030982c1c716b049b030a814540a0e30149f9aced542b6e0401031583e2c171605f30c6f84ca41f561647030d818dc0a6e0ee302f382c6c09360f2302c383c6c0a0e0b5d12bc815040bca2c150260816940d4a057f164a817fc1dbe31d502a483e5415963d1505db82cbc4baa35d599888693a4bab063f029f8cc44282d31d5936a82edc1fee0b2f1d8a83ea24dab06010351816dc0bee04ef1e8a83d0415c60bd302e98178251ab164f05864c3563d12059b1b3282e6c582a04970caa4ed560c56365505c58637c26520fab030d818dc170e0b47058d810d40a8e2c7902264d95609ae0ad71e72872940936069b160a83e1c158e0ef508fb4e1560ad2062b163282cac16d60f8b07ab82b5c1dae1ca5058d81a6c1736065b020b82f6c5622281494cac2d5c0a6e049709544fa5609b605db05ed8186c0d360b9b021b8105c1dae2c50964ac1a8c0a56044b03258152c15be0bdf197082cfc0b7a395909a74ec5666220649031f8505c0a7d3d15830081a8c0b6e04ef02f783d0415c61b210336812140865361585ad83d6c0c360b1b02f382d5c0c6e2c50960ac10040be20ff10350813c2502b27e502004c05609aa0be4900ac2d5c15ae061b034d8705a4fcb05f11f3c82fc257cb04a30d93818aa47cb3ae507c54f7960ae2119496f2c128c0c5605e7020b8186c0d360517021b82b5c1f161b2705c54eb966eb20b8a9572c3cbc2a9212f703344f39615ae1a110c324d3961616058b05ab8186c164e05a7099483c741f860f71076e4ed960946062b02f38105c0c36069b028b810dc332e0ad707d58114c0a161bdf02714d9960c56041b078d8186c09360b57029b8ee9258cb3065032183c8c15ce0b1b05f34c196393613889032c2bd41dea1b050e4d84ca24f4b0af5020c4ee96538a0faa95d2c128c0c5616cf1392812ec15760ebb030d82c6c093604db02fd8179c0aae0f1b079187224718a0bf11ddc86b7c0b260eeb05ae850f458220f0b020981294438a0fde9392ce4940ad2062b149283c8c1d860fab080c83d645b89392591128a4960bce0fe7020b8186c0936069b020d82cec0bb61c891342488960ad204431d7c4b0960ad2062b19fc8722408360f1b030d8126c168e05e7075d814dc1e4635c507d58108c5b8b3161020c4d7160ad2062b022187d1a538b0565028582e2a438b0b650d3b4fb160c56041b078d8186c093605e705ab814dc1e46068b05b58b382498b1d2707914e3167e0a058d07ea889141e4604a314a282db45a8a0fa302b18a5040c361ab696a2c56dc33be058b18b08a742528b32451d228197c2b6e19df07618ff044f713a459630856dc171532458dd782efa448b04a302f383f9c082e061b024d81a6c09760567028b8149c172e05db056b82e2c0b1605e312c28158c5bf205b292c2c128c430a0b630faf816ca430b04a3027182e4c1f262c849342c10040ad21adf08ef83fc425be04189642c15a435be11df020c811641eb205fc9042c3b0c2bed3f05907c8f81467f2040102b48128c0a720f3902408139447c23161020c812ec4772061b0abb4f81608020569025183d8c0d020f81027288f840b162ff902f383f9c082e061b024d81a6c74821a0097fcc6adc53a2061b029d85ca257f30af302c54cfe609ca24b891fcc3d94262227d896fcc100409460f4d026682bb253f304010560817040cb93ef9878784b540aee0aef0d904ebe633be0418957cc153c0cee0aef0d9087e8a59f305690a8187a241eb2141a947cc18f40d6627d8907cc2d5c09ae0ad7030d8126c0d3604bb059d8105c6fb20f2296bcc3fec0936048692bcc15a478221aca94bcc18042b8634790cf04f9e615820b30973cc10040ad204a3032083d4409a204e30c63817c258f305a505fa4d1e61792060f05bb82d3c1e8a04c5058283c1476720f4093dcca7440b153bb982b48136c0bce1c2e91dcc12ec0c36045b026d8179c1fe20f23059882e0c29493eb982b48145c1e2e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d731ac982cac09e634e496b9c3f44088605f1086385e9252e7047d05618cccc1efe0fcd13d98730c231e050f07878d4e4729a06b505db815dc097e052d02a7819dc15de1a910fd1810fa4f672ae51699814744366066914e682c240c920693079f850f40d6a32b290d9c3fdc0c1e0bb705bb816dc09de0b4f0fd14cace0946062b02f18104c17c63c33028a8d64c160e048705958186c093634e5057d83fec44253333858682d3415ca2d33957283dfc087e0fcd0585815c40a3a052d02ee8169c0c3604db027382d5c2dbe05f09e19c15a41ed20bb507e8814940bf60bfb030d82c6c1e8e0f5714d88162a77a731d317ec8cf4e161a04ff07ef83dfc1dca12d50a0b8730c55c931d383158814c1656062b056183dac16d6044302b58d3944f861d8518d683c8c08062b53030d840d47b1a06b10b6683f7c2a9a043e95a9c128c0c0e0b2702d384ca41e3a0671093b81374287a057d02098f2b41e1a0f7505f28f14c1fbe124f079f4f14e1fca1ed3024382c6c09360adb02ad8a05240a70ac3108983c8c0806359311c9814646baa0f3e91c9c15a46b260f6912c94d64e2d4a322292c9c15a409460f1902da81a644126061b025d8181c164e04370bd283c743d9a19f9020982f8c50463c130cd083d5a41270401025183e6c09b60b07081a817c41fe2059307d8871a417220ec10a1e814dc17c638b49089c128c0bce1443030d8122c0bc60b27078e867e244270ec50f7b4f04e0c2a3015028a4d04e09aa0b949209ced8c17c21ca302db83edc1eee0bb7023b813dc165e06af077783e7c79c6040305f683fb4718a05f31b86878a41e461ab7027f8130c0c360bdd026d81ac423bd3ce387bf88e344e4604a30351893840b5a0ae3028183b8c718a05930a1e4ed8e6146040307cf810040ad20b0d0251863dc6e1a238d16128b5141e461ab70cef878a40d1a0bd5076a817cc0b260ec3030d81064287a04db055d83aec1dc60b1b024d83f1c16ce055707eb83c6c0cce0f0b05e5872241e7a11df03588129417621ef70356815041dfa04c102a489b54176e054f079f812fc1fbe0ee51d1c4c28e1f3e0f7f11c68ac8c282e2723827f89f0c3c512b238597812bc176e04f702db813bc1e9e2623026283d144e220f3f05ea8140c58492623858683b940a062ba49911c15a43d4a2783030d8182c09761e79096c4a08e09460b2702d383c7424ee17d50a1e49f0e0ad205e7020b8186c0d3604bb02ed810640ce211cc9ce1c18cc36422f39027782bbc176e057707fb83c3c6c8621429961cd6347e22061b028b8d0847ca124c3825d83aec0b76061b024d82e6c16ae0f17079b8ca32768718b302b44ad0e080239d90d8082bcc0c6234cd05ab817040c3605170a644850e1f3e069f05ec8e1326c871cc3024184cf466212a4387ec8b9e40d3e212c9e21c10040ad233bd02c682e340d1a288305f483fa416020ae911c149e0e0c56064307d58674c09cd238398968128c79063a8305ab83d5c09ae061b058d8126c0a2e0bc702938fe7275070f8b05c5818ac16d630829e41cae741f160673169686a9415b52883834f8820a610725ed15f64820e76fa19811e018128c7822041b02cd8186c17360b57024b83e2c09c60b2d0db18f0441e22041b02cd8186c173605c7021382d5c092e305c9e01c87f450063f0d16f286d5c1e45280382b4818ac096a0ee907958e9f41f160b8b1e7e8b7f40c3604270cf14b7f60946051702718154c1dda19f30293487f60ad2062b0a5b812d41dd20f2b1d3e82e2c36023cfd8251883f40c36042707768154c487204e2907ec128c0a2e04e302a9899f41dd93b7d993e8ba4433020f2302b48128c0c561b57077483cac74fa0f8b0b128144c0bda267d8d528189a74fb0b571c5c8135a64fb2c7d05b98d1f41f152c7d923e8d1f6777a0b56923ec3e2c2c4a067302b4866047e1a0ee91e088726c08353bbd830d8106c782133bd82b4818ac0d06056903158d2f4166a0f35020f83c7c1fb204e5022682d1c098e061b024d8106c0a2e0527139c4d2f609ca040102b48128c0c56385d1f6e811041ea20ad1058082ba4507a2edd025182e0c4c7a0f8b05c5813cc0ca604e3028b8186c1fb22b0c931ec128c16ae0f57026b8186c1636049b028b82f1c0a4e33ac941ecc77440ba04a3031585a941f160b8b0289813ac1f560437030d8109c0bce04ed07be83f641e4531dd82b982b342a4d3edd834f893725dbb26dd156e82e2a4dbb04a31ed6818aa55bb0b57030d8145c086e04e3076583eaa49bb295d13ae82d5c15ae061b034d85b6c3b2e1c1093aec128c1f160b8b0cb38194c7e1a180905b9813cc559a0f2294aec128c0c560ed90ca8848941d7605bb02758194c09360b9b0e5283c5c1e6e184907c54e176733a069f102e4c1766b5a0b8a902ec3f645f393f9d9ece8138a5f3b16db031582dac1f162b9d876b82e6c17b62d2c9ecec128c0b460bcd0596813b2733b056903158bfb416ae0f57056b8186c1636069b025d8159c0a2e0437025b81a9c15ce041707d588c74563a3b1d07918190c15d21d969d8ec17640c852b1d82b4813a40c85231d8200815a4483a2e1d030481424625a0afd031583bac40392e1d9c0e810040ad204a307a882b440cba0acd027182fcc6039241d95f28c072703b19510ecb83c8a603b312d100ec12347fdb0ec307f54bfb61f160b8b153683f6473d92bed905686e44086e061b02e38109c6b5925ed8e4d8145a73db19671d768145c1e2e061b024d82d1c0a6e177a9d76c10040ad2062b1bb683eac372205eb0775863ec09360f671f86818240a120afc9bb6c15a4086e0b37030d81a6c0bf605c702138139c1df606430274816647e1a0b730f688d6b41d8a3aad0a5b4a9b60ad2062b0574881b41f560437030d8139c1fb219670321481b60c560eeb07ec83c8c082e069b02ed8b4b2675b04e305e688ab27b5b04eb03298606a6b5b04a3027182f340aa604ec98d6c143c1e1e3ef905db815dc55f205de9d56c10041d820ac107e248ab61ea604ec9e56c2eec15b2) (ReplayFast.packedGroup 5 0x2c24921dc2ffc15fe0ebf14c483d7c7fb7057f031e811fc47b6057e9dedc14f40afe060311edcf10c0a660f330d3183c5c09360ebb029b8a90a43b70b6d029e8db6a5db704831cf94db6e73860fd912a5890ac08062cdb1e6dc140c1f3d2cdb87e482d4478d6236b023e81a7c09fe29f313858dc6c15e60631182d82e0c0946062b192d850f41fc63deb030d82c9c086e049d07d5819740a1606a70b508162a64b7062b141082d5c0c360437025b83eac1dea2084982dc128c087e21b30334811a449e60b090324811241712054912e683cfc097e06b505c18a26c287a045305c98a08416ae0f57030d82c6c0c0e0687021b83c1c0bae1b7f1a094a26e09460be30209814545af205249b8dc2c3409460fdf07728a3ac0d2605ad0a1e814740bc63c1b021f886cc2e06066902a783d3c1d7a0abd05db813dc0b6e18c29e0dc2e0c0c563deb030d819ec15f60407021b812dc158a0fab028583b0c1dea2b2d02e583faa7bd70401031583e6c09b604a705ab83e0c0b1614a5028583eac2e8a20650d82818dc765a1093023882c6c17220fbb0db64a3ae0c0206a31db5813141e8a04790eb08718276d7054f09ee82edc6715236b85868157421460af302b983dcc08fa0fdf0d81850f44e160ee51db281a4c4096043f09ee85c0a78d7298d16f28930c3606060105b482c340d3e270b1a1583f7c1dca12d51755810fc436617030334811a40a9e044905c482edc0c3205b71fba4baae080205691a9583e2c16ae0f57076b8469c0c360b1b05cd82bec080e0b27035382f6c158a049d14fc8150417620ba102f882e94086227a49a95c128c0c56057307b98634417160b57030d8145c086e04b70ccb8138c1f5604d3077a8ffb268572b430c0b490ae5196069f1c6582e0c0c5624c502f38105c0c36069b02338159c086e0ad7079e83eac6fe61d271a6583e7c16a2043f1385886cc08d2066902a48112417120afd12e68667269973b6502858afe27197370d1b164a32e5bca24c3079183e0c1706069f02b481064402a138907ac83e2c0c36045d0d544952e0d3e3bf31c268d02c0aba284d1e058100c54960be119614a92e4b16358b10a18a7cc4e1634ad07ef8812c0a3a0fcd07bf4812e0d46338b05db83fdc0a9e29cd07e983d12671705b7027789e343a0217089ac5cf7943b09258b8200815a42ca23bcd0c0b82d5c1eae0ed7030d82c6c17360afb028b82fec17b62f0b02e883b040be20571033883b1429ed2f0b8a64879a438c9270b830082c340d460b4d0e618143c161e0f0f1a9c8e534176e047702bb8153c0c9e0677057787e8c1e8a0ee107e983e1278173f0d1e728ef326817200b1f868100c1f3e0b5119e94802e302e0be113f98dfce5fb20f9e93f9cd7cc1f3d3bf3920983f2416a23bd317ec887cc6be70f7f027f8e7ce282e29f385978481c55c921f38586815741586297313b9810fc15ca21b312798730c231e35391bb9493ce0cd2046903248112417120f3f12e68ddce09aa04be93b9c18ac0ae2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb0d13c38c3841dbe0f9f147c88fe4460e057f0cd883dfc0ca20f910e7883f7c6fd205b7031c89cec4e61278782228ee1e43b63bda95c3c18ac47f2230715dd8145a5b0f05bf1ac3ca61c0a3e0eff13434a61e0a3e0fff02cf817fc1dfe067f144349a1e09ca2d07076f82f844fb21311028b83c5c092e22bb08074a21e088a04e51683811fc47b63fdb1b6d82d441eaa333b07cf48c1e2c4e30ba9e83c3bfc5a0f056903158ecec0d060ebf07af811fc17fe069f030f819fc0bfe0fff02cf83b7c1eca0fd91e3d83d5461c205d5094d83e7c1e7e35fb03198616c47f60f7f021e882ea47f72edb027f83f74268d35fb830082c3458f6069d029e8aaec4fb204ff0f448164408360f1b02cd877240afe061b024d82e6c611a0fdf05ab814dc092e040307c588f9408e6043f18bd818e4087224ad05a082eb41de20ec9138c4c5ee53e60fcd127983fdc081e0bb7023b816dc09de0ef70e034f1ee48f62c7b87bf810f45175247b82b4818ac0d3a053d16dd848b4386a1ac7028b81a645777061b1f5c8139c1ed63b4296ddc18ac4fb21e89020d83c6c0c36049b05ab814dc1f160b8b05b58fcea5577134714268a4b24577061b024d82e6c09b60ebb02cd8b3e2517720bb185dca634525920bb8d13848b27e77062b07d5817ac31f5273b85db8163a7677044502cf88cea667704e51a1d48cee09ca243b05ff82c341ebe047f075f81a7c15fe061f033f817fc1ffe21db07aa814d41f3e0bd902818d0ee0a7a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x27c7029a8f36c5b0d27c798e383b7a778f051f07ff816fc1dfe04df033f8c71c0b3e05ff1dc383b7a638f0569022288fe44fb20f170d638126c1d7610f09963c15a41f320f69023f8147c1ffe04df033f816fc568e0f551ac382c345a8e05351e6d4ad1e728e05ff16a383bfc6a8d2d4795c383b7a6a8f044502cf8ee1a728f3d0702cf83bfc0bfe) (ReplayFast.packedGroup 1 0x2df8137c0a3e3d0705f0813941fb2053d0cc08187c17fe0f5f075f81a7c658e047f1de38137c161a)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 106 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 106 ||| pos 124)) (b8 : f 8 = true) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 84, 87, 93, 97, 106, 113, 120, 128, 213, 248] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 65 ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 213 ||| 2 ^ 248).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h65, h84, h87, h93, h97, h106, h113, h120, h128, h213, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed34Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L3Proof : Packed34Bank.R0.H2 := by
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
  have result := Packed34Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L3Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b8 b32 b42 b43 b46 b48 b53 b56 b60 b64 b106 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main (Packed34Bank.R2.main Packed34Bank.L0Proof Packed34Bank.L1Proof) Packed34Bank.L2Proof) Packed34Bank.L3Proof)
