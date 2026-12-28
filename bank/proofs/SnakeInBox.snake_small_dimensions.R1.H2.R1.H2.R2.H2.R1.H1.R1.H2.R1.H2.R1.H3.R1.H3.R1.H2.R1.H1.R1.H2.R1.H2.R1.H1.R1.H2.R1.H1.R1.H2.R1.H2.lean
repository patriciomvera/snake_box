import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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

namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 83022322917507) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))))) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 92919001325703)))) (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 42333143932933) (.fork (leaf 80999653353768227677749252) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269272494218)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 25840603750407)) (.fork (leaf 43432789794823) (leaf 43433863536647))) (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 86321931657349) (leaf 117108525703317)) (.fork (leaf 117108257235077) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))))) (.fork (.fork (.fork (leaf 18143619768329) (leaf 18143619751945)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (leaf 121506572230797))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805778268291) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 57727112241189) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696997156145060937864)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 103915460059301)) (.fork (leaf 130303739076749) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)) (.fork (leaf 131403384971431) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 33538661834773)) (.fork (leaf 64325524299827) (.fork (leaf 29140480991253) (leaf 64324987412501))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64325524299813) (leaf 64325524299797)) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 1499191))))) (.fork (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 34638307581975)))) (.fork (.fork (leaf 65425170161703) (leaf 65425170161687)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322663)))) (.fork (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719529) (leaf 106115288604825))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 1548349)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))))) (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55530505150469)))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (leaf 47834058006599))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 47834057990151) (leaf 98531217821732469624815622)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425)))))) (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 44535120437257)) (.fork (leaf 57729259970569) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 128107132035269) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59928551710789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51132727140421) (leaf 59929625468997)) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 139034586759936223286427788)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 52232238784583))))) (.fork (.fork (.fork (leaf 52232238784527) (leaf 61028197556295)) (.fork (leaf 61029271330891) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 123709085556937)))) (.fork (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172883088)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 1744981) (leaf 51132995625029)) (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327672078421)))) (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (leaf 52232775720983)) (.fork (leaf 48934106488855) (.fork (leaf 65426781003847) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (leaf 122609976631447)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 103972048137830297584074776) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 119311441666201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))) (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)))) (.fork (.fork (leaf 141302345474265) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (leaf 226))) (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7181492323) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7718330435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))))))) (.fork (.fork (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 67627280851043)) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (.fork (leaf 67627146567723) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (leaf 148706731317236538923385004)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463)))) (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946225))))) (.fork (.fork (.fork (leaf 62129856913457) (leaf 70926084186217)) (.fork (leaf 62129722695761) (.fork (leaf 62129722695729) (leaf 62129722499121)))) (.fork (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 139104664461525)))) (.fork (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975162455) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113038991888536552793096246)) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022)))) (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 66528440295513)))))) (.fork (.fork (.fork (.fork (leaf 66528306077785) (leaf 66528305946681)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8523833459) (leaf 8523833451)) (.fork (leaf 8523833403) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4301323))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))))) (.fork (.fork (.fork (leaf 4243717) (leaf 4227337)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4342047) (.fork (leaf 4292897) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4309285)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 4210987))) (.fork (.fork (leaf 4243755) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4309295)) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))))) (.fork (.fork (.fork (.fork (leaf 4325685) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4243787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4342095) (.fork (leaf 4211027) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4325717) (.fork (leaf 4342101) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4276569) (.fork (leaf 4243805) (leaf 4292957)))))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4309349) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4227433) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4325759)))) (.fork (.fork (leaf 4358527) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))))) (.fork (.fork (.fork (leaf 4505997) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4407735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424125) (leaf 4440509))) (.fork (.fork (leaf 4489661) (leaf 4555197)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4424145))))) (.fork (.fork (.fork (leaf 4489681) (leaf 4506065)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424157)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4522461) (leaf 4538845))) (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))))) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4506093)))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 11543085067) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 15033171979)) (.fork (leaf 876555) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))))) (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))) (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117657408552976) (leaf 14698020880)) (.fork (leaf 123154966773776) (leaf 9664552976))) (.fork (.fork (leaf 15771762704) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 11543085075) (leaf 11677319187)))) (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (leaf 14362001427)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 10201030680))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (leaf 117657945423896))) (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 13422362659) (.fork (leaf 14362001443) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1335403) (leaf 16644333688)))) (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 117659287601196) (.fork (leaf 123156845821996) (leaf 11543601196)))) (.fork (.fork (leaf 11543666732) (leaf 136350985551916)) (.fork (leaf 100067235512366) (.fork (leaf 109962840309806) (leaf 112161863598126)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 123156980039726)) (.fork (leaf 11677818926) (leaf 11677884462))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 117659824472116) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))))) (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12214362166)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 117659958689846)))) (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (leaf 1531971)) (.fork (leaf 13422362683) (.fork (leaf 13690830907) (leaf 14362001467)))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1532011) (leaf 1532019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981371) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 14362001475) (leaf 1794115)))) (.fork (.fork (leaf 15033172035) (leaf 876611)) (.fork (leaf 942147) (.fork (leaf 16643981379) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 117661435084876) (leaf 123158993305676)))))) (.fork (.fork (.fork (.fork (leaf 16309125196) (leaf 14698594390)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 15034179680) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))) (.fork (.fork (leaf 16643981419) (leaf 16643981427)) (.fork (leaf 16644989048) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc5062285f4c3db21e3304148a4a63c720bb69894c29cc2fa52129866985fcc14161ff3070587f6c40520d3b1918488a6456209b09e14cf4c41b612c298be987d8c14e52429844482a92705308511414c260411a21f709014c28742ffe16db0fed82f0c77931e3d04a94af26143a0cd30bff8fb2417861e3d0bc18254c539317d30fed887263fe61e3a9f64c334c2db609db0ff98382c3c760c3b0be987d8c12a52cc98f8487e6269930981056885e443ee128c9862185ffa61930801050e8334c2ffe0aa30f2e82d742eba0da31124887444f122f0904c0824841aaa16eb04f5837ac3fe60e0b0685878ec13b60a3b1fc44892619a617ff0bf98282c3fe60e0b0b6d87f6c1a763f8985e18be2612a617b30be949e2619a617ff1d4487fcc2c961e3b1e9885f4c1b62084b05258382c2e1609db0b1d82f0c2f6609529d44c334c2ffe178b0b6d87f6c1b620bc304a98f4c42f660b4b0be985c2c2e752f098bff8ffc47c1223090ff985bac53a123098638827142ffe164b1e9887dc411120aa51a5887daa7c1309c5066985ffc1492179105d885e2c10961ff30705878ec3ed609db0be982a9418e60bc29ff8c31c4138a0e251af887bc41be20bb10ba087e2c1816088a9af8c5ffc53e20a7506114a7c63db631f18605835ac13093ef18400831c4143a099d052d8796c1ab61ff3070585c2c2f16094b05858f4c443a220f186d882ec410a21f7104688294413012b7184e285ffc128a0a4318b84b5c662020ce30534495c6143a0cd317a885ffa62e30a1d0bff87e642e561f2b0ff98302c2db61fdb0b2d82f0c58e30d531a38c7974133924718471829ca70e309c50bff8251414860bc30fcc85b6c4f631ff30b954eec61816099a95d8c5ffc2c8638b091d8c24ec2fa53db1850e8334c2ffe164b04a582d2c3fe60e0b0b8585b6c3fb61e5b0b9d8834255630d4104c04cac63e122f209158c5ffc6862084314584d2c61c1609eb14e84e2c614ea08229458c334c2ffe178b04258292c3fe60e0b0b85878ec13b6163b15184f4c618e209c50524831243ee13931866985ffc2c960b4b0ff985c2c2db61fdb0b9d8a8c61786323184a98354c3ec62c318f1985f4a68630a1d0bc58ea44143a0a4b15a885c2c3cba163b06a949f4618e209c5066985ffc3de209f10552825142fa60aa31ff04a74614ea175498e8c2144176121d18400836843f4209809b68c287419a617ff0bf98282c16161ff3070585c2c2db61fdb069d8356c41a30d5304ce8bd463cba0aa313a8c2f0c76a30a430be94ad46143a0cd30bff85e2c10960a4b0ff98382c2e160a5b0f1d8276c2c76099d05e18354c14863251855185f4a44a30e0b0f2d4f1463fe60e0b052d878ec13b63ca09428c387413ba37909028c312c7f230d0b06f54be4613460d529bc8c2f741b65279185f4859641a320e1899c8c27145d2217fe9ec8c34a43f092d91870e830643d7a0be89cc8c20041416082b1b90826027d2308510fb84ba463eb20cf69b48c382c1875269190c082fa27523099d1548c7fcc14b5329184a285f4a45230bc31e48cc44418752c9185718267269230bd5069a492461a160c2a9c48cfc44107528918ff987f6a61231fdb1048c7fcc14d53f1186058326a5e231e8306d94dc46105609e89388c31ec160e0af09588c31ec180d3311870e82af4197a17729688c2d546a2309db0705827aa7223099d0b818308a62230e0b04ed484463e2e3e119ec082bc25c230a7106e282b4c160e0aa7064b820dc65c20af1040e85e2419da1e6504d9828ca40230aa70f324ff86160608b297f0cb7843cc937e185aa827a477c30beb0b85828aa67c31ff3071585cac5e412de18562828ca6bc30b7305194978614e20dc50569833b42f120a330f3285f5c4dc30bbb04534eb8618f60c969570c33b4146532e1864b820dc54020c1c9670c38741b2e09d70fce8a3862ea60abd04694838618e20df105f8822ca6ec317ff0b218345414d20b9899b0c7d943c692361860587cac17312d618f2d8d5861c160d3a92b0c29c41b8a0ad3048385a1c2fae2ca09730c92841b89366185dd87c5a4cc308290b1c4e98618021f17162082eec3cc20d6113904d1862c660a329230c287419a617ff0bf98ae8464413fa1850e8334c2ffe164b13e08ae863fe60c0305018ec027b430e1d066e87b7411a525a184a282e62734309c50bff89904104635210612824ec16760c0b068587cac165633809e50c990476412ca18578828cc49430c310b6287e22514308011a00831c241430e0b05054fc863faa0dd49790c28643f3137218454827a24e430dbb05c04ec86143a0cd31a908280c6c4221410be94d486138a0a1d066985ffc2f86082306018b88619e617d29b10c287419a617ff05018ab02644309c5050e8334c2ffe17f3050582c2c3fe60e0b0b8585b6c1a760d5b1f6049f06138a0a1d066985ffc2c96094b05a587fcc1c16170b0b6d8796c2e763ec1932085f4c19e6214104118ab061086099c9960c29c41b8a094905a482bc269830907058382eec18f616d706cb8b50411a52f418b218208a6e831ffb060382eec18f617d7064b8f5065402081c96a0c387417fa1efd0fce4e50618e20cd30bb885f4a428309c50bff833cc16060c229320c27142ffe08f305218208a44830b5105c04f106550217fe9620c38743e2e0c9705dd831ec1b761e9706038791c3f3a08710f7e8860410313381850c82e6247030e1104c04f6061776090696c0c26746b03098112c0c356c2e160b0a94c0c7fcc3fb6095290c0c30041c3a1f690f5e82e0415820c189540c5c0c2c693281850483072450309fd040c4f2062e0617c29640c2eec18f60dbb06038a206170216310fd8482061802087b060382e0414621fb09d80c5b6c2f852b0184e285ffc100a08fd06f44b406138a1685057c82a92720309c504a28c4062ffe0a43042c4f80616d20b809700c2714188a17c50f6c858e254030dc5120082b4a4403080106388227c6803280104c0490063de60df305194a00614160e0b1000c252c3ee1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c5199a8d2d4796a21551fb44f2d665d231e9050c4d2d619a63b350b99828641c561ff304b587f6c130a2735861c8354a766b212510748c4d2666b17ff10ea8a8d4424a31350ff98d95416062bd4989ac271419a6176b0fed82a941aa6094516184a8d610020a1d066985ccc57aa1ff30fed8354c3cba319905288ef5442523da906108260277ab33951ae24af5618e20a1d06698592c3c7636550fb885f4c123a1f0915b84875610020c71050e88d547ad21f71046887c2419a20ad11c388bd543fe617f31b2a82604123a0d41131c4bd5619a61fdb10148254c1aa60d33176c48d56138a0cd310928dfa42fa6345505518d95442ab1ff30bb5880a46ab136558638827142c96172b052d87dc46c421e4516644d156138a0d530fed820ec18761ff306058382c2c9608bb0fb58e1a41549339584008287419a617ff0f8082204692a0c0305018374c178616db04ed87fcc1c160bdb0425830ec1b623a1904a94d25610020a1d04ce88ac414b6165b06d887fcc18160e210f6885b4418421fdb0f9585f6c72022a18928ac2004143a3ee504b28c8546b8a08c90664829bc64ca2965100a4c85610020a1d0640829dc133a22b1052d82ec43fe63118900ac2004138a0a1d1ae28232419920a6f1a728c99247cb0cd306a987f6c10761ff30605878ec117621e5845985f4a7dcb080104e282874444a08c9066485adc14de326514b28d3967aca094517b287fcc2f160bb10fc885aba5ecb0cd30f1d85f4c46ca0d53042888a6246cb1ea30b574f596138a0aa50bb587fcc2e563d9894b2c31c4138a0cd30bff82f143de21e8505d8882942f153265863882714574a0d530fed858ec3fe6170b0b2585cac14961f7106d8879143e120d9895d2c31c4138a0cd30bff88a941762178b042587fcc1c16164b0b95878ec3ed61f710f2282e644cd20aa49152c271419a617ff0b518ac94178a0c391392882963fe6172b0f1d8ed441731272584b582612764b0db305194ac96138a0cd30bff884942fa60945052182a94173227b10bb54849618e209c50f1d85cec3fe6170b0bb582d2c408922258400831c4143a0cd316e282a043ec208e1053b8267456e20a5b0f2d87fcc1c161fdb069d8f71658d20d5296e2cab146b8b0801050e8334c2ffe09810bf98db443fe60c03050185b6c17852ac58400831c4138a0a1d066985ffc16ca0d3f1dfc8c1142d463d790ff982f2c1c56172b0f1d85f4c128a0a43122282a943de20a85114c82ec4143209530fc58312c17320ce306058342c14d209cb0615830a41bd124458fb58382c109631d09822c5a8c5f0920458fb88791415492f8586388334c630a17d30f1d85cec3fe6170b0bc587f6c16960db11dbc8254a630b09c50bff8251414862505114c82ec412a6178b0fc58212c18960ce30ff98302c1c160d0b05e5838ac2e560d6b0fb5830ac154a0a1905cc829a41bd2083904c249416138a3e050ff9825ac2ed623789f02c31c42c960e2b0b9587dc418e209c5140282a943ed60e0b04258cac41b6128058638830e414321f990f84836c463e21f8a9dfcc31c4138a0cd30bff8354c3fb6083b061d858ec45321ff306058382c2e16164b071585cac3c760c9b0fb58292c1b6208510fb8879143e120aa51bbc85f4c14862f209bbcc334c3e660df49dbcc7dc419a20ad1176c48de668d20aa49ebcc5e2c63a12d7985528342c11d5257984008918413012979850e824741a3a0b1d0b8e87c74513234311b68836c417622eb90400831c416021ed10b688ace43de225b906a987f6c10760c3b0ff98302c1c161e3b045d87dac4fa125b9850e82a8c3cba36591bf48bb6412a52eb98400831c413021f6104708adc413460cd30bff8354c3fb60c3b0ff98382c3c7609db0be982c0c7671273984ec85de27673164305e14ace610020b0104688c1627a730c7b05838cb026a730dbb043d82eec18f61f17041b8f5027c730d5315b88a7226c7321c90be9498e618e209c5050e85ffc45b23959055185d74686227891b2c82ec412a61791182c879143e120cd105688bb6414860bc30b6d8276c3fe60e0b05e585cac10560de916b84bb6619a617d30509824ec55b30c0b0bed4cb6613fa1ed4916cc2714143a17ff0f2e82c0c1aa6083b061d858ec18160e0b0b85835ac3ed60a4b05d885e4418a209851aacc2a943c8a30589cacc20041aa63c590b1d825042e1627989b2cc7f6c18761ff30705878ec13b625709e2cc354c11ba083b060582d6a70b30a1d0f2e8f3a260b30c711ed887dc27f3317ff0baa8d44418452799852582ec2773317ff053a8aec46a2217549eccc5ffc2c860b989accc590c62e125998fed8be42733331991ed48c5c263330cd30bff8290c6c42369996b085f4a4d33172b052d8d8843f3132998ff985b6a45331fdb0b1d87fcc2e16164b052588c6251330801063885a0419220a910bb887d3c159e2228958cce4c4516223199e9882ec27a330a1d0bff82d7412ba391986a98f244184531198fed827d41aa53e1984a9822f43fb626198ff987d6a743316d1190c4a86614260952990cc7b44142522198400828743e2a092104ce836c414b630198ff985e2a40330a2105cc4ffa61a160b2b050c4dfa6138a17ff04a28290c178616db06ed87fcc1a1625e98b25823ac7a620aa498f4c334c2ffe0e2b059587fcc1a1616db059d89d4265d30cd306998f3a61aa60a190fed87fcc1c5538e98578879944dc209069074c7fcc7ed30e2b050c4bda63d4617d29bb4c7ffc1936179b0b5682fd266d30cd30599891a27ad30cd30bff8592c16961ff30b8585b6c3fb6173b05e18354c4cd30a43069985f4a54d30bc31e488354a44d30cd10fb84f1a6133209e89634c5a8c2fa53469861c8261248d31ee10ff84e1a618e209c50f2282f143ee209f104594dea67b521fdb0ff985cac2f320ca915544f6a6143a0cd304a98354c2e7a1f630bcc85cac3e561ff30605880a412762c309554c271419a617ff0fed820ec18761ff306058382c2e5616ab0f1d8272c2f5609db0fcc82f0c128a) (ReplayFast.packedGroup 6 0xaf70401879a417460cdd0b7b8354c11321ee30fed8296418b21ff30fc4829ac6c8538c38b5b8dc0a51870d0f056982c3c14661fd7041b87eec18f60827056b82f1c13b228831f2188f342cfe0b5f04ed8da4458053e4384bb87cdc44853643853887d443d120a790b9482d62448717f70638827142ffe1ef7057b8203c2dee17f905d18b00c3fb6083b061d828ec3fe60c0b07058342c2fe6164b052d878ec139617ab04ed837ac3ee21e51054285ce414ea0a1d0bff8308c67da0d5d163e820a251070e1d041885de41af21fbd05494dc0e10020c7104e2828743e920ac90647836bc2d5e17f905d18354c3fb6083b0ff98302c2c9617ab0fb8879441a7132038fed8f14418753c0385d18354a580709c504fc87b8c12a538038b9c827241831300385b18b3824007169704bd85a9a5ffb09890f324dff61a0623e493fecef841bd13bfd870e82b542d7a09d491fece5f418013dfd85a6822fa5bfb2a01053885f5c146e0bbb04bd87fec110e1f0705788278412a20d0904f6821c245fb0a7106dd821ec17760c7b0ffd87c5c160e08711eae830725efb0ddd04c14ddf610e22b1119704edf618020a2d043887ec4103a16c1069885e3415a9397d8fa082b043e31317d853882b4c10f63539063d87db4160e083719708bf3415e13c7d92968200258fb080104308bd7248fb09530fed87fcc2d560a6b0b6c87ee25f7b0c7104e28334c2ffe1705041f82bcc15493dbd84e887b8c1b623ecd04a94e6f63ff60c07070382eec18f6097b0f4b85f5c192e0bd71e4e4caf610ce0a670b3382eec18f6167b0f4b85f5c192e0dd71e4e4fcf6138a0cd1052285ee24e7b164b04a587fcc1c161fcb0f2d894741bd1353d8fc1826724a7b0d3b1f564e4f612f60b9716a04c4f6148e1e4704a382eec18f6167b0beb8325c65c20dd716ae4f0f6143a163d06344d0f61002098106348a0f610160c0b0be5480f6143a17ff0bf98282c16161ff3070585c2c3f9616db069d8356c1bd23ead04ce83574184521dd8bf98282c16161ff3070585c2c2db60d3b06ad8fab472212cdd9248837a269bb0e1d0f3d8d57412f60dfd0b7e82e5c3f392f5d85d0826026ebb080104c08598456bb17f30ff98322a46bb164b0fb84f57614120af096aece8b41039355d86dd821ec6a720bbb063d85b5c106e3a2d19704d976100209c50b6883344130228a10bf9829246539345d8bf98282c3fe60e0b0bc58252c78513f9d8b55829ac2db217b893cec7f2c13d13b9d856c823da573b0b0b04c04ce761002165b04ad8356c18160d0b0b85859ac1b560b0b04c085b642da217b8934ec2924753b0a5b188e8ca763fe63d78914ec348413013c9d870e830b4183a081d1d168a2762dfa0dfd0fce482762ffe3f1d853a85fda5e3b09e90400828741952372104ce8e73413013d1d86d882ec415a224ac928ec28742ffe097d16d64c47618e20a5b0f2d87fcc1c16178b04a58c7b2543b0801050e85ffc134217a104c0895e41616097d0bbe880762e163fed86ad826725fdb21d112c089db24fdb0ae50baa4efb614a20ae51e564cfb6143a17ff13b68fab42eaa0b550611825746ed931ed8fb88f4c415a20db09776c30ac6ddb34ad06d849bb62e2a09809d76c20042eaa0b55187682b942e2a35809a76c2574127a099c9c76c7b44130128ed85728260261db0a1d0baa82d5419ca376d858a826724edb0a1d0bff82df43cfa099c91b6c7e841b42177706fb825dc3e6e2579067b4c5b617aa173490b6cfab47cdb21c90b754b9b63f5a2a6c9b36c2b641b89266d9050834ea74db32990b254a9b62dda17ec9936c2b4c1b76087b05dd831ec2c6e08371d924a1b61b5a1eed1036c5dd410993fad8bff82d0c1a120de104ba4eeb62ff60c2706bc82de43e26093096d6c5df4133935ad853e87d4a4b5b1ff71cd6c31d42ffd29ad863d820da635b17d70519486b6141609809f56c271419a617ff04798b882755b1ff3065d4aab611a209809956c214415a21f709e56c5d5440a20bb09a56c342c189524ad8f6882944514128ad8f3485962615b0d1504c0482b61ae616ec9f96c21443d612f2d8638878ec2e761ff30b8585d2c16961f711e988d4b610a21ff09296c5e84134235c5109482602425b1f6d05194f8b62ffe0a75070a8d0b410453a2d85698234c3ea60ab31e16c79cc14652c2d8ff887dc2685b16db0ff985fac12360dd506da480b6187609529fe6c268c13392fcd8fd6828ca6f9b171506aa49f363ff60bbb0fe34af36100220190fcc48f36143a0cd30bff8300c14060bc29ce6c5f241bd129cd86f48382c105521cd96c887e727d9b163b0b858292a6d9b0dad057849b362ffe2d1106114ab3618322d910bfe87e72799b0c7504414b33610020c7104e28287419a617ff1dfa8209414920c4912068be3415021f610470829dc749a314d048e8797416063e3898a6c334c4d321ff30fed8354c3c6639989d26c5ffc509a26990ff985b6c3fb60bc306a985a8c6331284d850e85ffc123a35989fc6c27f43f392f8d850e8f4c42c961e4b04a58352c16961ff306058382c1a16170b0bc587f2c2db61fdb05c585f2c3e561e5b059585cec12a60d531246834744ae1248d84008287419a62e0d0601878cc2fa61f6306718238c133a0d01044085f4413620a191ecc829a41bd20a39110048436103a3e0d847682bc25c1b3b390bff4d83614e20dc5056987d14118a0af1051987c1c12f60a369206c2004143a17ff0464833242d6e3d310b2188d843c953bf58400828744bea09010f8087c74153a251492fac287419a617ff1a3a8e5d47eea2fb505018240c1a3a089d05e18ef542db609db0ff98382c10960db105d885e446ca93f758400831c42ffe1f610470829dc14020b0114bc89454108622911ed44e5d610020c71050e8334c2ffe0c0317da87d8411c20a0105808a5e44a2a08431bd44d1d610020a1d04b2834041102171d064e888925f6b08010bff88ac41b620bb1135a85e4452f23bd50421884a413020e2106108f5e43fe6172b1fb485e624d6b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fd904ce82ec42f063e19048a8598253b70a1d0f1d834ec3fe60e0b0fed8796c1aa628b304a94cb6e1b8a22db850285eda79b72e0b0be94b36e6cc209069a6dc27142ffe08d90b744a36e19a61fcb061587fcc1a161e3b051d8ed6e1aa62f6b04a94cd6e5996080091adc354c12a6315b0be98956e2f661f631a3882f0a62b70a1d066985ffc3c660aa3179182f0a74b70dc5050e8334c140a34ab1bb58966c163e089f0b6c85aac13560dab0ff98382c1a161fdb069d8256c1aa609530b718338c7695259b86388271475d63d31144d82f641bb20a8506a987dc43fb6163b0ff985c2c2d560a4b0f6c833443d61289b8638827146436311b06718c7ac2c8a09530ff9820ec14d60c0b053c85eac19a21f710fc88c1aa62370c5f0f6c85aac1b561ff3068587f6c12b62e0a990dc334c7fd61ed90b55826ac3fe60e0b0fed834ec5ed20d529ff5c334c63d61ff30f1d85f4c3d4633eb86a9820ec181617ab1af5c59442e7125eb856985f5c1a6e2b1298f5c5e2c3fb60d5304a987f642d721eb09d75c334c2c96094b05a587fcc1c16170b0fed826ac2e760d5304a987b645ed71ea31cf14ddae138a0a1d066985ffc2d3a0c0305018380c113a0dd305af8367c54d6266b0f928f4c474da0bc29335cbeac2d722c6a9535c27142ffe0a2505ec8a9a258d716510f5887e2c181617ab1835c2e8c2e71206b98be823b46a712fab84e285ffc3ffe09530fed830ec3fe60e0b0bf98262c14d60ceb048d8216c13b623cd0fac87f1414f20cd10b688274460a6176d06888bcaa695709c51e8587c943f8a0a25139589c4c1b3d2f2b90e8832543f69272b8400828742ffe2b4b138982c7c113e247d0b71880ac1aa61fdb0b1d87fcc2e1617f3052d82f6c7bc63f9d05258267474320b031e2c826041482302b86a082ec240570a1d1c658cf2c3fe60a5b1ef182a8c133933cb8400831c4143a0cd30bc585d2c1346099d0b2d8796c673a0c0b0705859ac1a763f3d0be987dc412662ccb8bc887fc43f020bb09c65c287419a6094b05a58382c2e161e5b0b9d8ed2e64a2099c95a5c200418e20cd30b698882c18be0b1f12c587ecc3ec6378b17058296c2cb61e5b06ad87fcc18160e0b0b8585e2c17560ccb04a582c2c2c721f9106288a42c3ee1378b850e87f6c10761ff306058296c2f56099d06d1878e24b1708010638828742ffe09530fed820ec2c761ff3060585c2c2fe6164b052d87d6c2f560a4b0f1c858e41b461f910628826743ee209810bc182344117a082106d84f42e19a6240b11f985b4c441616f69485c260411a20db105e085a225c170a1d06a98254c1b461f6304ce4c82e44660bc29105c27142c8a0ce314c08f78a481709c511e682d7c1b3e16db0f6d87fcc181624330bd582a143f22163891f9c2004138a0a1d066985ffc74e61ff30bf98592c14d60a5b0f1d8f4c42fa62b63058f8227c48661e851f39826742dc60953063c820ec1876163b0b688302c1c16170b04c087d2c13b60a4b0bc882ec43f021ff1059987e0c17853e738bff82a8c16060cad11f24e9ce2f160bab0bb58336c2db61fdb06a98254c2d460c7104e28334c2fa6093b069d82cec2e760c0b07058342c2e161f2b0b35826ac3cb60b2b05a58f4c462661f711e5982c7c4a660a850fc88b80415493cb39259828647b3220b29259c2714188a20b29459c368c2dc6099c9059c31c4138a31330fb8894cc2dc63d330552836e47e593d33850e8cf4c113e3fcc9299c27144f260a85058f4c4ce143a17ff1f9e8317c163e0da304ce880a43c7a223384118f0ce799a17fe9619c7eb41b65343386718254a48670c710b25829ac7e7a1f709019c371415a60aa7041b89f4e74261e649de9c2f1c184e315299e9c31c4138a0bc505428f78c3ee21ff3066885e2c3fb627350f584bb4e146616c50f3249b4e14e208a70b5382eec12f609070b4b8843269a7167504414934e19a617ff0b2582d2c3fe6170b0b6d87f6c2e762f8904114ad4e19a62a130bff48d4e19a617ff0b99834cc7231255386ac85964177a094298a9c276416f1215385d9828ca7ca708eb05524b94e2f16311905d84994e7a620cb10b258e18c2c712253866985cac3c763da29a29c30ec1aa524538f1d8e14e653208229429c2af43f393053863887f6c45321ff30fc888d724f2709c5066985f4c3c76093b0ff98302c2ed60b6b05a282a9253270e1d04838341c160e0bbb0fdd831ec148e1ec7041382f1c1b2e0be904ec838a41a320b790fce826f43cb13f13870e8791c1b2e2acc9389c2e8c2ca22a629589c5dcc14653313847185f4a46270c0b0fc54f44e1b8a0ad30ffd8301c17760c7b0b4385f5c154e1f890f32833b474270b8505194a84e2db61fdb0611878cc1aa52c138600835843cc20b809c09c5b6c18452813841b8c04e5f9a32e09009c29c41b8a0dbb043d82eec18f608a7197088f8e12121e649ef1c334c14d61e3b0fdc8e78e19c617d294f1c29c41b8a0ad3048485e146dc7212d0bf649b8e138a0b910b5785fe474c522e384a882e0279c70c01056985f3462fa0b8104a8821c46efa1ffb1ba087eb417761f6d18d64ad8e3d46286311318354a7ac70cd30bff838543caa16eb04f587fcc1c161e3b04ed85f4c188608229d31c2e8c54c70d53069c8898e10763c63860585eaa58c70c01065085c8416b138638ff982eaa50c709c50bfc87a8c2d0a1e3897d1c334c3c960b4b060585c2c3e56173b1ed1ce68c2fa52da38b96822ca6b4709c50bfc85aba734709c50bff8290c4b4121a385388371415a609890b6287ec43ff60c0705dd831ec2fae0c971251c28cc714709ad0bf64a28e13b63b2307058238c40592f238f1e826726e4717d31391cb58413393b23866985b6c13b61ff30705878ec18763dc49291c20a42e7139238be9885046a79312385728ee6242470a750bff4f88e3fa20b110fc44d88e1ad21f9c9311ce30c518609c5070e82b4c2ffe0b430fe283494161e080f047b828cc145217d70feb82eec3f760a470fa38215c3d0e1ec7060c82fa45b22) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f689fb7c2714143a17ff15478354c3fb6083b061d828ec2c761ff306058382c1a16170b0bf98592c17960e2b0b558246c2e360a5b0f1d832ec2f560c9b05ad82b6c3ed609db05458292c5b5e0a770fa782274479a3d310fac82364664d2daf86e288cbc5e5e28af0f6c8fabc45b63aae9f57c27142ffe1f59046c89fea755f08011c578b31c4ff62a6306288bed43f8209809c57cb3dc57ed28af8400831c419220a910f584bcbe138a0e2515978c59c131d2b2f8f6c8a4a47a61232f84e2828742ffe2e8f1fa7824741a7a16a90f9e85ea45b9e0bc304118f0bc1c4a3d311af582eda785f080104e28334c2ffe3bcf04c08cb3c10821eb10f5c82a942e663ccc9de7c5ffc176e3ccd1680822e456c52dcf8400827143e4a0a25136782804176e1e39055c8901c1b6126cf840082604699e32cf863888a641b62179111344d33e10020841052087ac413a20b750ffa4fd3e138a0a1d0bff826747a9e1f59046c87c94664d3d4f84008271419a617ff06748fe3c7a62332704d48d714188a2fb505208210411ba1eb1058182864177217d315b88290c4c8208b505394fe3e10020c7104e28334c3ec208e1058082edc18d22b7106228b3342fa62d010b42832c42e713e8f8b6c821e25d1f08010638832442d22297a9547c200418e238a71beb8983c19220a910b4887d3c561e098e9047c5e2c14961ff30b85898dc2c7634329587c271419a61ea314fd858e41c4a1eb10bc58292c3fe6170b052d878ec2c763cda9307c20046eee340f11e6888dc13b61fc114e64d03e10020ba305db8b3dc57ee3d3104a589cf41c161fc10bd0886b257ef08011afb87f041c422eed06f44d7de100226f70ff987f2c560217a11e3e82604507a1668937bc20042fe60bcb04c0859a42f4225f4967bc2004143a173d109487aa412a60981051d85e8459b93777855485aa4446e3d770f518368c7ccd3d7784e28e1dc104a0a490624899dc3fe61fcb158085e843e6e28a0933bc5aac14d626370b6c8338c12a60879051d822c459b93877863882714143a0cd31a5b825c4736e09530671826e44c6e1ff30bb582a944b320d331b914e6de138a0cd30fed820ec18761ff306058382c4c6e0d6b0fb585b4c2c8a098505524d2de1002273704a987f6c14761ff3068585fcc18563fd6939bc2004138a0cd305dc8338c137226370ff985e2c2ed60db1055285e841a6609811b1bc99b42fa52637850e8334c14b61e3b1da5488de10020a7711e685b6c13b61ff3070585fcc10563fd784c085e84560137d7994b82edc598e098f06cf828747dae3d310b2587fcc3fb609530b9e8875e19c638ca9f6bc2004143a3d570b9e82ee419c638d71158826a44bea35c5042087ac271af0801050e8334c638e0aa30f2e85f4c4f12093b0fe08302c2f960c689eabc2714143a0cd30bff8254c3fb6083b061d858ec3fe60c0b070585c2c2fe6164b0b55829ac2e361e3b064d87dac13b60a4b0b6c88e5c2c8a0c450be98cc9c3c660d3d05e148e5e10020c7104e282a9410f216d106688274413021f7105ba87bc42fe20bb1052082fd2652f0801063882714143a0cd30bff87a8c1b462ba714fd8f99c5dce3de7069e85cf47d92393115e48a2c4104609530fed820ec18760a3b13fd87fcc18160e0b068582ea43c760cbb056d87dac151617d304a282a9414e60a85061c8220c17621eb10b3a82a4419121661050087dc27bcf0801050e826742cb60c0b0be5821a414d21fc119ca4bb9e100209c5050e820941c4a316715b387fcc3fb609530b9e826742cb61e5b06058382c2f96094b053482c047a612b678400831c42c960bcb1e9887d8411c20b01134c87ea262cf080113d3831c27ccf0a1d066985ffc53b617d306718254c3fb6083b061d87fcc18160e0b052d82b6c13b6099d069e888cc579127a7864885a442c712ba784e28371414ee1f4f11e6828142db609db06ed82d7c3fe60e0b06858592c10960c3b04758f4c412a609b905dc8d29e154a0c390f584e29e138a17ff0fac823643e4a1fc505128abec624e0ba306cf4cc9e10021fdb0b1d87fcc2e160bcb0525897ec18d131278400831c4143a0cd31a6387a8c1546093305db8b31c638e09530fed820ec2c761ff3060585c2c2fe6164b0b55829ac14b61f4b052585b64133a08790bd4833441302335b0fb84c71e10020a1d0b9e82ee4133a0a5b0b2d87fcc1816178b0be58851a598f30c706e24d31e1b8a0ba305db8831c618f0a05058f4831e10020a1d066987ce45c8e17d30f1d824ec3fe60c0b0bc587f6c2f9609530b9e82ee4428f0c690fe0836c25c8f080106388287417660ce304a987f6c10760c3b051d858ec3fe60c0b07058342c2e1617f30b2582f2c2d560a6b048d85c6c19760c9b056d8276c15160a4b0b6c821e43ea20cd10b68827443ee20c6904c082dd42f220c3d048e834f43e7a0a73047a859b410020c710bff82ec4480e0a01052087e843ee20bf5045685cb411060dc3043a87fb43e2e0bbb057382f9c19ae1693064f85a7c153e177506e682932480f0801063885ffc130216610fb08338414ea0db493fdc20043fb6163b0ff985c2c17960a4b0fd4897ee3f820e2106d84a7ee19a60bab0bd587fcc18160a5b0f1d820ec79b52afb8400831c419220a910b4887ac43f16098f060585eac2c7120fb8400831c462f61e810b4887d3c1b8a397b04c782814171e220b14ed8e50272f72b6304c74a5ee54c6098e98bdc200418e23a5b0540829dc14020b0104b88cb6c176e09c5146d8d36c53b6207b0f5185a1467d5207b84e28287419a617ff0be98338c4416164504a987f6c10760c3b051d858ec3fe60c0b07058342c2e160a6b0b8d8296c197617ab0fb58276c15160a4b053c8274416ea2d3b071287c942e62173906d1826742f063e19053987cd410452d3b84e2828742ffe3bdb1a1d8b0ec154a0dd905d88a8ec2e06095d1bb44a8ee2ffe3c590611831542cc12c3b93ed82712687709c5050e85ffc133a17831f0c829cc3e6a082313edc28946bd53bdb850e85ffc1b46) (ReplayFast.packedGroup 6 0xa53041099684130208410ffa5538619a617ff2bb082874133a0a5b0ff990382e1c30cd30f1982ccc101940e1866985ffce00209c515a99dd862ff20af6abb0c2c0ce0016761b79091d86bac27b618bff878ec1a761ff3070585bac2db61e5b3eb0dd30410455d61850e8334c2ffe616105aa85bac1bd67d210ff98342c14b60a3b35d082672c2c30801050e999843e2a093d3e909aa8451da1754b330c2004143a099d052d8356c3fe6170b0b7582c2cf54142618bff91684184616db0f6d8276c3fe60c0b070585fac14b61e3b05ad827ac18764ca12030c287419a617ff31d0879542eca0ae5067283754133a45c135d0c5e0c3c7a17d30b518294ac7430801050e87e541042098106209b284134608dcb2d0c5a3416e945a18bff85fcc14161ff3070585b6c4a7a0c22b0d0c34ec1ab64940bf50c5bac13d67d210ff98382c14b61e3b04ed92502f54317552d50c2b9461596aa18bff85fccb6420a0aa950c5ffc3e0617650f2a9b084fa416ca1848a826729943080104e2828742ffe0af3061189b347f3216db0ff985fcc14b6091504ce97c862dca30acb790c28742ffe0b0304ae879742eaa4bc13e9056c863fe60e0b0b6d834ec8a4153218705834ece0014321848a82d52fa4317ff0b75827ac3fe60e0b0f1d8276c8a433ead04115e4862ffe3ec937405a486133a60011c298296aa24358c106a958486143a0cd30be98ad4c3fe60a5b131b826741aa63c9110a05e886143a17ff0f1d834ec3fe60e0b0b6d87f6c3cb62c7106115b086143a0cd30bff824f42f061e551f3685f4ab043099d154885baa90430a1d066999f04133a165b0f2d8302c1c1617db069d8284ceb8167c1850e85ffc16061e5d176c8294a97830cd30b75837ac3fe60d0b0f1d828ec2fa617b305295d70658620a52aae0c7e0c18864cc0a2e0c20042ffe08230b6d87fcc2fe6091b04c082f041b697ec18600837141c3a08710ffd8201c180e0bbb0fdd831ec1b761e9706bd8389c154e0b810fce879947b2209c0a660dbd042fa574c1850e85d5469da0b54a260c26742f0617d2ac60c5ffc3fb60c3b3860c7fcc1c160a5b0f1d8276cd2815f418fc18208ade830a1d0bff878ec1a761ff3070585b6c3cb63910b5a0c29c41c3a17ff05a1833b417122033070c8954ada830d590f2c87c842e215541870e87e748a830b2916c85e506133a178304115a50610464941850e8334c2ffe0c431c91505061c0a0dc4bf20c206414526e41865082e029c8316310b765d9061c3a424105695990614e216d72e208f842b4830c01043d8301c3f6208710fe888902848317230f9185d4ab8830a7104eb82f5c18f6097b064b8381c103a0d890fd85a106c30217d2a420cb50418317041860087d042ea21ead0bf05fe0614e20dc50fa38231c17761fbb04838201c194e0af117fe87ec29703328104385ce061b8a43810702832ba8703090506e25f6061c2a5180aec0c31c419a61e550b7587fcc2c961e9b0f1d87dc42fa60dd105f182632a3035e811eb1586063e060c22a0c0c2b9447017e818fc087b82bd03216d0f2a5ba06c0020822a740c27142ffe0cef06b787dbc3dde09ef06f7831d417460af32c408354a85030a7518765f2061c3216c704ab8954a99031fbb0bdd5d20616c61752aa40c371415a61745068989f4ab1030a1d0bff87f6c18761ff307058296c13b60c23041185c0c6a7977018400827142ffe16850f518354c3ca608fd06be87b8c3db228633e80c24e412820828b680c28748a020d5304a98368c59214501850e9b8042ffd59018671833443ca61eb10fec821e2c2030c41041450406143a17ff17059b8061afa167d04ce5d806515e1f0eab00c2a2414e56601840088a641b62305306288aab294031fbb0f1b5c8063e2e0c1ca900c238c19c61e5ea100c354c1a060ca33600c37142f0a2c32ba00c334c2ffe600106d18354c3fb61ff30f1d9c006188617d2a800c7f6c78056001850e8334c5bfe17d30f1d834ec3fe60e0b0fed8796c5e46095296ffc287419a617ff0bc185ecc133a213f04a94fbfe3e5a08b2977fc5aac2f561f6b1c7f4ebfe138a0cd30bff85cac3c7617d30521825143f3138ff8638827147a620aa50622879143db21f710fc8824e256ff0e290fce4cdfe138a0a1d066985ffc7f7e091d06d18f6c41aa616431e9887f6c18761ff30705878ec3ed609db0be982f0c128a385905528c5c4150a0911182c4fefe2ffe319911df8c6fc3fe60cdb0b6d8c82a477f17ff041d830ec18160e0b056d8276c641531bf86698296c3c763cda975fc200418e20c910b48824e2557f0d531131824e2457f09c504ff85fe47c7d34bf840082714143a096506b2834041102173f061f85fe417460d53051d8342c15160deb0530835524a7f0c3b070585b2c3ed6243e909fca24414b53e3f84e28287419a617ff06018280c13fe16bf057987df417462a68921fc31c419a61fff0f82835c416e2164917de4df7e18e20cd3044287b6257bf1ea30b9c4cf7e18e209c50b84890a25bbf0a1d05258a2c42e161e3d0b1d8254a43bf0e2b1f6fc286444a52edf850e8334c2ffe178b04258292c3fe60e0b0b858296c13b6163b12ad8254a61bf080104e28287419a620fb1fb7825943f6e084f069f834041102171d064e8b67c104a0e250f928292418923d310b258792c12960b4b0ff98302c1c16170b0fed85f2c1356173b06a98254c573e0ce30be987a8c113d2b9f844f859a43db2265317c64b67e1b8a399f05028317a733f09c5066985ffc6dde251f06a987f6c10760c3b051d87fcc18160e0b068582f2c3c760adb0fb58276c15160ce9063483114444a089f168085f4c148626410b308d34c1785251f86748271419a617ff044f87a8c4bde0c451bf78254c3fb6083b061d87fcc18160e0b0f1d82b6c13b617d305218990478660bc29bf7c271419a60ce305dc85f4c3c761ff30bc585dac694d25ef8669831a4664e17cb04a98302c19c623b09b77c271419a617ff0fac8236418d233270be58354c12a60c0b044f8338c1276)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90706e387f1c122e17d7069b8325c8c9242b10509822342fa647510b1985fe414660b1f053883714859208c50578833b4aa6142c985388371415a608f12a64967c4146554c9856987f4c5cd944c9aea491924138a0cd3215887b642fa647510b1985fe4c6925b49048382c1c17760c7b05238365ce2915b498600829c4163e73498418828c4ee616349843d831ecda120b1eaea4c21c43ff60a0705dd859ec1b761e9704a39192485621ed938a4c27141c3a0cd30be991d44cde217f90fce827f410321769058f519262e1e7a4984e2827e4d1a16a498600829c4143a0e1d066982b4c2ffe0c3d0f1e8208c2db61edb0ff98302c2d5617ab37b89fc241bc617e30b7185f4c177e0d7f0b1994624186216313e4498f4410e20a330ffd8201c180e1f6d05dd87eec18f60dbb048387a5c1af60c9705c082bc43f3a17ed0494820541c1209c0a8c4c30041c3a0ad30fd887fec140e0bbb0b3d836ec17ce1e970beb8251c3f3a0a330bfe9dbc418324289849482e02f9130c01053882b4c18621631228498f4417020a3306dd821ec3eda0bbb063d87c5c160e6df0bf84c7b6419a66f71230482efc3ebe5909043887ec43c62083106bf8278c2fa616333684831ec8a122080b684c2b4c160e0aa7041b937c41465450986009602414e159098600838743ff60a0705dd859ec1b761e9704a387e742ffa0c19040c824a47c014609870e8334c15c61f630be9858cc85e269f12e049c7c43f615c098600829c49fe270090f2f828c410620b812c04c2b0412a227111f895c02618025f310b1882c1c17020c7b37f8c2b047e254ff1853882b4c1b76087b05dd831ec114e1f170583820dc14664df10f2f87db418626df19eae85fb29be30a7106e2820c4118a0af1060487992b3e308c5139c5a7c61c3a087138f8c7fec140e0bbb0b3d836ec3d2e0947337887e72ede31f6d0b4a87932cde30c010bfe83064103209c904948a18c17020b69058f50bc618020dc505698297c117e1e310fd887fec17761fc705d382f9c2fae0a330fb6823143c9a08f90b5083652dee3179524c853dc61b260cd33ed896f442fa616332238901c4dce2567121b896ec43f6143718600829c419421fd105788282418124971063d8791c1b2e2d41040c525c61b8a0ad305538325c106e1e651af085fb2dce31fff0507539c617761e9716a0559c618020e1d30e887d4c2ea60add0f7e8b504f5621e9705c082eec2eae5fb0b638cb1f475d94c718400821842eaa0b4106f4511c6120e0b0705dd831ec2dae7071bfd894542a0e308713038d7cc43f614071add8821c2ff631efd0fa957ec616a20b62b7d8c300414e20af106988254417f64c8105c056ec63ff60e0705dd825ec3d2e0bd721d8cb5043ea57db1a158830f4a2a20c7b05839eac4bd6208710fd8966c6180271b128d882e02e3630a310b7b546c614e209510578820c42ded5eb1870e87fec1c0e0bbb04bd87a5c17ae7e50bd58c38741b761e7b05dd825ec2dae0b973f2850ac6143a0cd30bff8267414b6165b0ff98302c2db617db041185ecc102548b1850e82c2cd542170b0f1e8ffb2fe63083128e857cc618020a710b1892742ee6351d105c055cc618020a7106e282b4c80621e753f1882e043fa2163105789f4c614120c090bf687994ea630b730b76554c619a60ad305c185ecc2ee669319a3085f4a92630e072918825ec2dfa0bd70fa95f8c614e20dc50569821c43f620b5104a882bc413120d890f3285fb4e46309b30536548c61c3a1ffb070382eec12f61e9705eb87e741bfa1f52b218c28742ffe1e3b069d87fcc1c1616db0f2d8bc8c1045403185388e6f4e6a15fd1870e836ec3cf60bbb04bd85b5c172e289d0fa956f4617c60de3396852f4613ae51510b7e87d4ac7a30c01053885f5c106e0a3705dd831ec12f61ffb043d87c1c10e21fb124e8c2e04186251d184a882bc2c3a30c010b6b8375c17ae0bbb0b3d825ec1b761e9704a38381c170248410560821c2e5a30a1d066985ffc133a64d1052d85ecc70a54cd185388241c7c1a2560b268c2874133a1fe3156c8596ad1a316e323a85234614e20dbb043d82eec18f61ffb0583821c43f620d51061882bc2cea358c104a951d46e0a20cd2bda8c2b8c11c65190b5a8d894413894b518b1882e02e6a308711970828245c21435185388371415a60b0704c382a9c192e0837051982b143eda2e610f328a78c15e15151870e8365c13ae7e518fce87d4c15ba1752a728c7e7417761e96ab28c310ce3216651870e8791c1b2e09d726288b5043f3a17130fa9589462cf217c5063c5f14617ce5c5185dd87fead8a317e30f46531461c3a484116a085f7411a5445184e287be42f7158519d7085fb2d0a31ff30b6d97d02e0a351910b6996642c0a317f904c75014619a6479128c885b4cb32258c106a98368c131d4791850e8334c123a792136c8878cc16660d53041d8302c193617f4b6c8c5ffc184609db0705830ec1aa61ea304c756646143a69210bff526463e6e4890b8c8c7c0c2fa55191bd1098482c3230d3b0be9506462ffe5291062191a44143a26cd05aa9bc84b0414691870a93284138a48213db0827e4c24152918400828742ffe7d2135508208c2eaa0b550b6d834543fe60981052d85b9413394891bf8888afc1b3d5091840087954148245c0bf88c2714143a0cd30bff85c3c15e6426133b09d8443c760d3b0ff98382c19b616db0fed8796c1046711104ce9e88412ba0b030f2e827e414a617b31eb199f02e2230a1d066982474127a1e3d0529878cca5420882bb08d0f8493c156118400831c4138a0a1d066985ffc2ff2792115a9884a446a616d30f1987fcc58fa3b2306a98592c2d560a6b0411820ec1476093d069e878f418160d0b04e585eac1bd61e55052082604105217c114318af7c3db21e51053c829143ee143e1840085ffc122a1f833e908208c3caa16db052087fcc8b8217eb1f905278610020a1d0bff95384fa426aa1041185b6c3db609db0ff98302c1c16171b052d8326c1876099d04ae879743caa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3b07058276c1b864605068485cb43f5a215311f25181614e20e0923dc56816a40a0d090ffb82f8411ed520586e282b4c3f5a17ad051982b143fdd4c058f518368cb271540586a98254c1b467b58bc02c21d4c2726e70b402c29c41722095105048354410126e71040082714143a170f397c96be42ff20e0f3efc9f3e412ca0b6529fcc2e8c1aa638910ffa5f7e6138a0a1d066985ffc3ffe0e23069182c8c3da60d53041d830ec18160e0b0bd58326c2f3609db049c87fd42fea0a250b56820d4186a0c22ad7cc2e7c1b3e089f3e7c5cbe610020a1d0fa482b244dc57cf9aedc9b3e2b9f34991054f5b3e6d7724bb93dbc96de415ee09770bfb8368c19ca0d530fed820ec14761ff306058342c2e360c9b06f587fd43caa0e1505ba5ede698f25b79b9bc9ade612ee7b5933a85cde610020c7104e28287419a617ff046c828943e6e0af704bb82e8c1aa61fdb041d830ec3fe60c0b07058592c2d560a5b0f1d832ec139617ab064d8276c3ee2099d0b9c824e43f0608290f6c8370c168216e338709cce298f309c5050e85ffcb7720a25057b8368c1aa6083b061d8302c1c1617ab04ed85ce413920d5d1f898370c18f647b9ba00858cc92e15bb984d194482d773776104e252ee618e20cd30b82822142e3e0ba3155f576e618020dc5043a998e445fa0c1d19708799417021f17044b831ecc2720bbb0fdd8369c14ce0d970fd88799c2ece0aa1225c82714143a0e1d12d682f54e1720af7059a85fe413ba1f9d061e8267414b664b98ff99400289730e1d042e87e7465b20c15385ccd2444b5950b9846e85ce42eb60d0b043557ce618e20cd30bff9f4e4104616db0ff98592c3c760cbb0fb89cce6c5b217d2a99cc208ceeb236390b6d5f4e619a655c10bff5b4e68a121750a69cc5ff47f197539a9e482712aa730ad3064b820dc55c217ecac9cde4848ea169398600828c4194209590f62584e615a61ffb06038dd0417760c7b05b985f5c60256639853882a9c2d4e0c7b04bd8301c2d2e4b80a91cc29c4181209091bbe5f0e614e25039063d925c414120dad04388201c1c0e1fbb04bd87d5c17ae7480a81cc301c11ae09d70438995642ea56fd98fb685fb29fb30a7106e294f6418f60c070fd8826241b121e65100185fb2a7b30a7106e282a9c192e1e650bc485fb29bb30a7106e289784edb20c7b0603969043f6209890f328329c2d4e1fbb04bd8205c2d2e0a6d0bf65db661b8a0ad30553820dc5da57ad9853894544bd620c7b04388282492e162d984e283514feb17cd9853885b5c13ae0bd705dd831ec12f60dbb04838245c192e0e07043887ec4141240d9af988a9b2feb30b6d053957d663f463efeb7acc300419420d30bbacc5ffc10460a731d5685b6af6b3176320a0990c4121e4558b9acc29c43f621ffb05dd8241c15ce0be7057885dd411da0a4cb2acc354416c5455986e2953a41b4a0ba52f7498562e2b308712f4c87ec2c2b30a7106e282b4c3ffe48b12a2c834b4165a0b7f259482fcc11fe7a4904af9b16415c60c7f0f1887ec4f8a20a4cb62cc27148ea217f90f4f5516618020dc5070e87ffcaf3216c90f64831bc17e62a010f3787f5cf4921fbb04d78209c16f1579986e296c64ad320bf30f798a8042fae1fd7041b828dc17761fbb063d825ec3ff60827056b821ec178e1f07043887ec4be625e990b879e924dd320ae30f2f57a669e320a70b74cc27148ea217f92cf455a66138a1fff2a4c87bfcf4920d5f2a1487ffc15c60a7f0f1887ec43ff60bbb06e387f1c4e71549986e282b4c13e616f3051985f5c106e0bbb063d87fec148e087b06cb9dc643f614f19bf9888202ee331fff0b7799c661802484116a09f902b6331fff318c8283ce6330dc505f985c3ac6330dc5050e85ffc1b267a49240c878f4167a0ae304119f4842db61edb04ed87fcc18160e0b0bf58296c16b60c3b320c87bcc54020a2d0be687f5c106e08bf043b8797c3f760c7b05aa90984104e0ad7043d82f1cac2269e8b20cc7ffc18ee0a7f0fe69bca4157d481984e28287419a617ff0fff826748ea20a5b0b2d85fe43fe60c0b0b6d85f6c104617b3050982234133e0dc50f798a8043fae08370fdd831ec104e0ad7043d82f1cb3d30b1f34f4c300413b20d6f1de98a20c16d22dfd05c057ba61b8a0e1d056987ffc114616ff05f982ffcf492175f217485f3412fe5a290bcf50ba6f2d20ae304bf878c43f6227cd0bbc553a6143a0e1d066982b4c2ffe1fff205485e7411460c330f3b85bfc916270a935d4925a4133a0a5b0ff985b6c184608230bd985f4c3e06087f0f3a9e5a417fe764104eb9990418f617ad064b83072f2d309c523a885fe42f3d49698638829c41b8a0a1d0bff878f42e7a08230b6d87fcc2c96172b28349d90417fe7a49057185d7c12fe1e310fd887fec177609070fe385de4108a1f450ba282bc4123e16f1042c824443ee150698600829c42dae0bd705dd825ec1b7609070703821c43f625f313f54825fad7530c010538836fc91220d933b2085b5c1bae0bd705dd859ec12f60dbb04838251c1c0e08710fd882e44be62097f37549faa62fc673490baf5baa6180209c5050e8334c2ffe099d21588296cb7a21ff30be987b2c175616eb0b6d8308c3c661733363885e7c15f2173904e4820a417d2178137205c2a6145a0e2d37b8836fa81536d290fff9dca4141d6f2985aa90f8480c17729851685f341c5a63c937b8822fcb4520a9ea594c7ffc16fe17cd0716831fc11fe5a290f4f5b4a614e20ad30fff948a4125a0d2d0fd782dfc2fda0c97063d8301c13ae1fb125148257c3c620c7f0f4f968a411fe42b1061e94542b45309c50bfc9ed4294537a493838823faa4531f773614588a63ee20a4516805f0a63f6227cd0fbc5b0a69ee2442937385d0a61a8625eaaa14d1d442ff2099ea214c287419a617ff35248267414b6165b04ad87fcc18160d0b05d585b6c2fb60dab041185ecc879263c904e29bdc48ea253c98bfc82a7ac7936f7105df50f26138a0cd30569913243f621ffb060382eec18f6) (ReplayFast.packedGroup 6 0xa0705dd87eec18f6167b06dd8351c2d8e0dc705938799c12ae17d7064382e1c2ece0de70f1b8239c128e0b810519968d43ffe6a350f7f568d69baa5234b51ac7ffc9baa7a95291ac38742ffe0b430fd6984e4d06a0d0906a893c54132a1f9d14289fe5412e968358600829c42ffe0b43040494f541c326bd5278a82654114216a104a191f5612b21ec504ec9f0a2d7ab554125eaca1443cc61f0ca9eac5ffc16860be104ba5f7562ffe1f83048a87ad29bab1695047a93c52abab17e50fce5975618020a71070e82b4c3ffe16310f1882e04c7a20dbb0bdd821ec91a20a3305dd87eec18f61ffb06c38291c3d4e086705b387c5c2eae16370b938259c10e21ec5050482024baaa1eff066682afcfeaa1f9d0bfe830641bba17dd06d95fd561ad22280afaac334c2ffe63550b2987f6c18761ff30705878ece8aa09db0be9821cc1045635586698338cc86217d2aeaac5fb465c2178d352a879d482a96555850e8334c1c4609230b295a5561c3a28510b6a82b7419ba6c00a0aadb95450a25e558bfe85b52dcab0e1d0fce8285413fa16d4b32ac37fc199a09bebd2ac20fc199a0adeb52ac3874f8aa1f9d06b19b0545e224540be2aca144ff2a6c14b62ac27fc199a16beba2ac287419a617ff052d878ec1976099d0be985e0c14e647052de887d7aff2b0c8318b657e5615a6097333ca53e56180208a7164082a9acf2b0dc505699e6543f621ffb060382eec18f60ae705f382a9c192e1e6505b9829342eea6e7106d685fb2f32b0c01053887ffc2c620b8106dd9234417765a950ffd87c5c2f1a0871050485fb4141d46958f7f9ea56199a0abead4ac30041b8a0ad3278a82eec3ff608a70fd8879942c620b7305c085eec14f648d10fdd859ec2fce1ee710365c256180216d705eb82eec12f60dbb07038a2029e2b0c0106dd82b9c17ce0b810bba858c42c996b15870e82c4c824a45150fce58c563d2e0d9705cb82eec18f6097b0ffd82c1c3cf65070a28ac318ca34a1752ac8ac371415a60c072f58831ec12e62010a08ac287419a60a6b0f1d832ec14f217d3069e829ca8c2b0e1d0fd89b9949ca21ffaa50ac287443ba17fea90ac35342d3d6215860082e04c3a25324ae0ac35343cfd6c15860085ffc168609750fb38339c1776167b06dd8245c152e0b81272085fb2802b17ab0b9c5ff961a9a080eaff2c30fc1a9a163ea7f2d7b14efcb47e5373855f96e54a0e133fd851f961b8a44e504a8821c43ff6080706038381c17761fbb063d825ec122e1e970beb8321c3c6e0aa704738325c17ae1e65309c9eb9483cb0ad30fe99ca941c264971249885eb42ffe0b4304ba5eb961c3a0ad3051987eb4c5ca7ce50fce58b9618c63da106d95f396a9920b1324988feb299cb0e1d0b8987d4c3d7a1f78a272c2b4cab4a50e50fe99ca941c267c38a872dbe94dcca65650fd699d92becb1e6d3bac5bd9651c20e1ca7b2c2e042fda366106dd59d96c6ca16311d3087bf4a0ca17ed0b3d85c5c2dd96365860082e04facb0dbb0f3d82eec12f60a470b6b9b492cacb0ad33a12828cc1aa217d72e28821c2e2cb0cd30f2a976042dd67d2104398d8e2dccb0c01056987ec43ff60c07070382eec18f6097b06dd82b9c17ce09170beb8325c17ae0b81051987eb42fda16ed0589921942ea60a630bba52196162609950b265419618020a7b04a382e043ed20818b7d2c38743f3a60250f4b8265c1b2e0b970fd682eec3f760c7b04bd87fec3e2e0d170583879ec10e240d90fd8556961c3a0d9d39529809418c61fad28d29f3642ea551a5a0928f6841b66326d0b1b878dc126e0bbb0fdd831ec120e0cd704039c564a24a0870b952c29c41b8a0ad30fe99eb6412e61e730f3282a9c2d4e0c7b04bd8301c2d2e0871050485fb2e14b0a7106e2998e43cca613904388282465c27725863d95c963c8e0d97349251c963cca7b25845382a9c17760c7b0f4b96492a64b0dbb0f3d82eec12f60a473692c2e5c8b894d2585038381c2cf6097b2ae25149619a649250bff564963c8e692584eb91712924b0a0b29909aa82a24b1fb12f988264a824b0c010b6b82f5c1776097b06dd8335c1c0e0b810fd8858c414620992a512c7d4c1bae167b04a382062844b16fd0fa9831f42dae0bbb0fcb5d0961c3a0ad30519980942fae083706ce82eec18f6175718015809618020ad3051985f5c3fae083705dd87eec18f61ffb056b821ec410251510fd892d44132563c58ffd8281c1c0e0bbb0b3d825ec3d2e55c584a382f5c8b8b0e1d16a0931443ea608190fde87e72a38b0cc1050a5871618c60dfd04695fb162f7a16d4af62c3714d00a08710ffd8201c180e0a0705dd87eec18f6167b06a387a5c2fae0c8704638295c3c6e0aa7064b8251c3cca0845346296316d772170eb462c5ddc2e1e77453738543161c3a0ad30bff82d0c15321f190f598bdf2ee8b09c50bff984e410ea74450fac968141c1e0d0f0bea93114ba8a1ef73ca2575161b8a0ad30fd6828cc158a091932c2825baf28b0d090bf6925c42cda16332b228354c19460db3047b8387416320a8310e65591619a617ff0fed830ec3fe60e0b0f1d8276c2fa67c4506218370af88b17ff0b8187d0c8e094c45b0c28227ae88b0df706879e114b7094445beb08308af08b0bdf2fc283424c08a16df05f085dbac08b58812022c354c1746171eafc2c371415a61fad0bd6828cc158a091932c285dbab70b0e0f050e82b4cdb0a1fad051982ecca322091d35bc5b61692e216333ac2d6ee4b2715585847a85dd2cb0b0a71070e85ffc16861fad070493a145efa1f18b0c2de014dce20df73e428343c95094e8585388371415a61fad0704828cc15320ac5048c52a161c1e428505d1894fc1aa54285a60294482f90b09c50bff87d64144a5a0507078343c3dee0a710bff96414a60a0e090bf6925c42cda1633300091c143fe616db0fed908041b854705850e8334c14b61e3b065d8b0a41339530586e282b4c1a12172d0fd6828cc17660ac5048c825bc174637fd054c5641615a617ff06d185c0c1aa6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x785dbf16901b4d4da0e0f358e9de74df3a679d0b3b9f074137d6f9d8b5b9f074175d779d8fdb9f074187d679d8538828741c3a0cd32d8e82a7c15be17d30f1d834ec3fe60e0b05d5826ac3cb6519d06519d87410e2095106049569410c6471ca8cecb504e13a5e9d05c89b072bd3b0a710569824e42e721ed904e487ce490820a470b238251c17761fbb0b3d8241c118e0a0706eb821c43f6208d3060482024df624371065985a6411dd709d8538929d4ce9a776d04a882824181270952bf287d4cd62a6564a38ec7e74187a099cad8ec7cdcf8396b1d840085a043d020acf1ca08263c3c760d3b0ff98382c17561e5b0538828741c3a3167175f8328c2eba099d061e87e74ec3a087104a883024ab49761d8ffd8201c180e0e0705dd87eec18f6097b0beb878dc192e0bd7260e5f07681da701d360ed349410e14c1d870e82b4cdeca17530fce92ab47b4259153600828cae03b0a71070e82e4412a20a090604956943f3a0c3d0f7b8334c15a652ed0be9878ec1a761ff3070582eac141609ab0f2d9a7b4bdda0ca316709bd9418f649710fe99f362d3db0a1d0b578227c2d3e521504ce83394fb015eed8400828742e7209390fa48df7c3e72446d04ce87f2413020dc1310a54bb6143a0cd30fff8388c1a460b2305cf9705412721fab06358382c2e161f9b0b4d85fd43fea17650b56503b614e20e1d253a99d34dcda776d86e282b4c10e21ffb04038301c1c0e0bbb0fdd831ec12f60dbb0643878dc11ce0c9705eb8a78c3cca696d0fd6907941465696d860082b4c2fda497105b998b94c91a4b51230a5b9b612a20c092ad2959b6e12a1f9d058990ec2f4db096d070a87ad2d4db0a7106e282b4c3d2e0997318a82eec3f761ffb045387c5c1a2e7d310438511b610020a1d04b28359411be5fe50b1f9c59418bd406d8f3a9b6b43d2e099706cb82e5c17761fbb063d825ec3ff608a70ff387c5c1a2e0b070f3d821c4ae621fb0b6d6c3714b15a1ffb04038301c140e0e07249882eec3f760c7b0b3d825ec122e17d706438269c154e0c970b3382f5c955a1e652f1682544b9594aad85388371415a609090bc28f0b42fd95cad853882b4c14120c090bf6925c43ce66b152a64562b614e20e1d043887ec412a20a0906a883024ab4a1f9d0b7e92cb417761ea7043385b5c142a7ec50fa952cb618020ad306dd8241c122e5f3105c0832841542592d0bf685bb41ae61e732112564b6112e0c970fdd831ec134e0a67050a85b52fc5b52393852578b618020dc5070e82b4c2d4a09730519987143f3a6f650bde85bf414c60ab30b6a947141a115c2d843a9b9c4a47270a50b87550b61b8a63cd06c2823daf05b168f06f7835bc138a17f92816d6304a809602d8bff8366ce1820b9aafe6db50418016fcd8400831c4138a0c910f488263c2ff24050ade6c5ebc117e1edf0f3f8353cdee163cda7f29df94939a45ccaee6dd7341afe0ccd045f5d736cb9a0d4d05df597363e9a3dfca2e6c5c3cf39b0b4d0407567361bde0b4d0577527361b8a6315253a9e2342c621e3125a699d343cca6e71056997d3412a2087104038301c3f760c7b06438379c192e50cd326687eb41b5a0a3304b993532c99b0c01068485fb419821f8d06c6834349a9950cd856990e34c91a0973051957d3615a65f952d9a828cc3f5a56b4b3a6c2a9c9f2a0c7b04a88301c10e14b4d8fb38239c17760c7b06dd8241c180e5f3104385353679c61e752e2682b4c2ffe0b43051996cd43f5a095104388201c180e0a070fdd831ec2cf60c87052b87d5c3c6e0c970b33834242fda09e10bc69a5541b060d6306d9571361b8a0ad30fe982b14bf2a0951043887fec180e0a0705dd831ec2cf61f87057382f9c92e20947143682a543eaa08e9040c51e3612ee0c7112bc830443ee14b8d866985ffc2fa63199122950e3614e20dc5056996a343fa60ac52fca8254410e21ffb04038301c17761fbb063d8351c118e0a57048c9b9c492e20e090bd6943142e1e0ccd047756a3615a61fff051996cd412a2087104038301c3f760c7b06438239c8d2a648db09c87eb47f59788d86e282b4c2ffe0b430fd887fec100e0c07050382eec3f760c7b0b3d833ec1a8e16c706e382c9c15ce0be7048b8335c190e0de70f1b82a9c11ce0c9704a38599c3cca08453d7a984e410ea400d3b06828ccb66a1fad04a8834241bc26a0d04ba5d83615a61fd305b9925c4149a0dad0bba5a83618020e1d0569828ccb66a1fad06c0825442e220d0906608278411820e1930069a5542daa1f9d0f5e832f48fa9600d8faa83062801b0c01070e82b4c2ffe0b430bb1825cc146616330fd685fb42cda0b8d3afa825441a120de10660825d42daa695514295d7d6836a0e1d3d2a9b154ccaa673504e2837141c3a17ff06ce85a4c2e8a66f50fac93bd62c860cd3299c85ffacdeb17ef06668347af5eb1fff067f82bfc18ee174f04378277c127e1eff3d4a91dd4a9ea5f952d9a553d615a60951347a8793416e60aecb47ac387415a60a950fce97dd416e65585052657dd615a60a330576829342eea086d25ea51dd6138a0dc5056985ffc3ffe176304b9828cc2c667c7504a8959d42eea7e750684831b43f7e4175054a85a4c18ea5f390ba287d64183d4175857683132fceb0c0104608b64417d21e790b49559d61c3a086d25ea87f943f3a0a95345a529d62fae63d105dd858c43ff61fb0be3ac30041c3a17ff05a19b6d43f621ffb04038301c140e0bbb0fdd831ec2cf60dbb057382f9c122e0de704738599c170216950576831342eea0d51043692f543f3a0abd0b6a87b5413ca0d74b6dac30042c621e3105c0836ec2f760bbb0fdd8291c2e4e0ad70f629fd542d2541b58fd6922d4ad6a1fb1040392804f56956b58600858c43f1a4f64bd5ac30041c3a1ffb04038281cc2720bbb0fdd859ec3cea0dbb04d38599c1702169534aa87e74142a68b5855e85b52916b0e1d06a8821c4100e0a070fdd859ec1bce1e3704a392f54ce6b1f9d055e87ef410315b35860082b4ccbaa1fb10ffd8201c180e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0105388371415a65b6304c487f449bb24fd90f3287acc114e0ca705dd87eec1b76177b04fd82e04e0820ac10b4c58b8e14e20dc5041885d1471d16ce386e285a9418020a712bb196d8c1b121fd13ab182eec1b76090705c082b047e260c7b05538305c192e7e30abb1c29c410621e6914c982bc2b6c70c01053882bc4120e0d0705dd87eec3df60bfb0ba8836041a6175638ff387c5cc0f965638f81822ca8ac70c0105a89c98c3fa25fc305c0838341b7617bb0f3d82eec3f76097b05238219c2f4e0b97070e9fd543f3a0b952f2a5c98e18020a7106e282bc4120e0d07058385c1c3e0e0bbb0fdd831ec2cf6097b05238229c3e2e0bfb0f638345c10f620810ba3828dc17026f590b9096e8c4f221e64add1c3714a3460ad2a5d1c29c41b8a0ad320d19708ca37a0af104838341c3e0e0bbb0fdd825ec114e1f17068b828dc3cca51a385629b7f4494541a385388387415a617ff05a19dc8c1b1209890f449628cde0617ed0f8b8225c17761fbb06a385b1c12ae0e27070c859643f0a0d5905de87f4c128558a386e28387415a617ff05a1879949bb208a70fe982eec1a8e7c80bb91c300414e20dc50bff82d0c15e20907068385c1c17761fbb0b3d8291c114e1fe70f8b82bec17f61ec70b938345c1aae1747070c9d88c3cca17450562834c42e4269393faa8250aec470dc5056985a949a7a5fcd105685fb2d4470dc519c8837dc2eee7b030b529df0ce3055c2385699e08cb4825fc3063d826cc124e1f84bc11c29c415e20907068382eec3f760a270f8b8345ca5055fc3853883624b0a25a40bbe1c29c41b8a0b8524a182d449d8663c305789690418f65538b1e1c30041c3a0907058385c1c17760c7b0b3d8219c13ce1757043d85b9c1b2e0b810fba82a8481ba16d5048682b7412c54ec38600829c415a61eed07069fd0c15e20907068382c1c3e0e0bbb0fdd831ec12f6086706ab82b5c166e087b1040828dc17020a3305509550c2daa1773198887a4afe870c01070e820c43fa25a4105c0831ec1b7617bb05ab85cdc40660bbb0fdd8219c15ae55430bb987a4c2f7a33110b6a5550e1c3a17ff05a18350c66220dbd0b6a5250e18020a71070e85ffc16865843269e87f9c102e0c17050b82eec3f760c7b0b3d8241c1a8e0ba70633837ec11f60ac70f2b82bc412321751382087f44158216c126c15610e18020a71070e85ffc1686458306c487f44aa7217ed063d87c5c112e087b0fd38299c17761fbb05c08351c118e0a570fa082b042d82091926c1c326413060d9d066e978f28b070a7105788241c17761efb369c5c60e14e20ad32e4182bc4120e0d0705dd87eec144e1fe70f8b8345ca5064d3d0bf685bb43fa61f84a941c2b4c3f0a1fd304d68a9b2b9070a7106c487f44d1065a41063d8249c192e38a30fc25a20e18026f030bf687c5c192e0bbb063d836ecca056f038569826cc9a7a1f85070b825ec1a4d7b038600829c41b8a7f81228187994114e0aa705dd831ec1b760907057887f44ca076ff105c05140e14e20ad304228262415e20907068385c1c3e0e0bbb0fdd859ec12f60b7b0f7d87c5c18ae0d170ba3828dc12326dfd0bf685cb49cba1eef0bb79b4e4135a0a331b0682ecc1bde09c50bff82bccf05a5ffd20019b0f419dd400384e285a141add5ffd8bff87fdcd87a1f03061185b6c3db61ff3060585aac14d608bb04598314c3d4617931f4782c7adbfb75310569537f614e21ffb04038301c140e0bbb0fdd831ec2cf60dbb067d8241c2d0e0d470b638371c3f8e0ba7057382f9c3d2e0957066b85f5c1a6e177b04638389c1bce08170bcb8295c3eae0aa7064b8251c2cce0af1247e85ddcc8f948fd86008387415a60c31047685fb494fa51bd04d68868c14664cd124be8f88c17020b510ff2935f43f3a7ec11ec887f84aafa0add060c535f666220a950b6a555f61c3a1f9d3f60834a42e3217fd041e525f618020e1d048c87c441b0276f10b4a85f8411260c4d0fce830342daa16dd066e832643f094a7d86e282b4c2eea7359269e829b4189a1e650fe982a54a8fb1f450b49591f61b8a1f7520de823d480fa487d86629ad043cca607da69e85fb280fb0dc50569824641bee43bd26ec879949fb21f450f59985743dde4abd04e2837bc13f20b6ea1dec37142d4a4d3d0bf6833b413b22883070782714957a7b3d0bfc827e4163d71bd8bfc85c7aa37b4dd904d693f62837b0dc505698ce4411ee0cc535a08f88c40661e650bf687f4cae7a4d3ca55ec30041b8a0e1d056995d74190a16a53c6e92cf4f67a09b30f76934f41466573d0fe887e241bde08a1206e85b5413b23311236e87e7415ba170cab9ec300417020b51249e5ecf61b8a553905c2837ba967b09c506e285ffc15e6753d269e954e4170a565ca69edc8c415a5753d8569920f4887a0a332a9c82ecc2e5a6e3ca49ec7f942e1a0963070e8367415ba5e3d85ca85b52dc7b1ff7070e85ffcd87a1f03061185b6c3db61ff30605822ec11660ca3131b85c34187a55d4b61ec334c2ffe17d30f1d9a144de81443d856985acc13660b0cb41ecb5e41bb5483d86008387415a60b5104ec82e043fa246dd0fc287f4c2c6616b304d98a20c2fda090d0b369ad042fca1f9d061e93774ddba51dd0bdf53776138a0cd334ee9bd042fa6164504a282fbad3bb09c50b2f831143fdd51dd8bff9bb742cbe1fef0f7193bd2ddbb0cd337a085f4ca4027d393bac51b7618020dc50bff82d0c170a20331e89954e419da0b11045087c841c1a16d506bc8cc443d267428bc6ec27142ffe083f0f6f85b7c15e658813bae503761c3a1fe5046a85f949ebb50650fce5dd76169a4044abaec27141b8a0ad30bff937643cca4fd90b1987d14198a1eb3048c98574b2ba083f0f6f85b7c10be0af305a69b972b2bb09c50bff837bcb39a0af33ac258576180250c5044c823042fc16e5dac408b00a9cbb50c511fe85f82acbb59cd27405997614e209c50bff823c42de2542d0479833cc15e609250b9282294b85a6e713c2e85c3aa8bb0e1d066e837741831) (ReplayFast.packedGroup 6 0xad30bff887443f420da10bf98202c12160b0b145087fcc18160d0b0b8583344175616db0b3582aec1b560d5b13b68a3241b8648cb068185b5c3dae09d705dd87eec18f60b270f4b85f5c3c6e0aa73885828cc2cda17853600829cc3cca0c630bb19b62c3d8948cb8bff8370c1a060dc5050e82b4c2ffe7b252ca5831ec150e0837049b9c42c1466166d0bc29b00414e61e6506518378c687a099d222885c0c1aba16d92d0282e442e71594b8f239bc2ad29716510ffa5252e18020dc5070e82b4c2dae0dd705dd859ec164e1e970beb8251c14660819060c85e143cca1ec52925c25a41ad25bb2a125ca04c15a57c4b86ec85b62b8970a7106e285ffc16860b0704e382d5c15e2094306628796290977d8b06e25c12e2dae0bd705dd825ec1b7609070703941c29f170c7104e282a143ee20b6d3fac83344e1160de332c55ce2e1c3a1e4706cb8adfc17d17d8bb8858331440656d8b870e87e745a820d6925125962e100209c50bff8f4c419a20aa50b44828441302520b0fe48314417b20ab10fd082904192a08dd0f5a85c0c1ba96a8b86c485bb2951717ff0b259742c3fe617031c095f22e17c65c8b8bff8310cbec94c8b863d9c42ae917090705839922e17760c7b3f855e22e69820af0ac45c990465326b0aa445cd9b411ed708b850e8296c133a0de3208a5fc2e148e16d73785c365c8b894f0b867b9dc2e19b20dc4ab85c287416da7f59048882cf42f696b0b84008287411920cc9112958c2ec78a6a0b0fd85f42e14420d10ae85c28742ffe164b04a587fcc1c1616db0f2d9e502b2171f1328a85a42e138a1645043c5c42e14e20ad305838325c106e0af117e685fb29c1709c510a085a143db63c633d05c2874d8161638b505c29c41062271133285482e17960a6b063485ee2f817087918e391142d817175d049c5302e143a0cd30bff8254c1aa61e5d131b85ecc1b85480ba6f982712e017082918b35402effe60dc4b005c218c3fe9400b867285d52ffe70ad90b4757fce18020e1d043d8791c14ce0d970fce8eff413fa1ed50f4a821f417021ec10ff450fce138a1f0f3af9917cc9be7172538795d7ce138a16b10592826c28be717ff0bc58212c18961ff307058342c14b609db06f591112bde709c506029ebca9de70a712cb982b4aade70af10fe882e028de71e9505c05ebce7a326f211fcc5abceb4e608d2a579c29c4737a32bd25b9821c43f620c7b05838325c65c2081d05048362415e178f3854a85a543f3a081505c05c3ce138a0ca51f56878ec60327600afb9c29c410ce0a6705dd831ec120e0c971970820742f5a3e0ca5b9c365c13ae5e72a9b9c7e74c6e70a71056987a5c1b2e0bbb063d87c5c160e0837197082074b2e717ad05d68ab8415e1717398e88f472a2e70dc905e4826043d52099caf39c3874b4e64bd1046987b5413aa17bd05ee87e72b4e7289d070e5a9ce2ca21eb0a539c287412a60d5305718ff3284e70b5d04ce5f1ce100209a10bd08260298e717ff229287c0c8b41647384008356c753a170b04d085e8457397073870e82b4c2e260d133fd9c7e7418c60a32b7d9cc244d6a14fb385a685b341c5d57b38600838742ed20b692dd9d0a243f396bb3aa8988274eb66170ea9d9c31c42db61edb0ff98302c2c961f4b16165d6ce138a17ff0579823d4bd6579b386118208c3e067d38a4d9db7f43cc971b38be987c0c3d4623e4a0d9c2e7c8a260800af59dfc4c1a1e45930bbb827142ffe47d3046c82894efa61ef70bfb91ccc111a0ccd057b82e8c1aa61fdb041d87fcc1816171b04e585eac19360b7526c982eec3df61ffb043882e442ea21ff50b9c85e0419ca0828a399c2004143a17ff2ee6944cc15ee1f370407968cc3fb60a3b0ff98342c1c2a17f3052d837ac16aa1e55057283394c0660980a899c287419a617ff06018280c1b8609db06cf8382c17463452a319d68cc1c2a4232ad19c334c1aa60953368087a8cc46708e31b4c508ce10020a1d0bff87f6c14761ff306858296c15160deb0f2a82d5411ca1f650530980ce133a1fc1057187e0c7c316fd38be087f0414f177d3861f83334697e089ea3e9c2004143a0cd30bff87bdc9da65dcd3f69825941aca0d3f061f858fc3caa28a30b75837ac18461ff30685878ec14760d5304a9878cc66257ed3ade68383cf6a26750a769c30041b8a0e1d056998c5494ea5d53170889b4c40d60c7b06038791c10e21fb10f18858c4be620b81048387d0415820bbb0fa387c5c183a081d0fb6828cc2c6609b30f59879942d321eef0422826dc3ede7d53054f8297c174626912faa821743f397d53866692242baa708010600829c4143a4d9305dd87fec148e0b670ff387c5c10e21fb105c8830c43c62163105788341c160e17070fdd831ec2cf617a70bf3821ec2dce0d6705c085dd43e8216c105609614c12ca0b65061f8227c199a53f8ac29df64cd8aa0ccd070e82a7c14be0ba32c608594c2ec60ce30b719ce4c4d221f9d06ca9517462da1eed04265ce4e19a65de30f9f858cc99817d93b7b882a7c2d7e502ca6c9c29c4120e1687334982bc28b2709c5069285fe413f235a30b8f8227c14e26893063d82c1c130e0af1334997734b9f16693860083874186208ed0fd89cd643ff60bbb05d382b9c17ce0cd70bba831342f7a449304508365289270dc50fc48b984a8f96893860387ec481265dcd0f1882c7a812749913a9c5fc4e10020c7104e285a043d020c910f4885dc43e9e0acf0b2783334c6260d2537e658c4e138a405105128263c17460d5311318bafaaa27097706879444a8a277d010f1c5e44e1c3a1e4706cb8fc4cfeaa2b7ea889d004c5c220c7b043d837ec2ff60c070fd38299c10e21fb13a098300414e20b512d2082e0415e20aa1048382b5417760e0d39005d04e2ea20c0106c085b0477fa0ad505ca830c43c625f31166d8edf280270c010538821d43cea4dfd043887ec43ea24de30618858c415e20b07063d821ec8a120b80a1f1c5f4c19c61652aef1c2b4c14da36e2a6f1da88c9746456336719fe04c5c6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a0786388287419a617ff2bfd923ec3fe6178b0bb585b6c184608230fc18310c133a1e5b06ad8382c2e16094b069d82c2c7a6217d310e882ec41b62173319ef8fa42aff717ff2dfd91fee8a4a0b0322d056fee43a26cfab5fdc2874f3f648fb0ff985bac8bf621d12efdc202c16160c0b0b858346c1ab660faa2fdcb94c2ea979fb850e8334c2ffe091d2d7d87fcc2dd616db0fed8354c15461e5d05ae8370c2eaa0c431b1b88742b5f717f310e89b3ec13d60deb07058342c13b60a3b26055b3ee100217552f9082d52a9f7091b247d8276c14765bbb26055a3ee1c5a63c4a47dc287412360a5b307dd6eec133940fbbc5d9d5eafef70a1d0bff85fcc10160b0b0ff98302c2e160a1b068d8356cc2f54b7b8400828742eaa0b550fb282394d7755d7b8bff916843e06457ababdc28749e766d3b04ce515ee19a617ff050592854d5420e0b0bc198642c2f75bbb21d5505ee105a2d413f1d579ee143a0cd30bff85bac13d67d210ff98382c14b61e3b04ed9c9ee184617030f819130284f716eb04f5837ac3fe60e0b06858296c3c7609db051d8254cf776487b850e8334c2ffe1e3d0fb19c6441b855fbb8400887442eaa0b550fb28239444320980bdddd302c13395bbbb65d85ffad7770d1539dd52eeeccba6bb2b9ddc24545b0153bb870e8241c160e0bbb063d8291c1b2e2d412420820641c523622bcddd54e415e159bb8bb285d52d3772d41309d526eeccba75b2b8ddc37143eda0ac5048985dcafd7717ff0535859ac3fe60c0b0b6d8596c12766940bd5dc382c13b674bab55dc3874bfe617fd0fee82752c5770c7b1708823c4eab6424ab65dc7e0c122a0db4ba5dde6cc2ffd54bb86e28341495e544bbb32e9544af1770a1d0bff902ec18463f9904ed87d74539940bb850e825741aba27fd0baa53cee143a473b049e834f46fc1473b850e85ffc10467d2104ed82d541c161f3d1b8850cee9de6081cbe9dc20ac739a3990b69dc200414b60d5b0ff985c2c3f9616eb0585827a416aa4c71114e544ee84960af0b09dc7d4c82774e3b04695f8ee3ea65a3b04695b8ee1aa256f2a71dc387415a6091305899feca8c77087b160995c92b4770e1d05698598c14c61f9d0709828ca847717ed047687db415e20a3314f18298c5e21643b86388271414b61e5b0ff98382c2ed6094b1e988811280770ad33bcd87f4cb7b56fdb863885ffc7f4208230fb885b6c122233e0adedc29c41b8a17ff070787bdc1a1e17f70f9b825dcc0b6755b043a879d43fee635b0f819c76cf64a1ffd236d5c76e1b8a0ad30b5282b1412e64bd1063d82d1c198e1657041b9096a8db71e65064283614121209c5056985ffcfaca5725063d85bec168e09c7064b820dc1c324aad0bf687d4c1ae616d706eb97f341776167b067b87a5c128e16432420820643f8657b30b6d8376c2dee1ff30685831144bd1635b866985f4c2e76170b05a58f4c4fcb5755b853883714657a4b73063d82a9c162e0c9719708207412121f6d24d95f96e1b8a1e753d9295c9418f616fb05a38331c138e0c970b2b820dcd8b616a505629096e92e2091932c2823dad8b70a7106e282b4c3cca0c8506c282424424a0e190bf6833dc1ae65fccb02dc3714672208f73d9282b149f370d850f325de6e138a0e1d066982b4c94d60875070787bdc1a1e177706fb85fdc3e6e09770f3a87fdca5360a253d929f594ae4a7c1b0ffe831ec3ea608d3058b820dce2160ca3051985bb42c660c63058985f4c15ee1f9d0f1d85944af961e96a94dc287419a6649b2a4d85f4cbe726f41048e990c2a937489b05695926e19a60ad3053e9c26c2fa6489b8b199e1aae13708010638878ec12760d3b0b9d87fcc18160e0b0b8585e2c2f96166b0f2d82d2c4a3a3d310fb8931acf64a7d652b929f06c108a0c7b0fa987c9c162e710b0bb185bb43e260af70b7b87b142ca20cd10f4c82ac414f21fc11e1e5586e19a609d306e982f4c176616d33e35929ac10ea0bf70f9b9506af83716d706eb82eec2cf61e972dd55506e2ffe177706fb85fdc12ee1e750ffb8310cd8d60ad320f59e1ac1b8a1fad0bc293bac3cca0c7106e285ffc3ffa44eb0f9c85d14cca23391067b831ec10464a8b2f9c82c5c192e54c90b6d87dc4111a1ff3048d82f6c1976570b0609507ae15a60a7d2c35993ac14654eeb870e8229c194e0aa70b5382eec3f760c7b04bd8245c3d2e1e3704eb92f442d2e62e50bf687e74162616ecb275d75ac89d70e1d3d929f594b79661c50fa98234cb2960a63063d82c5c192e710b2a6482e3416261f9d0f4b823dcd6d70bbb052387a9c10ce0c190b6a828a414295d6bb3289ec94faca0c7b058b8325ca9921f130fa985b5c1bae0bbb0b3d87a5c128e4baabf35c31c42cb61e5b06058382c3e56094b069587dc4143209110fcc529ae84960c7b053382fdc96e617f6be35c2fdc90d66c6b8422931ae1b8a0ad33d92879942f0a786b8519961ae2fae648b041b521aec0d677252125541ae3ea275f2b035c21d4c75616d704eb8375c17760c7b0b3d836ec3d2e0aa72dd5c251c5a824babade592104a75757b3040c58eae3e6e5daaa1d5c26742e063360aed5c37dc1b8a0ad306749ec94b2960c7b0f9382c5c106e710b0519859b42f0a1e6504bb827141b8a17ff38558a324c5561eaf0ba282abc2dda1f590f898d6b4b11562abbd959a2ac1b8a17ff0b7b85d146722236d04118276c1c16084b3b155a2ae138a572b0bff5c2ae138a17ff0f9c87b143d32177714649ecac8656572b8f928f4c474da0822bd95c29f44eda1f530b2d85d8c18160abb053950cae10020c71289587fcc2fe6164b0465887443ee20cd10b4482b3414223bed04c0544ae138a17ff0bc585b6c10460a2525e59d8ae15ee1651056682ec28c570d5b188e85c2cd4570b0b10e8528ae14e6622b180c832eac45708010638829cc157616bb04dd8302c1c16170b04058792c3d561e6b056587dc419a21689053c82ac4d2160a210b6c83144130157cb85dd87fcc148e0bab1c0156f2e2dae4e7124a552f2e1b8a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff06d78237cf96e09dea35bc37dc956d7ab786e285d249916463aa55bc5ddc3ffe7cb7050758ade14e642b78b369212af96f0ce90f7b9fcdad96f0ad90bb7532de143a17ff0b75827ac1bd61ff307058342c14b609db051d8267477920822bf9bc25dc1b8a64d70f50827dc773a09c50bff835dc121e0b0f045b82fdc3eee46370b8782bccd3ae6c373c9b909842e061f033bb0964e2f26f080104e2828941a4a0af70bb282e8c3caa0d530410820ecb9ae0c0b0420831048029463786e282414e46e0b770ba49075ae46f09c510e8975ec114a7436be1bc334ce36617feb61bc2714180a74d6ba1bc2714143a0cd30bff887441b421fa10bf98202c14160b0b2ebd87fcc18160e0b0b8587d642d1616eb050d85b6c1b160d1b069d8356c8dae1f650fca826743f060dc30f81828d43faa17d33fbd87ad416da0d10b4ebc2714bcf60d25270b5475e10820c410b9c5075e1b8a0bf30716918ecf64a748b3eb28303ce62d46d78f2a828742ffe091504ce85c0ca22e0cb506e150b5e1802524b070e5735e10020a6115ae82602e9af21d13cfd9c21ac9af09c506e285ffcd62e17590fac87c94114a0d252c4b93d5c17e669570b8753d5e1b8a4957070282414d6ae0caf270b92dead6af59570fcf9555c96f616eb06f587fcc1a1617f30b258312cf4ad555786d88d17418963f912fdd5655e9c2e7616b4abd385cb3754957a5bd85bac1bd64e170ff98342c2fe6164b06258303c161e090f312b5195e1b627a57b42b82ec2b4af0c01053887ec410e27e31371d5895e13ee08b720cb5f15e143a0cd30bff8218c3f46099d0be987e0c3cda09e305395a15e10020c710fc88314450516057a31d9f594e9164b16afcbc29c41b8a0b0705a38271c154e0c17058b8325c16ae4d9721cb82bc4c72f0cc535a050e5e14e20dc504788361493654d9786e282b4c909617ed0fe982b149f360a6cb4cbc21ec535a6216b8cbc200418e21ed11a645065e1aee0cf7047b82fdc3eee170f234b9125c1b6146978bff82d0c16ee0e2d231d831ec160e0aa704738305c162e0c9704ba9185c874e0bfd1aae5125e1002471706385625e10020c7106e285d2416ee59bb0b75837ac3fe60d0b0bf98592c18960db1238bc2ec410a23bed14145ac5efd424b7aa58bdec94e62f0c7b060b8325c8c2d431786e28334c15a617ff068187c0c2fa60bb310199212c146616a50f768298c1b655117863885ffc2e063c4119b082fc42dc14e17a13d82872ec2f17552fdd87d94e10d46178600829c4582668fb332e87ec4fc6256f2b10bc36ec3cf60bbb04bd85b5c172e417aba0bc33a412ee7816b20bc5b5c172e69babc0bc27141b8a17ff06bb99f9c19f20e05048282ddc2e1e0af705799e7ecc97248fab3f3c27142ffe0b4327b385f5412ea08e7063d9eb9c2e1e0af334f385bac13d60deb3f5087fcc1c160d0b0692953ead3cf09c525bd87a8491221f25069299b9c16ee49bb0be682bdc8c66080eb373d7eecf3f65b06bd73c5d94f9ce17550f2a87a841c2a572505e68203af9cf09c5066985ffc2dd61eeb04f59fa843fe60c0b0705822943c7648fb070d8276c2e063c4106e187cb4e0014f67840082714834e16eb0f75827ac1bd67ea10ff98302c1c160d0b0f9282294144a0d2519c885fcc2c96091b042d923ec3d161f4b04ed8312c147608f72ddd821749816170f32338874417620db125338345413020c51057b5299e10020c71066987ffc136a0db50439832243ee2176d0bc88e3b2c8cf0c71053882ddc1c5a463b1d30831ec160e0b1721d38b04cd1f6665d043887ec415e20b910584836243fa21f710bf6988542e5a1781123450e9e1b8a0e1d06dd879ec1776097b0b6b82e5c5a821f9d0fa98384c16262033242583314dbf941a784e29529c1a4a614724c882714f54e66a785bb91a9e17f20af6bd53c20041c5a463b063d82c1cdd8e09c5347d9f59410e21fb12cd882be415ed54a784e2828742ffe7527067982bcc114a3ead0b879851c12760d3b06058382c1a361e5b2ddd82674aff66cfb05bb87a841c5a748b06729a3ecfaca7d81043887ec4be62080eba93c2714143a0cd30bff9a51c3e4a1fc505128ce4411ee4bc70bf98282c12165b070ff98382c1a16085d0b458226c2db61fdb069d87c6c984e170f06a987974b84f0aa338008370a984f7fc705bb838b474c2463b063d82c1c138e0aa72005820043d427e8127635ff1e19ca1e55070a82dd4cf8e600b057b59f1e2ca20af6a3e3c2f841a117bc7853882b4c3d5a423aa5e3c2004f68e45c710e896fec2eaa0b55247d888643fe609810bc58c0aa8b8f080105bb838b48c760c7b05838271c154e0c97314393b1cdd8f1ea13ca353b1e18e20a7106e282b4cd1f67d65332e821c43f6259b1057882e44be620b0904c4836243fa2080f0f32880cc2fda0e1504d985cb43caa5671067285d8c2ce648fb1b2187fcc2cd6174b060587fc43c961f70bda3c5c3cd7f60b7722a387a84937617cd0407838543caa0ce5247d87fcc3fb65a33057b5151e100279478baa96a8416a96947bd039faecc28e414724c85851e8c0e5b06a0a3c287419a60ad30bff82ddc1c5a463b063d82c1c154e0c97041b85cdcc50e504705aa9b3ec122a0e1504ce94a44101e1e5b05c18590c18860e0b067b834ece3766930a823c200418e20a7104e283714143a0ad30bff87a84d1f6665d3eb2821c43f620af105c8966c43ea25f310584826241b121fd10407879942fda6215070a8f8b4190a09b30b9685e043caa1f832b38826042ec60ce50fe0829e491f6099d041287fcc3cb6174b070587fc44001628784009e21c3f020981068a8795419ca48fb0f7087fcc2d157887840085d5416aa1e4118565c21e143a17f3050582c2c3fe60e0b0b8585b6c3fb60d3b06ad8254c90f6099cad83d77ec14396b07840082714143a17ff0b7c9581c91f61ff30fe585b6c10462bb10fc1826742cb60d5b060585c2c2f960b0b163e85d5416aa0d1504c0859a416821ee8ab03d181c58fa6cfaa303d1fec2ffd) (ReplayFast.packedGroup 6 0x6b1f870e82b4c3ea608d30b599c1cc14664077070e836742fba08e90bf45947eaeee1e64a28fd5cbc1389791f8bff829d4fd42611ea48fc206485ae0c18a88fc58cc2fa5611f84008287416aa17553f37824541a824a2eab0fdedbc8fde0b550b5a9b33ab43f6bef2f775a87e1b8a174514565c87e43a26b4ea90fdc3bc19a5621fa1909f5ba843f080106009e07c17020dc105b4826043ef20a5128355e07e100217813257826043da275f2a80fc5b6c3fe60bcb071585cac2fd60dd528488245414323760a3f7dedbcf99e6b06adf7c9fb4fcdd6bef86d08874410160a0b05858302c1c16170b06c58346c10360d5b06ea831c4143a17ff053a9e7ecf1dd71ef86e2834142f6161ef84e285ffc11b2456eaf77c200418e20a1d0bff829d4f3f666cf0ff98262c2fd6091b052d83754133a6bfb3eea8245415120b550688837ac184236eca277d62bc75d978ef84ce9afecfbaa0a8906885c3be2fe60b0b0ff985c2c3fb60d5b06a9904045ed1776f860087ec4e2b20ca104745edbe143a17ff163e9581c16166aa131b7c5c2c3f063fecbeb7c28742ffe1643123094a44d9f627231f56515be143a17ff053a9fa84ac0e0b55369d9b282c2df0b55367d9b282fcdf0801050e85ffc14ea7ea12f9795fece7760b54bd37c27142ffe0af32fa7529bef69e4faf20c8549bebe9e0dceb137c334c1aa60953253985a8cc4654c6fa2378287416162129100e511be143a17f3058587fcc2e1616db0fed8356c12a60d5318ad8797444914faf850e82474122a4cb705aa51ebeee9e17febdd7c5f54e85d5baf8638835542dd60deb0ff98342c2c960c4b3c3b576be2e7a0a68b6d7c2714194a3d311d369dcbacb5f08010638878ec12760d3b0b9d87fcc18160e0b0b8585e2c2cd609ab05a587ac414a208510b288dd743ee216d90fe08fcf2e55f21d10bf98282c16161ff3070585c2c2db60d3b06ad912bac95f16510bcf512be2ffe0a753a07562be2dd60deb0ff98342c2c960c4b30c7502be138a269d231557cbe2ffe0a753f5091b3aee5f412f0bff55cbe194a3ead0f1d834ec3fe60e0b0bc587f2c14167bb6b197c37143ffa09050fa9574be2d421ed4b697df8bc1b894d2f8bff831d4baf674bb0b6d8276c3fe60e0b0b258212c10563d313ddb504be18ea74babf17c24148e495e2f84c482bc2dc5f0a51114c9c8bc143a0d5304d185a8c133a6001158c528be133a722f852d8796c3fe60e0b0bc58252c46316c2f909192504d155742f8bff859d48d6d642f853a917ca885f0801063882714143a0cd30bff8ea74d59e09810f6885c541b62178b0fc58212c18961ff306058382c1a16164b071585cac3d161f4b04ed837ac14321ee106aa83394133a362105d482f0c579a22530b9982ccc3c8a352d0fb85fb3e10f61e4706cb921045a8242d7040c59b3e2dd645faa367c5ffc14ea0d1505aa5ab3e2fe60a0b0ff98382c2f16094b30c75f33e16aa0cb53667c2454a5214ccf8400831c4138a0ca51f56878ec1a76173b0ff98382c2e16178b050582d2c41e15f4f8bff9ed3c14ea770ebba7c29d41c2a7ea105aa51d3ee32e0db0bda7c5ffc14ea58c0b5a7c334c829e7ff706a98b82c3d4617d318df9b53e1a76173b0ff98382c2e16178b050582d2c8cad694f8bff85f542cea1f373e5b5853e980a0d52a0a7c27143fb6163b182987fcc2e160c490bf98292ccc017a4f86698a76c76b60c7104e28334c3fb6083b061d858ec3fe60c0b070585c2c2c9616ab0535822ec3ed60a4b1e9891e3c2fa61645067182a94150a1f71066887ac4f8960878a3c7c31c4138a17ff0f5185a143e0608b30556988a2871f09c519bf87a8c2d0a0d530fed820ec18761ff306058382c2c962efea4c7c2f44112a098ca8c7de734811d618f9e989c5ca831f1761055b5fa3e14e20ad305838325c6582092d0696837b28d1f0dc507029543ab51f0a1d066985ffc3fb60c3b0ff98382c14b61e3b04ed9c9ec1045748f8600829c410e21fb138ac8b18cdf620b810584836242f022622a047d6304ee1d7f0f86008387413aa78f30f6a5dc3e1aa616a304d1964e28e1f0dc5258787e94941e32c0a587c37141c3a520f2f078219413fa17fd29b95b43e1b8a1749070287ec2aa1f4c0f225d5943e14b61e3b24a05e43e18f60aa7058b8325c5c2247b7040e9043e3eda4396bf07c20dcd41d5e0fb57b9addc540217d7041b82eec18f6086706cb9a5dad41f2a01233b5283e120e56f705835483ed6ee4c0f233b98dcc18f60a6722bb5303ebdee0dc4ba07d2504d541540fa31d9ec94e91668fb3eb2831ec3f620871060b82c5c192e5730bffbc296c3cb60d5b0ff98382c2e16178b04a582c2c8cad5bf7853882b4c3fa60bad354585fb2c7ef0c0106e283874180e0c470f238365c13ae594b28a887ec43f3a08d3066c85f743fd20ca104bc823a2fdef33130f2957bde14ca2a010beb820dcadef0bbb063d8219cc0ed7af78fb6823b4a2756af78f3a98dcc8cee6b77063d8299cd2ed7cf785698234c3ea60a631e165d3de14e20ad30fb6823b414660af105319b00291ef0dbb043d879ecf5620bbb063d825ec2dae083705cb904eaaeef0dc50569827cc2de60a32adbbd79dcd6ef087b1a9c831ec160e083727798cb82faef0cd30b6d8276c3fe60e0b0f1d830ec87c54577870e979dc9a72697786008387413aa1ed506f282f948de61f9caf3bd3edc18016e778b258934c3fe62b52ab3bc29c4160e79baa33bc2c1c192e0837219d8cb8294ef0cd30bff8246c1a361ff3060585b6c12767fb6a63bc5cb42fd9747785698325c106e24a2a23bc299cc0ed787785d88cab41b61687784e28334c154a21251948581ded5763f12a03bc384c3f397fb784119594418456fb78556822ca9f6f096105b082e02af6f1ff3046d59ede12260a32a3dbd092c5c217bb7be39827a4c36e0de8a5dbc28742ffe0ca90b218f20413397db786dd821ec3cf60bbb063d825ec2dae083705cb969ccbfa208d32d1d938ecbf2d61b78400836c417620e2104a0826029d6f))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd3b0b9d87fcc1c16170b0ba587b2c17561fdb04d582d2c1aa61ed90fb88368c3f22335b13307250619a60ad30bffa29043fe61e3b065da19041aa6083b0605822ed2c8217d30b1987c0c11660a330b9685fb4821e5676cb20c5ffc17660ce3062198adb0c830cd3057b87a8c1b4617d33a0082ecc856e4704c520c200417561fdb04a98354c2dc60ce3762085f043e6216b93d2fa71062c720af6f620c200419a61eb10420826043f82a4410be98a76c15eda441850e82a8c3d46339d04ce6e1061b8a0d933eb29617c3ffa0cc5367f96bfc406617ed26cb98cbc11a6091307098283482f61e9704cb82eec3f760a47043385e9c103216d504b482e53cf030c710538837142fe6080b050587fcc18160e0b0bc585b6c3fb61f3b06c58206c1a76b9810bca9a53c1b421ff706ea9d05c1a225a1f058487c242e1e1eb12b929d22c17220c7b057882a1c2f5a0d8523e36e6061b8a0cd30bfb879d4f2261ff7063d82c1c168e09c705538305c192e0b57041b824dd7502170f0ffe9f6dcb0be5aff06629b3fc11a620330bf69365c19460bb30b9690c5c43c9ba818669bc2042ffd9a8184e28334c2ffeaa010bac87d643e4a08a505128349467221ef704bb82fdc3eee0b7706878383c11eec0810bf98282c16161ff3070585c2c2dd616db0fed834ec1ab690810bfb879d43feee5010b87bc206e10e0d530b819709b21030a1d05aa9002cd941c0818400831c5b6021795267f9eebce33e1ff304c585fac1baa74175d80837ac1a160c4b06d8830843e120d10dd80d85bc1439db018bfb879d43feee501369f85c3b160308010638a340417620db10b6883344130217910fb88592c3fe61fdb04a98354c2dc621d6c680c292c2e16163b04a9982fc1aa5e50186e28334c1b261ffd3edb979dcb5fe5cff29dd9ec94c65e08d3063d9617c19460b4704e38305c192e0b57041b824dc198a6cff2a4082bdc406617ed26cb85bdc8abe0bb3048985cb42fa643170407822cc13a208bb1189836c3540308010638ab00419220a910bb887d3c159e1f0f240590fcc2c9e75f30f3a8212cf576094ed600c383c1a1e5f7f6c007d0063fee1e750bfb9887c16aa0915278594a442d6a0cb520d376006143a17ff0f7b82ddcbbfe7ea1700082c2cd542460731b778006fbfe17f70f3a87fdc97fe1ff30b25878ec7d5a74bb04ed8382c10964657057b5affef0be5fd0a5ffc5b6cee5e3ead22af82bda87ff770b2d7f5f7fed9f6791eaeffc2714194a3d3134558592c12960b4b0ff98382c2e1616db0f2d85cec928161ff8bf98282c16166aa10ff98382c2e1616db30d059bfe3f120af0a37fc5ffcca1e0822ad7fc5b5c1bae0bbb0b3d87a5c128e491ea17fc2b7c9d6e16deae7fd79dcf2256cffb1cb8371299ff0a5b06ad87fcc2e160b0b38cf5e3fe3eee1ef7387f5a3fe1b2e09d735795c3fe12ee7f7ea87fc2714180a4d3f0f585fdfefafe5f7fa1bf82ddadeff577f063d821ecdafd577f85538325c65c2081d2dbfc29c41b8a0ad323db8b84416e623e2a1bfd1a9c13897d7f86878383c9afd6d7faf3b911da9aff557f05bb5d5fe15b20bceaabfdeefc3d4209c50bff82fdc98fe170f0579959fc2eb208f73c87911dc2fee21d13e2f82bdaacff4c6f10e885fdc961e1ff7363f831ec14ce0d97203f97fccd4be081504ea5b1fecebe487ea63fde57c91167b5f2b9285fdc18f6694f3f0787fda90ff09c50bff82bccb51e770ea03fc300410f61e4705338365cd5760b81352f974bc3fd17bbf860082714817e17590f9282294144a339137cf82fdcda7e170f3daf85fdcf75e1ff731b99f83c5a820c7b05e38309c13ae08d3065194afc2f020a5105c082ec412d21f8b34af8302c139217ab395fc5ce415ed52bf8400992fc2f160c4b0ff98342c2fe60deb236782602c97f0bb106d8821443ea2365d1e8e85bdcd33e080eb05fc5b8c411d40bfa49f82714143a0cd30bff85c3c15e66d3f1e988592c12960b4b0ff98382c2e1616db0fed8796c2e76235ab69fdad3c15ed4d3f8bc58292c5bbe1ff30b85858ec1aa62edf131b524fe138a0bf732ef83294104a0e251e988592c3c96094b06a582d2c3fe60c0b07058342c2e16178b05d585b6c3e5609ab0f2d82cac2e76403f281f8f284cebe0c7b3caf8299c8ebe5e7725b9540fe9e16795f37ef500fef2be77df27859bf7ef6be6c2f0bfb5df7e7942675f063d8365c13ae2d4104698328c15ee0c5104d885ce412721fc91bef828646c420ab905cc5977e18e209c5066985ffcf2be0af7384f9ffdc8abe3ead2baf85e2c3f16084b0ff98302c1c16164b071585aac197617ab04ed97d7c7942675f063d8365c13ae2d41046987d4c194617631c7f82f14150a16850fb885f4c14320a432b008ebfabebf17ff27859ed7cc85e17f6abafc59441761675fbf07896b28ebf7e6f0bfb5ed7e14e25e77315d911da96bf0c7104e28334c154a2d01054285f4c3ee20d6d25155d57e1b8a555f856c8336412dd455fb6a7878eaf2bf1e7b1c9e8d572d2bf313d0bf45257e3fb6163b0ff985c2c14d60a4b392f91142dcbf09c50bff87c0c2d0a5f58b32fcb00c3dc66fb2bd2fc20041882375cb52fd34e41c394a5f84e8996bae4bf17d90f585497e138a17ff0fac90e3af8bf0a0b1ab09487ad8bf16db04ed87fcc1c160a5b04158bc72f0bf0b13247b5617e14e20af10b789586c8075505f86a993014153d405f8400829043f020934b7cfc371410f60c7b23db8b844158a2012bdcfc7fcc1c1617f3052d820acf8e62f1cb1cfc36ec10f61e7b05dd831ec12f616d7041b82e5c5a8208d3383987d4ad33f590b04ec93392e33f08010bc585bac1762175523678aac2dd3f083b06058272c2f5641b2b34fc27142f8a1ff90f7c82e64579a0a68b94fd053ce43e0d531e988c3243d463ef1264fd80047261749f8bff8aec42c86501ea24fd87bc2e4a4f1eac4fc29c43f62665d2f175c27e2ed61f6b0ff98382c2fe6164b04259195a9e3f17ff053a9fa84ac3d671f863d91c7e10f67b1f8f238365c923d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe2927ae69a461c1e09c50bffb62443eb21f25069282fddf12217f70f7b87ddc2e1e0cf7047b9a53c3feedc910f508b04cbdde0b76ee48c3874f63e0af73e2f9c87c16ee4a753a47832f43f3a738b0b4185b7414b20898fc48c7ddcbceefb10ec48c7bdc17ee1f77604887a84bcee17f70b87b824521232c1305bb78246138a0c05253770247de224a7504e285c3c15ee17f928c77bc4616ee170f04e28301498dea71110e897bcc8ec24ca0d388e1c44b182505ec388d21fdd621fb119f899a97c103242d7067b7ac46981e1e750ffb72c47b5420b310687b268417ee1f7742308383c10020c010538827141b8a0ad30bffa1b842eb208d9045287f141a4a33910f7b825dc11ee0e054b7087fdc3cea17f7550887a849776665d3eb294eecd1f608710fd89627cc616463b3d9282bc43cca16f7063d87f44170a09c7101982e04ace216730bc085d8cb9ae364305e0859ace82e0c0b0ff58375354230cd30bffba04414b61e5b06ad87fcc1c16170b0b758336c2db61fdb040d82c2c16aa0dd5367d83854f02e080f040885ad41b8608830b19878cc86a20d53063d918ec2e1de811d9f085c3c8c760c7b05838271c162e0c97041babf841b761e7b05dd825ec148e16d705cbbc7835fc30a7105698b04cccba68fb043887ec4b13e0af12f9896fdcb36220330fe88203cace21673070a85d8dd9c20b54d9f0c287573c21ff30bf985fac1236085b5d808375413d60deb3c0b8382c1a1609db051d8254cf7760c710fff82b8c3ec67dd5054485db373c30a1d0b7587f6c2eaa0b5506a98245484e5f1e1850e85ffc5a8243a7046987d4c10ba0e290bb1938ec133a17e9040787e0c122a17291d76822f44c3216eacb70c5f55b9c217613dd785fdb0dc39ce15d707eb861bf20af6dd70c37142fee0e050f3a85d8545c1cae18b2582d2c95161ff30b8585b6c2e766840d170d222db9c1c2e18f6582eac4a45fce184e585eac4a45dce1b02b92eeb39c3179566707b3866c8620910b7573386138a0dc50bff87bdc12eeb46107029a53c3fee7ea14470bd00419e63ead2292834ec44a2bb00c470c2004138a0a1d0bff87a85c6c20af31f5685c3c3c76093b069d82cec3fe60c0b07058342c19160d1b0f2d8306c1baacb6104ce82175b8c25cd7068a82f04f02ebc6106da72d86100209152ddd8795417820a41053078d86138aed6125dd85c3d6b424f0b04fc85f14e93ded618600829c42ffe86610ff985b6c10462bb12785833dc8c767d65332e98f14e9160c7b318582bc4da1e08712c4f8261c168e09c7058b8325c16ae6b410b7b8f88c18620b81040796fdc2f0256712e6bb49842ec60ab506ea9263c77621feac330c2004143a17eb052d83755a4c20a410f2a82454133a085d6e3074986100217ff2e6b83454178245c13c0baf1862c864f0aee30c38742f0216e50f2a83854101e63152b366d18788c22c7d0bf987fcc2dd67b6ee230d127c13898461c2d0a21841c1e17610bfb9eebc3fee6b771609621861b8a0e0506e2bae8417bebfa10bea90bfca9766cb7225d6fe86138a17ff0b6f98dccfc1e0c7b060385e1c3c8e09d7043882e45f742bba10579b6e83f7439ba16dd06ee869772dba1f750820fb374371bd04e27ae87e74217f72a5d9222c8975f3a18bca8383d4742c3a12c6278e86eec2170ed1d0fd6858743694f0ffb98dccfc1e0c7b060385e1c3c8e09d77750821c3eb434bbb5ad0c27142ffe4f0b0b878c80c15e6770ec2d0c37142eb23391070295dfcdf3e0c7b70d07268610ea675f063d821ec14ce0d9760d0786865826572525dd706862ffe0bf70fbb8fc74735a45770ffb7ba8618020dc5070e9652c15b22d4131fb87d4c1b3a1fbd0ff482b041651faa1869d8382cfa75daa1df10833e41a1e080104e2837142ffed8a1046c87c94114a1fc50f7b825dc16ee0e0f0502824142dee170f057ba3404f8be30df390f9ad3cf4be17c10fe087ac492be0a3906a976287c642087533af831ec10f60a6706cb82ddc1c1e097706e287bdc17ee1f776890b9c84140a09050b7b85c3c15ee4c6f3d279ca7c3fee45770bfb79c863d420dc50502824142dee170f057b931bcf49e21d10ffb92c3c2fedf32186698b40496be0be30be978c861c1ea3218f7b8371412ee0bf70fbb82ddda24243810b87931bcdcee3d31050285bdc15ee8b013d279c87c3d421ff77f1085fdbb2431ea106309f1cc2fee5d7b0ffb9abdc3ceac120e890c27141b8a17ff0579a0483824363732d3960486120a170eff10c79d4961dbe21bc7f821d535021ea104bb8383c3dee09c5731087c941a1ea220f310c343c16eea221395785fdc3cea6daf0ffb6688618e209c5066985ffc154a0a450b2287dc42fa60aad32b168886100209c506e285ffc17ee1f7705bbbd70415e60c25049285c94114a3ead228f85c3ce55e1e3b049d834ec2fee1ff306058382c3ffa1e7505d585b6c2cd609ab0f2d87fdd67820cd92b929ec94faca0c7b21ff82d1c106e632f046985d8c1946bbc10b7bbef046eba7a5f04209cafbf7836fd304006ef061b8a1e690ba2952041a261713070c931acb895b3c18400828742ffe0cf70b2185f0c2e06099d1cd082ea41b52375d3d2f87b6410829c40fae0c27148d4eacc14e6085c3ce55e488b063885fdc3cea1ff73a5d934bc2db61edb04ed8376c3fe60c0b07058342cae4a748b3d928592c2d5617ab0425823ac18f6585f05a38271c182e0c9705ab820dc16121f716560b7305758309c5067b83114154aaac1854282bdb9583080106e285bdc3db21f4536978321415ee1f914160c7ac42c7217c13d2f77307708208f6ce60d6304c29e0af6d660c27141b8a17ff0bac87d6411b21fc505128ce4411eee78110e885fdc3cea79130ffb831ec160e0b4704e382a9c182e0b17064b82d5c106eb8410b87a6d042f16084b0525a34043fe60e0b0b8585bdc3c7609db0b1d85d1412a60d531019921ec17662636cda0c31c414e20dc564a085bdc2e8a1e65101982bdc170a0d8505d982bc4acee0b090b969f0dc3c76) (ReplayFast.packedGroup 6 0x3d3110e8a4dc363e30acd4ec8747c7f1e20d5ac8f8c271410f60c0706cb8275d55e217590f92837dc1aee1f376778d18ec2fee1ef7068782ddc5a8257250fa9827dc1c1e1ea10f8982b353b22937113b66abc7fae20a7d0fa98234c3e260ca306fb8343c1c1e0c01053882715b1e2099106c8832dc3f1e1e4f0bc78363ce3de276d057c8223c1ab60acd0b28be3c62e166a2b3917763c618e209c5066985fdc4eda0a5b0f2d8256c1ab61ff307058342c2e160bab044d8252c3e360b0b05baa1dc4160a170504428217c2e3ec271057c87f3c2ca20938c3b8e2dc43d421655052aaadc443a2a970d5b8c2edcd296a970c5b8c7cdda6e2909154b874dc67a62937184e285bdc15ee1ef905669ffdbfae31f3758b887a842feee57105278237c19be0b3f7c58a62c446da082ef2b8f65c532e21ecf0fefa764531629a70ecb8c333dd4e19971d4b887bdce55da97196a087d4c162663f705bb6c5c618020a716d38826441b221f8f05278333c3d9e1e4f38f7a39c4111dae7185669333c81f58e7184e2838745a821f53058987c4c159a1f9d0bc7821743df2791eed38c37dd64e19a71856687cbbd4e317df0b5fa764584e20acd05976c9c62feed27184fba49c73b220acd05bbb09c6582698b0c138c7f2c3fe61e3b1f5687f2d2162082ad638c33342c9dcc71fc68a764318e3947104389695d59625f96ca38c7fed6d620a06d238c7ff4d7fe5e76c238c241c160e1f0705dd831ec12f616d706cb828dcc275f07185388371415a61ffd048294eed95625aff3c898cb04c65e0c7b45988244c106e08f13885828ccc2760b8d30e29adac3d2dc7b18600837143d2e099706cb82eec3f760c7b043387c5c2dae1e870bd3820dcc65e08d33e7bb02c4e8ee17ed0b628384c141a16d505ca82a8411421f88dad8e94c53b21d5b18bf982c2c3fe6170b0fed8356c94e5f9b194d6ae6c61b761e7b05dd825ecc82da9b1840085904105189b1cb4883873e36309c5053e89db416a60a5b06ad8ea742dae1ff30b8587be41776178b058585d7c1b761fc7210f6dac61776167b0f4b8251d4961a6b18be98310c3f8586b18600821ec180e1e471f899f904da1daab185a6b0ac395630dbb0f3d82eec12f60a4705cba92c3c5634c0f37bf68ac63d8a4c6ae158c334c1746ecb0fe58c29c41b8a1e4906a482bc3d96377013f7b6b2c6c62aa4b105238251c1776167b06dd8281cc0e1a4b1870e9fd5456fe0c18fc58c371419b27eceec58c33353b2198b1f85898c545a81a8b1850e8334c1c060dd4f858d29d4c62a704b309d642c63fe60e0b04ed91bfb81630a7105838325d5e61bf3186058342c3e560b2b17906bcc66d9a17ece798c271419a608250b2291e3c2fa597318b66921fbce6317ff063a9bf6b8e631f370bfb9ff953b21bb3184009e9b41c2a7d0b06da6acc7472217fee598ff4c414398b31853882c1c168e09c705538305c192e0b576c9882bc3fa6317f33550880f43fe60d3d13ce6b4c6143a1fcb041587fcc1c160a5b04ed88f341339a5318bcabe3441a1e0e0f0f7ba24c3b263487d06e2664c7b2420de904f4af64415ed89318bff833a4e632fe210ffb831d542630dc50beab88c419b291d14090829c41b8a0ad30b8787ff4ae4a7b253a459f59487fe0c7b2c2f8234c168e09c704938305c192e0b57041b823c4198ab8410f3285acc3f09e2318400831c4138a17ff6818832442d220e010f3887a3c3eb23fa10b219dcbc2db61edb0ff98302c1c56172b04e585eac138a478d050c87e6475fe098f05e29382ce015d0318bffa87442c661f032445827141b8a17ff067b87d6448c23fa13b9785b6c3db60ddb0ff98302c1a160e2b0b958296c1c3608bb0475a4744db5eb55176e885c3c2dee57253a45831ecb0be55393b6c87d142e5a0c850459a774619468dd0f6e8c3714120a0a050faf637462e1e16f7047b87ff4ae4a08d33eb2831ec2dae0dd7101982eec2cf60d1306e387f1c3d2e094704ec99c642ef191d1b9c0b738416eda1d1847b827141b8a0ad9576887f14d87a0945067b6bb463ffe33912ebdb0344c05a772f361e9f4e42db61edb06ed87fcc18160d0b05e5838ac2e560a5b070d823ac1432bcd139c082735b9c27c8b2e45b39442f9dbcd186e29b6bd49a20cf70b87832156aa209053a459b4bc2dee1f452c2f69346138a3391341e9dcbbf1a30dc506c9a83442eb23391047bb434511a3086515008a6b4f225d0d186e285b3526a20b76d068f6d45fea1c0d18669b2b842ffdff5186e2bbd4416623b9d23477bd4614e2a751063d82c1c192e0837150082074f5ee4fb2d3a8c21ec14ce0d97352f9fc3c9f65db51843a879d508a2488b45a872d46d96e0dc4c5a8c343c1c1e1ff70f7bb8d4326a30e0525dd78d46ee5e16db0f6d8376c3fe60c0b06858592c3c7608bb0475b09442d9aa250daa8c200418e209c5050e85ffc2c860c45055282864579a1f9905cc8260412220da90fb8826742fe20df10b8187b941269c15186388271419a60bc50f22825143ee26fb70be973946143a2bcd2ed782e636ca31e4706cb8fc4cd4be53aad328c29c4138a0dc5058382a9c192e08370f328a78c190a0af1055282c2411da0b4505d99d1db44a344bb05bb709461b8a0e050502825dc138a0cd3057b85bdc16ee6daf23c79f5dc2fa617930b2297ce4150a0aa4c228c371410ca0a65150085f5c106e0c3705dd831ec2cf60a47043d8365c1c1eb7917fc8a9e443fedff918bff9955418766a5f07059247c13b62f41070f7de476d220870dbc8c38742ede3f13352fa5a434f2309c50bff9dcbc2db61ff3071585cadf62216431f899a97c103217292bd985bdc188a3380d1c8c308c4c8217030f8192e337b23080128b9828733b230dc5658887dcc1b4a0ba504328299454020bf30f79837cc2fae1fd7041b828dc17761fbb063d825ec3ff60a470fa387b1c10f60d970f83bba4410ea0bf70fbba7a44bcee209ccf48d303c4139ee918687b5a435d236a5f04389247c1032b69190c09ddbbad230977534865a461452)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f37040785bdc13a21ef906d89333d1152276d22f967ea6138a1ef905fc82c7b9f530dc5373882fcc3e6ed7a987078343dcf53097704e2a14a43e4a08a50fe2828941a4a08f7636485ffd3b520b775b548203c179a9d9104e1a0224aefe0c7b06cb8275d9de19da9866982b4c2ffe0e2d231da764418f60a7d13b68230c2d860c97041bb0b2414b6165b0f2d87d4c11a61ff306058382c2ec60ca30f9d82aec1a769ea905d9879cc2fa62da30bf667aa619a60ad305199212c2c66166d18946daa6100217ff679482745615288a96c549ab3c1b6258af0bc587e2c75da1ff3060587b0c179616ab053587a6d2952165176548339410c60d5558a4942e3d9530a1d04ce82c54d8a25baf057a82b95f9c194a9850e8fe742db27c0b048e833946f9a0c68ec54c87442fe61ff30bc599f1c3d6188a9e8f8821448c55b0a98bff82df44eda165b04adb47c48c560c0b068587e442cd60dab0b6c9f02b9e530af74b9489db5a3e21f91231565ca62ffe165168f8a0ca443a21fa10bf98202c14161ff306058382c14ea0e150b7582aec1a761e553e2b8339585c18329850e82ec42f161f8b0ff98302c2d5609cb0bd58df7cf416163904ce820a4162a0ae52dd7614a62ffe0a750400831c414e209c506e285ffd8d92d5c905bb838b411ea463b71c4a764418f6080f053e879f44eda0b07064b820dd85920a5b0b2d8796c3ea608d30ff98302c1c161763065185a2c2e9616eb044d87cec1b1617cb0b358346c1336094b040d834ec7d5a83c94be485bdd30528b89042282b14198a0af13d5b85bc42cda0af70fb882be41ba20a7904c68348418d1982985388334c15a617ff064285acc955a0a33459882bc4acee0bb30bea82c242e5a17d306ea822cc1c2a174304aa836d415cae7c9068865f2795920dc4f3e4c31c4138a0cd30bff9263c17a21e6d04b687a342fa61f710b7a833d43d0a08b30ba18cda576620825756460f263d420855052a9a3ecda1e08710fa882e44131a080d0b36931dbab93a1c905e68203d639221d10bf98282c16161ff3070585c2c2db60d3b06ad89db4895db1c9a3d7827144eda46a72057687273b22276d052d8796c1ab61ff3070585c2c2f16094b05858f4c443a2d6c9ed6482bdb2d9309c50f7ca9d24e45dc6c984a6a1b26159a0b7771c49ff93b59309c505fc9195bd5930b25053c6ab26111a8088e564c5d141c5ac2c931cf87d4c58260d13263598c2b859316d705dd836ec58265afeee64c30043cd209d906bc82c8477598cc9853882b4c3fa61ec5047894f64175a9308e264c3004c6160a3111716e3261b2eff08ec64c27142ffe0d93057987df42eee0d0f0707b0324181e1fff43a48283b819309c5060287b3412ee1f370f7b9e9bc138a17ff0fff87d643e4a0a0f0f7b9a53cb43da74986d8829446cb9874986e285fdd3692db498ba482ddb369309f704e285ffd649208d90fe2828941a4a090f0587af5241aee1f37045bb62c37a9317ff04a687cdc12ee0b770f7b85f34101e626f6ad887f6c10760a3b0ff98302c1a1616ab053587a6c14b609cb0bd5837ac14eaa148d8a4c7f244dd9d1498400bef04a3ae0980d0a4c2004143a30ed43248247415c60b150f2a82b94130208290be0bef043d1a37df057b85bd415ea0b38c324c2004143a099d06728268c3caa171504c082104188272bed924c7cdc3dee09c54124ab1c4c0a2526ec124c848cfaa5fc4986698596c3cb60c0b070582aec1a7624710be97d126143a17ff05218e4043f86163d062e82673089309c5050e8334c2ffe0aa50fe187914128a0c5d0f8185f4cd0ee0d3b0b9d9157c3f220e0b0b85826ac16962e011c7faa6c43dea2f2cc7c4c2004138a0a1d066985ffc154a1fc3062e87c0cd0ee17d30fc8834ec1c1609ab30808b80317130dc5058382a9c106efcb1328f78e268c76f9b1613870e267f423d3104e28334c2ffe6c5f70c48308c104626410421b16244282173356988f1a41549c589866985f4df5424b8cdcc4c371419b2491eccc4cf4c4119a164b0ff987f6c1aa60953047182b8c7195e1898bb59ee7c3ed5c1898ba6991cb03130dc505f6859941bd9de8985dd836ecbcedee89c944af224961dce898bb087c3b1d13080106389b8bc1762382906d879a26143a164b04a587fcc1c1616db0fed8796c12a60d5304d18c56c993e099cd944c5e2d2162084ac944c3714b6ee16656144dfa3d05130c7b043d979db79130c65238777227a9120b06ce44c29c42fda1f1705dd8241c2d0e66feda44e23441b89d489863d9e44b2913c489051685f34117dc4898517837341c5df88986e285d1591120c7b041b8a8044065c889843d979dd6ca1f089856985ffc2c661f030519822cc2e5a6fd8c044c25dd7e11ff0984eb9a6eb7e1391f1063d82c1c168e09c704738325c106e09370b9ba1fc42dae0bbb06dd82e9c15ce0be75ff8829f41aee09f7613887bdc91161f377e8485fdb26131eb330ae78c26143a099d057e95edc14b5fd098bff82df43cfa0d0f04e285ffc1686d9090f928ce441c1e0df705bb823dc87fe276d0f50b102412e9d9098707837dc16ee0cd3056985ffc1686276d052d8596c3cb60d5b0ff98302c1c16170b0bc58336c2db617cb0f958346c12960d2b040d834ec16163d311f568874412ea17d506eab202419eec409070ca08243d5a17ed0fb69d3dc14660d030b19a9ac304130cd3056985ffc2eeae8090519858cc175a17d30bf68310c2cda0bb504089a87d26e1c40986e29ef1c2eeae809101985d1526e1e809c1f88790ce375c809866985ffc2c861fc3050c8220ccd3e1733056682ec410a2643adff8c7cdc13ee0d7773f87bfc618e216db04ed87fcc1c16164b0425b1fc43ee1e7f186fba49c42fedc7f18fc882ac30fe30d770bfb837dc3e6e1ef746f8829f45a820b9704bd879eda4e1d3f1866987fc4a766174b13208d8e307e30c01048987db4109a0a4d0550836535be30a71515882bc31be31f530f898343c13eeb9b1613882ddd63e20e0f13b68796c1ab60e0b0b858252c1616) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff76a1c8203d8312251d61ec674e6138a0ca507128292547b2643b128e6d4e610020c7104e28334c2ffe1643491c8fab51872251d052d8596c3cb60d5b0ff98302c1c16170b0f8585e2c2ed616db05c587cac1a360d2b058587f0c3e060a190be98e68c128a1f29045482ba4154a7e6b04c0837c42ce21ef10ba082ac4e45e1fd50be883234151a1eb4e91ceb0e416ed92398f1d834ec3fe60e0b0b6d8796c4a3a4bb71cd0670e62c7a1f031f6f6b0e62ec2540ee61cfe0e419ed8c39b0ffbada504e29930ea1cc79d4c6e65f732bbf969cc18f6d3d8fc1cdbdfc3ffa1e75601c9f594ae4a43ff063d98cbc11a60837432ca6f65e0e208f6e01cc29c41b8a0ad32f3ba91c41b7617bb043d9a65cbfa20bbb0fdd831ed166208a70f8b8345c106e08f12556953245fc19bd9ab929ec94faca0c7b058b8325c106e89d8e9ecc275cd1fe9a5925e868f679662c388e1ecc5d353b2183d984e2a7764194a455f1f5667766138a09d106228d1754bb21ff30b25878ec7a62709f7990697661002178b3af9836c418a23d3104c0838458c31a9d984e285c94999d89d985388371516625aff047887d4c955aa7690f32607662f2a2123070787cdc12eef0d90f50a436419a60ad30bff829f419fa276d052a8595414b61e5b06ad87fcc1c16170b044d85b6c3e760d3b05858fab443a20b772b929d22cf64aee593eb298f15e1626d0f0438831ec19ee0b91626487c9c182e0b17064b820dc15ee8d590ffb96fdc2c860a330fe182ecce1c217d2f86cc33a5dcb2e0d9486ce1b253b21e0d9840085ffc14fa276d052d8596c3cb60d5b0ff98302c1c16170b0bc585bac3e760d1b04a58206c1a760b0b1f56a85648c76e389063d82c1c3e4e0aa7060b8325c106e85593eb298f1410e21fb16364833dc101ec4c9057ba35641baafe58c6acc334c2faa6e5f3f1885f4cc42a0bb30fe8ab7c30ab30dc505698b04c3cc20dbb0bdd879ecc73e0bbb0fdd825ec148e16d70423ab96342b30b771e98b1b25ad91fe59870a8590c12aa418106da7b9663d32da68d72cc2e5c3ea608d3358f8799412e61ec5051982acca7b1c659ee2c8287b0cb30ad320bd8298ccf6ec7b0cd2cc3874c2760b130beb87e7417760bdd0f8b83354171a081cd12ce12643d421f770f7ba71642e1ddc598674a4da338b309c50bff82bcc2eee0d0f0707a51641beee898ca2cc2715d7321f25069282fdc672208f704bb837dc3e6e17612f3b82ddc2f760a7b0fdd859ec104e17c7544c9140414b61e5b06ad87fcc1c16170b0bc58252c1616b2990407a1e642dee16cd4b6471e663d46f088c3ccc37143cd217457c448324c62a5eb9985fb87cdc12eed39979ccc7fdc3cea6f7ee9ccc27142faa83990602b0e662ec20b76c1ccc5ffc1bee0ce90bb09bdfcbcee0b77043a836ec2f76087b05dd87eec18f60b7b0fa38229c3fce1f17062b85c9c168e08374b98859f48a020a5b0b2d8796c1ab61ff306058382c2e16178b0bb585b6c3e7617cb0f9582dac1576094b0695834ec16163d317e4c87a6411eeb2990407a4a649b2e16cd0fb6a5b25f11216f6d94cc23348e9e0bb0c94cc334d49320af7679891e3d9131fc9984e28371419a60ad30bff833dc123216430fe187c0c11ee17d3050cb646349330dc5480c85bdb09331f770bbba42641bee98998b87ba2670ed217f6d44cc5b353b21c899cb2085f4b11330cd33b8085f4c3cdafc48c84cfc065f4320bf70f7b837dc2e1e1f3719c88383c138a17ff0579a44641a1e0b7704e28371419a60ad30bff92eec14fa167d2280833dcd5ee0a5b0b2d8796dc56208f70ffb87fcc18160e0b043aa1ac42db617cb0f95834ac1a761643063d87f0c14321f7b05a38331c3e4e1657041b87c0c123217d36c8cc2ecc734609450519880cc579a0b85466487ce414d1911984e285ffc100adfe8e08cc334c2ffe0e2b0495834ac16561ff306058382c1a1616db0f958796c16761fc37a249c6438c331e4b5f988352bf433170f04e285ffc15e60c050f9b82fdc3dee0df75ad8829f4d5ee0d0f19c88383d043309c5066985ffc8a020a5b0f2d87fcc1c16176b0b6d8252c1a76e2b1067b825dc3fee08751e988590c3f861f030be982514154aaac13f357c0663d321ef704bbb80632033174553287806617ee0e0f50748343c3e6e9fe905bb77fa611facc70cff4c37dc18e20a7104e28371419a60ad30bffb87a42e1e0af30602b31c48a020a7d052d8596c3cb66af70ff98302c1c16176b0f9d82dac1576094b069d8f4c48e3e1ff7063d82c1c154e0837047bb17a43ee20b090578836143cca08457a74717a618e20a7104e2837142ce216f1057882bdc198a0a85101982a941766cf3105a2787a6138a17ff0f92822943f8a0a250692ad6c414fa16c30b87a3ba618e20a7106e28334c15a64501052d8596c3cb61ff306058382c2e961f3b055d8252c1a76471f047b831ec160e0b4704e382a9c192e0b57041ba93a43ee20b090578836143ccaf4e98ba282b142dee0a334b209447b49d30a7106e28334c2de20af1057b83314d6821f91101985fb41766172d0be987fc43d4620e0d074c2cc497760a7d357b91c7c18f60b0705538305c192e08f76558a31c36ed309c50bff82365cf51e7698674b3ea34ed30ac536fe9c42b0ed317956c647eda61696c0d10b8585cec7d59eb69852d8796c3fe60e0b0b6d834ec7d5a772ec9b4c37150242ba68d1b4ddcbc98e6b289253b85b6c3db60ddb0ff98302c1a1608cb067585fac14b60cbb0fa58272c2f560b5b045d823ad9cd2c96904e2b19a419a5c96986388271419a60aa54d10829142c8a1f7177f885f4c3f220aad065c85e8c3fe2a9b10b1c739a6138a0a1d0bff87e0cfa72099d0b4285e8d3441c66985e285a149f1617d2dd34c5c3db4d30dc50fffb3ea42cca09a50507827141b8a17ff0ba48cb0412920d07058387eec18f6082705e38365df1622d410f50b732412ee0e0f068787cdc16ee16f7056687be590d2080f4454962bc4eda4280e434c2f3508e1886984e28383c1a1e) (ReplayFast.packedGroup 6 0xaf36638b01142deda9c584e285ffc2eb21f25045287f14144aeb4543a2ad6c414fa09c3046185b0c1b8a17ff7f10833dc11ee1ff75a44a0d148a02167d47748296c2cb61e5b04ad8356c3d4a0a050ff98302c1c160d0b0b8582bdc2dee0c8b0bc587b2c17560a1b0fed87cec1b16166b05758346c12960d3b06d582c2d4e8a0cd3444c8203d118a0c7b064b820dd8f3217d305d18338da29188c5843d9a9cc18020c71053887d442da20cd1068885984192a1f710bda85e0480be16f10b3682e042e5a17ed4e4482c444221a745842987e4da291874586e287e94658233916e44823dbd68b0dc5067b823dd691293450fd2b722465819345dad8a0d148a02ca45057b60d17748a0dc4fea2c7a849e165e7706dd821ec17760c7b045387c5c160e08374522821d43ceab6450707b6514181e32c0eca2c303c138a0dc50bff8a805eff20a05048285c3c15e61ff77f2285bdd808a6daeff22c2bdc2deec0454ec89dcbdf6d208cd0b6d8872546d1b64584e2837143e4a0e0f06078cb0454029a455d22c5c3c120aa7f8cd22c2bdd948a4501544c729162d9a7ff6c522c27141b8ae04578228d4e440d632e1150099d7cb6fe0a050482a91143e4a08a5070785bdc2e1e080f27d98f6f4753a4500d222c383c138a17ff0b8782bcc9f66a3212280b0114e45e1651058f7c11614e20ad30496834b50311e04586e285994fd1dc045ffc285b342e1dff858400831c4138a170f22808296c2cb61e5b04ad8356c3fe60c0b07058342c2e16178b0ba585dac11361fdb0f9d859ac1a360c5b04a58206c1a760dab0f8d82c2c7a6299850b688274419a2098105ba87dc42f22722f0520a5615190a0aa4cac2c271419a60bc50b22836e466b617d304998794b330b080106388271419a617ff0fff836c43d62084104c087f041782ba8505e285914148a17d30fb887e4413e216d935a887b8c1726176d0459a688415861743545882ed3750b339d06388271419a64501052d8596c3cb61ff306058382c2f16176b0fed859ac12960d3b05528b404150a17d32c8087dc3190b17f105fa7d216100209c5049285c94194a3ead54ec878ec1a761ff3070585e2c17560a0b04d59f1cc94be37df0fcf859450581e08584e285ffc2eb21f59046ca4da41a3ddf0584e287dcc2e4a3ead069d8382c1416170f048782c3df60adb0510e882b34999dfb05b9c0a1813760bb305196076c161b8a09052445b081417ee17f741029d22b660b0a2f0617bffe4e915e305840082744a1fe0a510b28826042db21fc1332f7b417dcb217ced682c22ddf40aba050f7b87cdc1b8a17ff7d028212418caaa0519609fa3c1c1e177706fb825dc3e0eeff9063d825ec3d42800506cb8275c146e17f7772c8b5043ea60acd5c64833dce0e6a9d90407a21a526e29fa90b3a89db46246442ec302ee815f40b08b76d026e817b6920dc4ed02c3714773a97f8f502dd5fdeff1aa058538837143f4a0b4904a4822dc1aee788af102c342c150a3e52e102ccb052ff182058f50822dc1b8a0ad30fffa501417e609f30b798377c14668289041b65016dce2c3990bbb827dc2ffe0df755bc979dd48e2087b31cf8203c18f616f705838cb05eff20af727858590d07b18005e144b7fe3fff332c1414482c1bbff334dd2f3b67fe62ec20d2ef7fcc7c1ce916097b051b95ddbeff3a25906c98343d2ff3177706fba9fe6138a17ff56fc87d6417ee1ef74dfce2fe547f21f7779cc85fdb17f317d551fc87ddc2fee0cf70ffea17e347f317956efca77e43d6ee76906db777e62cdec658cefcc7ddd6ed20cf6d6fcc7bdc17ee1f7740ecb97e410ea6f7f0bfb797e62fee1f3704bbb9be30bf30c01053882b4d80727d652b9296bfc18f6632f0469820dd0cb29bd94598938ec122608f10f4b828cce2160bbb30e282e34148e1ea7043385b5418321ec1050a79be70df209c5561c99a9b0df3cc390f4cb48e5a6720e0f79cc82714143a17ff0bea87ff42c86c4f90652838947a620a4934558592c1a96643b0ff98342c2db60b2b0fe185c0c3e060a1904ce858f45f45c4f98400831c4138a0a1d0bffa66e516f29d9175b4987fdf6d2ab795098833cc184a09251f56878ec12760b3b0ff98302c1a1616db0f9582cac2f8617031cd082864133a0ba90fcc8260412221f710bc882b84115ad3f0d5bce91c42e9a080ec5bcc2714143a17ff7ddcbc1e42e061f037184858f4147ae47910ef87fcc2f16176b0552832152af20d4b1ff48be8b2af30c710538827141b8a0cd3433c8286417321f2b0455832ac15560c0b07058342c2e161eab049d879ac3d760b1b0be995c2c14e61f710f3685bc4150a080f0b6ca91c508e21fb9369782bc43e8a16f6c33cc200418e209c50669824ac1a560b2b608c8302c1c160d0b0708824441716166b055d8282c13560b3b04c087dc42fa617910542829cc156216d90f3687ee42fa1e47984e28334c178a09450be9878ec15ee1ff30f6582eac2ed616db42247c1e6138a17ff0fe185b6c3db61ff3060585fcc2c960e2b0b958296c3c76088b045d82865db7208450622b05442dee0ca331cf979dd1ba1fbb984e2830947d5a1e3b049d834ec1676173b0ff98302c1c160d0b0b8587c2c3e560a0b0f2d82cac16960a1976dcc200418e20a1d0fcc8af341732091104c0858f43ee2179104ce82b842cba0a5d0ba0666e610020c7104e285ffc3d4257253a45831ec3ef60b47066387c9c2cae0837048cb72e4184a09251f56878ec12760d3b059d85cec3fe60c0b07058342c2e160bab050d85b6c3e560a0b04d58796c16560b4b59e08330c14321f9915e68244413021f7104569017bb9730c710538827141b8ab5b12c2f82c2411e2ef390ff98592c17960e2b0b9585aac3c761f717f9c87b6c1bb60c0b068585eac11d6bac10b7b87d1415ee0a854ee88e3fbfe730a1d0bff87f0d3872fc98f79cc5ffc3d960bab0bb585b6c3f860d030f81823dd76726877064298574a7b1bb3984e283715758216f70fa282bdc40660a8505d9a3e23a6730e0f150ea74e56a72))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd9505bb6ae561b8a179543b4a8e542e1e08650682b7654e701a39586e2a1da5c10a0bf34dfc6f6561beea994eecac22dc121e6e71060782c3c1b8a0bf704fb82415068a989943b4827142ffeba950fac823658f899995846c833f59a29a99584e285ffd6d2a1f59046c87ddc121e0c0f0fff8283c1aee08b705fba3a542f2a876904fb82c3d02c98e958bfb82c3d7049b6958fbb8243c161e0d770fff8283c116efa958607aea562eee0d0f0f9b8383c13eea89504bba72541bee876939c085c3c1b8a0bf35d028371416ee0e2d4712672561beeec95e68a89db414b61e5b06ad87fcc1c16170b0bc58252c16163d3110e890dfc159a08011078831c3512b08010638bcc543d020c9105488313c1c0217010b27b3455de2a1f0f0516b3a254749ef1586e2833a5d62a1ff3052d914041b9e0bf3061682415474a5e77043d9402c18f60b0761027ac561916178b660a82535d549f31585fba4c542fedd315fff282a7b262b0df77152bce94129a0dcd490aa7455842a170ece8ac27142ffe0af349d273456116e0d770bbb8243c3ffe0a0f0607825dc1b8a9e150f9bb78542f2a87690b8782fcc161eb36504fb8371417ee0acd05bbae8141a0a8ba5043aaab258e61de158587a33933c2b094d0f9bb38535c2b0af3610a73857ec2a179568f27d856138af4e50616b18542e4ada150b877185793ca09c50bff82bcdd429da1586c9b08552429ea1586c9837dd0ed2090f0bfb835dd842ae214c90ae5f95a029e215cbf2b4054dce1c21584e283014181e0e0f0bbb9b9c419d21f37460a730562cc275f2c60ac2c3c17eee2a504a6a626410020a1d0fffba05412ca0b65049f83735c7c9e815d80a9b9c41b9a080f780afff9415edb015a280a6793a02b0b77051682fdd97caa3a50f1fa4f93ffcb0a5b0f2d8256c3fe60e0b068587b2c17561fdb069d836ad556197e5a0c7aa795a7caabe55df2b6f9573c9bbe58bb0820bbb7cb0bf74952828b416edabe58bb085cbb97cb0a71067882adc145aa3a4e9f2c5d84115d93e58fbfb1793c7cb163f044f8594417461ff5044d8326c1536169b0ff98302c1a16170b0b55878ec10760dcb0635aaac38bcb1fff05a7ace9416fdb9e58fffa7fe3b3cb176151d266796138a0c0542726a7962ec2088ee4f2f87942f2a0d7704bbb4796dce20b0f59b2787963e6e1fff7b7282244151e0c4f0ba78233c2d9e164f06e7830b5e349f6e586e28387415a61fff0fbbbd39585ca0b9d0b9187c8c10660c3304e785bfc17fe1ffd048282fcc185a0b5351d2b7a242dadc2e58607835dc17ee090f0b8783714120ae3a506169b9c319cb0bf749527d3963ffe0abf051f87afc197e1e4f06dfa559309cb09c50bff82bcd0ed24d3f26379b9c5e1ca0dbf59b27c396161e0bf77152837341b8a080f04fba6625cd12626f474487f6c3fe616ab718285bdc140a488b64448f4e41b8ac889063d82a9c106e2a0179b2833dc2e8a1e650642a2d97a6ca0af6f9b2d497c15edb365f2b285fdba6cb165105d18354c3fb6083b0b1d87fcc1816170b0b5585eac149609390b9c87ac46fbe16d13d2f65597d4cae2a4f2b2c37150ed20bf70b87827dc3eee1f3704878303c17e6de65043aa0594fd42c16505bbae8141c5a86e0e0b2dcabcb7dd816584e285ffc2eb2d664ef32c27141b8a17ff7532a764418caba057332b59963eb2dc5919c879996138afa650ffc83184c3ddfa65f532837153b221fa541927a996129a1ef704e285ffd38ca17590fac8236417ee09f74c4c8364c2fee0cf70fbba4da338cb17f743b48383c12ee1f370bff87ddc17ee170f05e6838b416ee09f70407829d4138a0dc54832b01943f4a0c65772c88db48d4e44eec832c271418c21ff95738701961b8a170f05f982f341c5a0b7706e28203c120a9ba51d7685bac13d61ff307058296c3c7609db1e509d57d74d20cf6cdd2c874446da24613b85b5ea3174b0ce961927ce96185a92a4d9d2c24bc145a92a4c9d2fd2141afde3a5c102a8e96161e0d7704e285ffc3ffe96a574d285d643eb208d906928343c3dee0a0f045b85ddc1bee1f3704bb827dc1c1ea9a54de282ddbd34b1ef744d26a6961b8a174958d262696dce2f1a5845bbaa93634b0dc50702a1264540217d70feb820dc146e0bbb0fdd831ec12f61ffb05238211c10f60d970f83aba432d4b08b704fb83714dce20bf30482aca942eb2cb517552c5ddc1bee1f3704bb8343d2549b2a5fbfcbbfe4658192a58607b8a9613ee09c50bfba129419f2fae104e2b8e841b8a0d9305f9ad2942e92f624da52f8c941b8a090575028371418cabb04c252f629419d2f0a55d0276297a14a0dc50674bc29416ee0e0547127c2961662a32553e2742961b8a086505328a8042fae1fd7041b830dc146e0bbb0fdd831ec2cf6097b0ffd8291c108e087b06cb87c1d564a0b3106749a97cbcee7b1f6e92ae093564b6a5f2f3bae62410320c1944d8bde44179de325dc12a8c963d32dd24e192dce05064b0dc50b8782fcd5a09dd2586878303c1c1e09f77ee2ad495f04a0dc4da92c7fddcc4a0dc504fbb449418ca32c1058385c1c18f6167b043d8365cbcee6a5f1f89a26c411edd12584e2837157c4af6250602b31c4773a8218df12c3714bcee087b063d820dc54028e259dcebdfe3ec4b0dc50b8782fcc773aadf8f312c371419f217a50fd282414140a09f704e285ffde44a0af304ffbf713e44b09c50bff8383c15ee16f772e2831143d425e7706dd821ed808a0bbb063d8229c3e2e08374522821d55662164336d7b9cc5c40a0ddafc12c79d5dd11b82584e2837154f8a0cf9069282fe4180a0c9f5fe287f7c2efe0e1f06ff8336417e6f7c57bfc6ff163d3e1f1f06e285c3c17e6f7c52aafab7e3ef8b0dc506328cb04160e82893a4569f1617eec7c58687827ddfa8a0e0f0607a6f161b8aa9c54ee287e9418ca32c1048382c1c17760c7b0523821ec1b2efb10fee2c27142ffe0af36f82677169e16e5c57bfc833dc3ee62a015ad8820dc14fa671ef2e2c27141b8a17ff0482828142e1e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb2f7d4aafe542eb21f5939c0bb413f2ab0dc50674824141c1e09c50bffa0554161eec9559b285d643eb2276d772ca22a4103d815584e28387415a60d250592bea559a2a17230f918228c12fe2fed78d865956138a17ff4d2abea541b7e08af0616ab85417fd9a5584e285ffc11b21f250452828941a4a17f706168373416ee170f04078383d38aaf015228067156c4de163b0b858292d16ca7172fa2ac27142ffe0b310716828b510aa16bf0b87a52241b7ef3150579acd941a4ad3152280621570ed20bff7042bea53a0ab1f3704878303c3eee0d770fffa7e54141dbf9584e2a66542ffd9f95845b837dc161e09c506e285ffdf52a17590fac834941a1e0bf704fbbae542e92ab956cf285fdbd72b) (ReplayFast.packedGroup 2 0x5ddc12ee1ef7682a825343eee08b706bb8303c17ee09c5050e8334c2ffe1fff0487bcd543d3a0a2307118248c16461fdf058e82bfdf52a17590fac82364114a0a2506928387d26aa09bf374f830b43ca60dfef9aadb9c41bee1f3751aa64d562f2a876949b468d5613ee09c506e285ffde8aa96550bcaa1da510aa0bf305e6be554115e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b72 : f 72 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 79, 85, 90, 144, 169, 180, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| pos 72 ||| neg 84 ||| pos 90 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 44 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 144 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h44, h79, h85, h90, h144, h169, h180, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end C5Leaf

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b72 b84 b90 b103
