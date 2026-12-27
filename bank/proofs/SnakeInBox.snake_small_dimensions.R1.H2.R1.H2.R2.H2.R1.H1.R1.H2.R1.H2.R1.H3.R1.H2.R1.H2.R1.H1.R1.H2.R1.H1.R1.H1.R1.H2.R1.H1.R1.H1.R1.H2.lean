import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109704489460334379140) (leaf 118482109776547054372307076))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 24740957921293) (.fork (leaf 24740957888517) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))))) (.fork (.fork (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 1187857) (leaf 9346855575561)))) (.fork (.fork (leaf 44531361898509) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 46731190509573) (leaf 46732801187861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (.fork (leaf 47830836371463) (leaf 47832447049751))) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279848181778)))))) (.fork (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 84122774184073) (.fork (leaf 88520954929289) (leaf 101715094462601))) (.fork (leaf 88520954912905) (.fork (leaf 101715094446217) (leaf 119307280490633)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 2080595987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1812094987) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 12550660251) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 88521223397517)))))) (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 122606352326811)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 106113677861009)))) (.fork (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100617059360903) (leaf 127005875364007))) (.fork (leaf 127005875298439) (.fork (leaf 127548389367904913555996806) (leaf 127550160255335989672951942)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128104984289417) (.fork (leaf 128154696997159993552978084) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229)))) (.fork (.fork (leaf 33538124898317) (.fork (leaf 33538124849165) (leaf 59926403915789))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))))) (.fork (.fork (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 61027123585067))) (.fork (leaf 34637770711055) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971431) (leaf 131404458746027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131403384971407) (leaf 131403384938639)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622121))) (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 35737416572945) (.fork (leaf 106114751783085) (leaf 132504104607919))) (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789)))))) (.fork (.fork (.fork (.fork (leaf 64325524299827) (leaf 64324987412517)) (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295))) (.fork (leaf 65425170161715) (.fork (leaf 65424633258023) (leaf 65425170161703)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 135801968418967))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 66524816023593))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))))) (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))))) (.fork (.fork (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 97926681115943860034904130) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 56630687948871)) (.fork (leaf 56630151012359) (.fork (leaf 56630687883271) (leaf 98531217821732469624815622)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 110514274869385))))) (.fork (.fork (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 119310502109321))) (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 130305886871749) (leaf 130306155323589))) (.fork (leaf 130306960662733) (.fork (leaf 130306155323533) (leaf 139035177109791426989342916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 53331750412305) (leaf 132505178579145))) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 51132995624981) (leaf 64327403610133)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206611) (leaf 121510330785941))) (.fork (leaf 134704470319301) (.fork (leaf 134705007239381) (leaf 121510599237781))))) (.fork (.fork (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 118211661586583) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526963769431))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 103972048106303450790821912)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 142662397308512430458568856)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057749))))) (.fork (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 1826911))) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 140202699579551) (leaf 144476007398866557538582734)))) (.fork (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538517150) (leaf 1843297))) (.fork (leaf 53332690051161) (.fork (leaf 70925010329693) (leaf 70925010280529))))) (.fork (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235)))))) (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (.fork (leaf 15772442819) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 59930162520101)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643239) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500754985))) (.fork (leaf 66527500738601) (.fork (leaf 108807751488355205487820872) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429613) (leaf 110016824881924623630630988))) (.fork (leaf 110016382146554406048989228) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 1957999) (leaf 69826438291535)))))) (.fork (.fork (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 141303419363565))) (.fork (leaf 132507192107217) (.fork (leaf 141303419363561) (leaf 141303419363537))))) (.fork (.fork (.fork (leaf 141303419347177) (.fork (leaf 132507057856689) (leaf 141303419314385))) (.fork (leaf 132506789224625) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929)))) (.fork (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528306077785))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554777))) (.fork (leaf 136905641107641) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))))) (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833403)) (.fork (leaf 8255266907) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003))) (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785)))))) (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4276485) (.fork (leaf 4210951) (leaf 4227337))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4325661) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4227433)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4276597)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4325757)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073))) (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 4505993))))) (.fork (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695))) (.fork (leaf 4489615) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4538777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4424097) (.fork (leaf 4522401) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4440491)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675))) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829))) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4424149)))))) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4473305))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4407791)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))))) (.fork (.fork (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))))) (.fork (.fork (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))))) (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 116558433779736)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11678277678))) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507)))))) (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 116559507521576))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117659019165736) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 15771992108)))))) (.fork (.fork (.fork (.fork (leaf 131952938975276) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 117659421818926) (leaf 11677687854))))) (.fork (.fork (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 131953073193006) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 14698332214))) (.fork (leaf 131953610063926) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))))) (.fork (.fork (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362894422) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512)))))) (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661971955796)))) (.fork (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))))) (.fork (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14698594390))) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044955) (leaf 16107921520)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 38387613732))) (.fork (leaf 38924746820) (.fork (leaf 39193231434) (leaf 39327498320)))))) (.fork (.fork (.fork (.fork (leaf 39461732434) (leaf 39595999320)) (.fork (leaf 40401535092) (.fork (leaf 5374525) (leaf 5456529)))) (.fork (.fork (leaf 5538459) (.fork (leaf 5620389) (leaf 5702319))) (.fork (leaf 46847615557) (.fork (leaf 5784249) (leaf 5800635))))) (.fork (.fork (.fork (leaf 48189956681) (.fork (leaf 5882565) (leaf 48995361355))) (.fork (leaf 49800766029) (.fork (leaf 50606170703) (leaf 6259443)))) (.fork (.fork (leaf 6341373) (.fork (leaf 6423303) (leaf 6505233))) (.fork (leaf 6587163) (.fork (leaf 6595163) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3921045c8590417561fab063585eac10d60a6b048d8301c3e360a1b04c38aa24185a1dcd183482ccc2aa6083304a585d443ea216ad0f48824442e9a1fc90ea48322260d315f10ef882824519223089bd4c300467520bef11308f82267530c010fd28e4842c820bab0fd5831ac2cd6096b0bd5821ac14d61e6b0ab5877ac12361fbb060385c1c3e360a1b04c385eec3df63b211e0089d842d3e15ef0f70877dc11721d851a948aa227a530b911694c2c44141135298af8877c43b9a39c904d8823c470521553059987e2c4f02172f10c487fbc2ce20c890544890a6185a0a089c14c77c410ca083304a587d442d5a09110ba6872d45a8215e50ea4832242ce215950eda873d273931df10432827c43a621f31064482f3c169228c905998554c106617510f4887f242b4a1f910aa74a3262be21fa5050482714529216ad05a585d2c29a60ad30b198742c2ea208e50f48874943f9129498fd282e8c6f1214cd0419858cc2aa614d305958542c2cc6171304724b1262aa61f5305998e12614661d4b1824c5ab46f120aac9fc4c25ac4c022b889bc4c57c42ea225890fa84ae2617560c6b0bd5829ac2e0e098713b0496262992158905044a6262f5631898b838568a431308c304064fa262f56081a9744c28242cc608b30569852aa551308650bd187ffc155a094b0aa985a2c179615350e9a85ef43f22154f053e872e412262b09934087bf266130c290fd248c2615120c889e84c77ac3fd617ab0ab585a1c150e27609884c7b8c42131d130b314f826176a36089704c284c2a49360992988c8243fdd3a09840d8a8262f560c069904c30043f4a15ef04b087b8411c21df70b20830a417561fab0635859ac12d617ab0435829ac3cd6156b0e4d8536c180e09070b838591c130e08db0bdd87bec2b6a087f1a7885ef4179a2f311f4082ab269e31cb50432826b42f461fbf0b7e877f439720ab90572857942a9e0a8f0f5e856f43dda15690e718fd042d3e1643123882f3c39f20bb904118564c3b9a0aad04a587e442aa6168b0e9a491c6190616a9053f876fc2ffe167f05ff879fc3bfe097f0aff855fc13fe1d7f0f7f85dfc2dfe0aff0e7f853fc11fe1f7f0bdf82dfc2baa0bbe9d58c768c2b4615030aa1821d42e5a0bf49a58c301c2c0e17ab0535853ec2d0e088714904bcc6179a15349b98c2eac18d6096b0bd5829ac2ad6170704c387bec5241253185d08a8c272630bab0635825ac2f560a6b0ab58d8c62e0e09870f7d8d14254630c010fd2857bc12c21ee104708590418520bab0fd5831ac2cd6096b0bd5821ac14d61e6b0ab58301c3d361e7b05fd8261c2f761efb0ada8eb4446a217bd16a88de4410c93ad18432826b42f4620410e5a856f43d7a1dfd0e7187bb439721fc304aa825744aa2150c93a8c23343e9a2b518504828b42cc523519d6085bf27aa3082d0b314b546396a0bfc9aa8c59c4191125518ab885fa272a316630aa982caa62a317a3044985a4c12192e518a69874aa6ca309ad042e82d5274a317a50f0a4a94617aa1d489928c30043be20b310a988968268a309ad1f8885e8a70a30b0d14b08fe4260a30b3b1028c5eac2d0d3f9185d08c4844b2137919520872e42a9d3b91843282e942c5a1fc891c8c26b43b4615a305c189b024b230c0104d685e8c66220bef0b86822343fde169f0af7823842c820bab0635825ac2f560a6b0ab585c1c130e1efb1f88c768c2b4609c30ee18ec4639c609830f764cc4618021fa5043282e8c2f463a610a9c872e4157216b905728553c151e1df706148dd847ec2169f0fc987c343b0a1fef0af7823842c820bab0fd5831ac2f56086b05358301c2c8e09870e5a883842dfa15bd0e718244c3f2217510419858cc2aa614d30b4582cac2a161d350b3187734178a159304728308c164a172e9070c5ef454813f619ab0895844ec137619790830024ec309ad0bd18768c2b46158305c18b58676821ce29ab0cf4841801256192308300272c321210bd14a58618023c0104c3829ac2bde0c6b1330c258478c13a6186008c48458c222619e908f00278c308e10b204b186180230611230c7bec2ad6096b12904c1866b420c011b908ae825f4309ad0ed18568c170638c095d0c301c75820bfc91d0c56943c293da1847282294141135a190d0857ba4b430c890b208286c14d60c6a90d0c30043f4a0ba104708590417560c6b061485eac14d60c0704c3882842f7a3a8115208553a41431cb50efe4fc863b4a1e149790c5c1c6e4317ab05d58948276431df10432828a42c520c889e90c261c14d60c6b1290c5904724308e10af74a486558217a29890c25842bdd212186038581c2f560a6b0b438221c3b4615a30ac18c702784317a30a7d82bec2f560a6b060385c1c130e1efd0ed18568c2b0622c09de0c5eac2e0e1da299e0c5e8c180e16070bd5829ac29f6168704438a302638309c30e7148706135a17070ad187af44d831dc30f764eb06396a15ee9560c568c798222c184498738a798309ad0ed18568c130638c18fce87bb251831da31860cfd04418317e30e714fd06135a1da30ad18787476831ec30f764ad062f560a6b0a7d8f5062c0e2d4185fe881043bf9254185d187e2c16560bf510a0c5f342cc53e418eca87bb25c830bcd0af7856343fdd3a4184de87bb254831fa50fc882ce42ea20b351740820ca4883155304194e1063d7a1eec9420c2d4c186530418bd5877aa408309ad0bd187af42b7a230093c0c57c43be209b10538855c419121fef054485fd473031fcd05044a60617fa3a810efe4860614e20c889f40c252c5d0315530b454da062a620c889340c56f439c53a8184d685e8c3cfa097d0f7685af439c534818fd287b142d520c589440c79f43dd9308184d687b7411ba1eec9780c26b42f460bfd0efe826f43b7a23018f768f4062cfa1ce29680c20042be21fff0fb785c7c107e3a009080c3004135a086906348e0024c03156b0f7d4e80615022a01850485d4c44031f530f994f00610ca17a306298594c39c538018f768a0062c8230018f7d855ac12d5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d9505ca856543eaa1eed0b20856d43b860aa10a864fb56180216d5061a8555475ab1ec10b204ab56180222f911c2856546aaa16d49a6ac300410ca1e531e0088be42d0e09870ac3856542f560a6b0f3582cec2d760c6b055d8de526aab15551dca495562f5614fa9caac81447801295584a985d4c42ab15530fa98252c3e661f2b1d2acc764732a16ac992ac20042be2094b05a58554c29a609530599858cc15020a090a8887d426f2b16d50f508ee562c8209d50648830d2472b1e351ecac2ff45b2b1ebb04358281a4b2b15550b6a4e65643320aac94cac7d445cf20aac90cac81442e0d3e958bd582cea5d2b155305958c7624d2b1fa5045c87ce42ded32958ef8821942d9215c90f0a4d25648821772924ac85941065389584d685e8c1706158311804fc563be208650424855243c293b158bd18768c2b462fa10ac18224c15f625158e718e45614d60986948ac55f4622b17a30b498224c3a192e158af98554c2de52615859982822742b15f10fd282e8c2ea61f530f9987cac1412166304e287c944bc920158ef88219415621609052485e2474a12be584a082d4267cb163314d28534c2f26150b0472497963f4a09530ba98554c3ea6160b0f958dc926dcb0bbd04ac49b9618021e3904d0858e265cb08010b548d2042ae61d730aa982d4c12a60873054085e8429d21e189bb2c7e943d8a16a90f0c8cd963f6608730aa982d4c29e61ef31cb2c56e412f1296584728c5962aa6160a90b2c554c12a53e658ae2823925ccb15c30e714d9962ea21e191d32c28cc3ea60c729932c784c39c522658b438261c2f560a6b0b8382bec4c89286584be859f4183120658fd282de42de61ef30aa982d4c16561e0b1b9248e963b6a16f49ed2c7e942ed20b251e52496962b0615bd127c4a6963f4a0ba30419858cc2aa614d305958542c63b216630f9282392794b1fa50f6285aa43c3238a58fd9831cc2aa61f5305958242c6e4b31d9047249c963ffe2325048782f742fed23258fff85f74107a085e9a92c2514188a152e9c92cf00417f92925853582bea624b17370be185eda7c4b2d4504434b89610ca09450b2282c3a744b0a610b204a8963be217a30462873147a092c258bd5859ea684b1ead063e87c4c3e6a0bd90efa8af127f8b0ab30f558cbe4171127c58f4282c9411c92bc5840287674158523c5855c85ae42ded2dc58b3985dcc7f0925c58f2082a02738b0a2105404a716458a086498e2c7e942ed20b2506024bb1610ca0c2304d28d512758b1fa5041685294420922c58ede878943ab12cc5854087da43db124c58bd1853ec15f63c210bd5829ac2e0e09870ad18768c138620c099a2c2d7454092345843582faa7a8b17eb16a2c29ac2c0d3545991c87434190a15550ff44c516135a156d0bd18798c2d7a38849322c26b42b4628450ed14c91610de170d05374f1163fde170d05f74d11616a6172a9222ce9043df9384597d0877f2508b0b8305e187bb2408b1db105644fe163e321ed897c2c301c2c0e17ab053585a1c110e276091c2c275c3e1a0a3696c2c7c5c3e1a165692c2c206c3c3617ab0ab585c1c3b0e34509742c229c2e1a17269342c557c2e1a1cde9542c31bc2e1a166e9142c57c4299a158913dc8921648820b509c42c55f43df92885935c872b2610b174d0e56482162be21fa505d18fde4395927058ef887c2411121cb516a048c163cd60c869e82c773c5a0b1f830f988768c15f229058f838c41610d61cda9082c31f43e260bd90f9a8750c3ed21e549502c757412d932058af887e9417461dc505e28ba22480b0c430f094e0163b8a08e49402c2e6418660b530eb94ffe62be21fa505d187514168a08e495fcc200412a616b3064585a2c15020ac90f6a87c843a6931f98f56872b44f7217350e9a8c5e42d3a2af984d4825b265f31fb505f148be63dae088d051b4b3e639c60843127cc2b343c2538f98f668784a51f31ea905404c3e63b8a0b11042c4fde64f7214cd0ef18f6824ef31ead05d1878f4127a173491bcc20043e5626790fa9874442ea60a8094bccfd042df9317985d18778c13c60c58973cc58cc29a60b4a933cc200416561f2b0aa987d4c1066175305a887d442b223f38943cc2cec117617ab0f3585a1c190e276093dcc2e8c1916168b059587b542cc60c7d0b9a4d6e610020b330f998554c3ea608330ba985d446d7317a11f9c49ae61002094b05a58554c29a60953064585a2c2c661ed50ba8874d412423f398fd082a025e7309c30ac94dce659b235390aab4ece6180217610b3085902467309d5060385eac297535399330830024a7315f115ec82e8a5273086b0b2d4c4e610021fa50540876443aa217510f9c87c42547329d90b034c8e63f86167d0ac94f0e62f8a0be2961cc20043d5a171504da4e0e63e9a15f105d1823347fb30a090459820b415a614ab0b314af663e9a08cd174448f6615a608b29eecc2cec3e7635d98bd5829ac2d0e3d4094ecc29ac3b3531d98fd282e8c172617930b314db66106616330aa98534c16560b4b10cc85ab259b30c010a70855842c8138d98ef8821942f461d2d0462853143c12150904948785256b317a30ed18dcc461821efc96acc2e347f113559840087d442ea217410a9082a0242b317f70bee8597a5cb308010f5687ffc122a1515058a85c54144e1e27060b8585c2d6e1daf050f8247c2a3e171f044f8527c10da2a990e6b4ce66180230810bb0859845001359986008590413c20bab0bd5875aa433315f105d1830b4105a26998504853342cc52a99860087e9410ca0ba31984890643b260b930bc987e4c2cc6169f059585cac128a155305a98762c109615ef04b08238417ba084d0b208fe2417560c6b04b582fbc2f560a6b0ab585c1c130e1efb1d588d1443fdd2419989089fa47fd215ee980cc5b743eba1eec9ff4c3004610208e1140049fa618022ee91c908590417560c6b0bd5829ac180e09871e008fba45c822a889f74cdea418fd2ee9843285a14188a16450ff28205439ca09e50e7885bc4179e1df70600877c43f4a) (ReplayFast.packedGroup 6 0x1dfd1751c25f43cfa1ce30f768a494130d32a384d68301c2c0e17ab0535853ec3e7628a38f76825542da920a39eca830d27e4709ad0bd18d48c3a7a0b3d0fcf87bf4464735391e91c301c2f560baa9a91c7e9410ca09ad0bd18c9f42f560bab0e758206c2d36179b0aad852ec2cf614fb0a8385a1c148e35391d9087f3c18be158514e182ef43d7a15bd1d40852643dda1ce30ed2881d42c721e5d18164a70e18021df10432826b4600620c30ee087e5442fa16410f76873942b4a09710f3e832243dfa1d31177e4830e18021df1043285e8c71061ce50b2285e142de22443056685b3439c60c8904be858b43dfa2075191c8281c2c8208190435857043d8216390b2d82d6429312443860085e8c7d060a070b038781c10d60a6b0f3587aec2fd6163b1a7e87b042c82207504be879f413aa1ce305718cf727d0709ad0bd187bf412fa1e7d0e7187bb4445a08431641c7e1c13ea24838535831ea710709ad1a8187bf43cfa09d50f76888b42f0e08470435879ac17d60c3b0add8bc726a070a070b038781c10d60a6b0f3587aec2fd6163b04ea8bc7274071ec11501c27c4154216409101c219412fa1da50f7e8785470071e070f35858ea60070c010ef8821942f4609e50a72885f456fa16410b9887b046dfa0acd0b668738c1912097d0b3887bf45dfb3d4504f84dbf62f4624fd0e71825f43dfa0a07043587aec69fb09d50b1a493f63be208650bd18249410260c8904fa859c410f6234504f84adf6180208650bd185a8439422075051c825f429321e250e71485f6180209ad0ee087e542c821eed0f3e881d264fb0c010ef887e9410ca09ad0bd1823ac3bd61c9b0eed820ec2d761fbb04fd8301c120e0b8719d687f3c18be1585137687bf412fa1e7d106e829ac1436085b05ad872ec130e3b2104ea8738c15c60acd109e8279429ca09250f12832242932167104f885cc42d2216350fca87bb43df6156b04b585904527b16a10e50828e2427b0c010432826b4445a1e130f76873ec3df6086b0ab5879ec3a0e096b19ee8770416ea08f50b20825c43d4209f10a8685e142c4533dd860087e9410ca1635178e824443d8217850e7887d442c8208af0b11830cc2c6629a50f5082d4c29a609c50e868792c16961dcd186ec7334395920dd84008300410ca09ad0e96831ac3eb615db0e9d825ec15f60b070edc87bb43f2a33ed0f438561c3b0e086b0f35855ac3ab608fb062d82aec3c3609d51d908e4745e3a16450bc2873c42fee1623164e828843d421d0d0ee6854b4169232550e5685d342c6a09110fa8820cc146615530fa98254c3e960c730540856a447e92c9d8600859046ca215c10f60854342e3a15750b1a4bc7618021df10432878542b4a0c890e9885b3413e2163505508eb52723b0c010ef88219413ca14e5160e859044c3b17310f60827c42c6a16710b6683222583b0c010b50825c439421ea10582827c4147216230a4c8543414b21d750b1a4cfb6180208650bd18738c445a0acd04218789413ea171d0b98825a46ddb1e610b2049bb61802086504d682ef43d7a15bd0f21885b414d60c6b057d87bb43cfa1dfd05ea8775413ea16f10b98874c415e216410a92879843c2a17f70b528c5b66e5a08ae90b6c77c410ca17a305758286c10b60b5b04c38ec8429321ce304be8769440ea1dfd0f1c82f543baa0a5104fa858242de215250f0a4ceb62f461cb51a9c877f417fa0c6b04be8a6b62b7a251498d6c2cec3e7617ab053585a1c2c0e3c010efe82ff412fa26809e56c26b417560c6b0bd5829ac180e0b8704c387bf45e5b222d14404dcb63f4a08bd05de87a3c2d521ec51c9687e843a2236750fa84e4b62be21fa5197282c44511a1e51197a8d6e44bca172505044c8b6177a14989116c5e8c3d7a1efd04be8b3e2485b16cd0ea44e0b62f5614fb1eec4c0b63be209ad0b1c878e42cba0a5105e4859c43a1933cd8a4c858e2479b1dcd192a872b25b9b0b3b0bd5853ec2d0e3c011eec4c7362cc61e1304168c2125d9b17f70f308bd324d9b1ead05d1876442ea208330aa985a2c3e960b2b04b68598c14aa082d0fde87cd25e9b0c0104d68749c2a2e1def04db87e7c14be17f70a6e827743ec2380094a6c20043ea2162105a84f9363dfa17d904ac4d9363b7a1ce29326c5bd439ea1fe30f214c936135a0bab0635825ac2f560a6b0ab58301c130e1efb1e00891125f1b175b0f6d876e416093b8d84c882822571b1fff0aab85b5c3fba1fd696c6c2eac2c81358d84358276a4b1b1fff048787b8410bd318d843285fdc115e16450b5287ba4190a171904cd85eac3db53c8d840082a0410c209530aa98774a511b08010f568f0342ea2360d05408254c3aa61cd30aa982d4c15a61e330fd985bcc3c5617b30565828c47cea300d04b64d8362be23cf504c887ecc1412155305994f03610660a330aa987d4c71ea0c7314fa4c0363d5a15ad0ed482d74110609190ebc82c8c2ff216e891fac7ab44bea2df59f3a8c7d26beb2165197a497d63ea23a650e8c4a7d616ba1d1898fac2d7412d921f5860082084184209f89b7ac5e8c3b4615a30ec18c70265eb36b9040048bd617720af89e7ac20042f421e19127ac74842ea138f58400857c43d5a0953059987d2c15020a0904b685e8413220ae91b324f5d670ea17a296bac25f439c535758bd18768c2b46098318e04c5d62aa61f4b04b64f9d668ea1eac973ac7a44147136758419830cc2aa60b530b39875cc58e93c7585958598a58eb089905cc4d1d63a320a9d0f0c4e1d6112616930b064c1d63e5631d8903ac3004394216a1049c4ded618021df10bd182ef4396a2d3505ee8c20429aa0ad5117c88e1429f61cfb057d87bec2f56086b0535855ac2d760c070f3d8286c3976098704b58f0042bfa09d50fea830d4159a16cd0f608738c1912164105b88c4525a6b34d505fe8301c140e16070bd5821ac14d60bab0a5d82eec2cf614fb0f5d87cec55aa09d5121a4d0d63ad20b58921ac300477aa09d70b8687b5c2b2a16d5061a87a8475a93bd58600826b47daa))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22bb846687d3451352cbb8bc882822697708cd1cc0492ee180e0a070b0385eac10d60a6b0bad8736c110e0af90f5182f0c1771233b969d87bb27a770a6905ac4b4ee29f60afb0bd5829ac180e09871e00857f27c77358d0f434b8ee10ca175b0f6d83214150a0b850edc488ee14d20c9105ac4b0ee190a0bb89a1dc2194135a0c07050385eac10d6175b0a7d8736c3dda166905218f62a67b71e151c01857f27bb7086504d685e8c137a1dbd0f76853ec15f617ab0535820ec130e3c011f908738a65b7089105de82d6279b7179b0aad852643c7124db840d8586c2f561e6b052d8316c5eb71c990eac4dd6e2b821e5893adcde6c18013b5b8ee48564a56b71dbd05c38784a46b72e650b824f56e3f4a17390b548f9d24ab70c890e718270c2c5a159290adc7ffc2b5216a9051882af4299a0be2952dc570416b1325b8b4d87b6c3fd20c84962dc796c14d60ada922dc7e943b0a1556942dc300410ca1f05044285a946f3716a10ff449e6e2e0616629dcdc7c8c11461d4311cdc2c0c2cc53d9b8fde87c4a5b370bcd062a82fd24b3709ad0bd1874f4167a09fc90cdc300416c23a24974dc2eac18d6096b0bd5829ac2ad60c0704c387bec5e01349b85d187ffc2a260a7c944dc57c417460b3305958ad425e3714db12f589c6e148609f89d8dc7c8c12a615530f1548c6e12a61753168dc554c3ea6083304a587ccc6091311b8432853ec15f617ab0535820ec14362a1b9d9087852643716870ec385eac2ad61deb0f0d8ec8413e1281b860085e8c12fa3a810e71853ec3df60c130bf185eac2ad61fbb04b5885ac2c8125eb84d68266c29b617190a7c827a43dd21eed05dc85bec3cd608da9975c21943f0a30eb126288e443b7217070bd585d6a61d708650fc285c14498a239113b5cbcac3db53b6b9f1587e9256d708b90fd24cdae4aaa1eec91b5c7ffc3f661ecb0f0c854643b52175c94b5c7ccc1411316b949e8300242d70c0104e08770413e9366b860087d846dd93a6b8600831843ac216409135c2194128a1da29635c21942f46094514604e1ae40ea16409435c7e943f260a369035ce45478013fab8b838261c3df608650f228ad6257570c830bd44ceae4d9a0a8091d5c53ec15f617ab053585c1c130e36f494d5c78743dd931ab84328d4e4128a39309755c7d446d5717510fa08862a755716ad0556830b4707122ab8ba885e443b2232550b568e0e4155928ab992a85ab261571791061689de27e57167b1795c5eac2e0d372b8ed2881d24e57258b0aab4ecae3f661ecb1f3a85d743a313d2b852a82ba42941352b8b16825f45e71392b84b685d743e9615530f654f8ae3d8a17989715c28242cc61fc51d15c729411c92a2b8fd287ab43b2217511adc820cc18660a330b198554c16a61f530a6985acc29e60c8b0b4587d2c16561ef306398292c2a160b4b0f6a8c764459608e519a5825b415d20a550a8c82274166922cb8af887e9417460965063285714138a0a0904c8820dc2cc60a2d055682b242b620c8c99a5c76a452961e190efc856e26a9708650f228b56459b1294b8f56876a412f21ded0e8c4b92e100215f105d18598c4bca0b2b0a5582a042aa60ad30419822cc771a17509825c7ab45bea1d189fc5c20cc1866155305a9859cc3ae6338b844c85e624717268b0fd24f62e3df209f905c282ee24b171fa504c285d5a53170bb904118564a43171d9105404fa2e10021ead05948cc2a4d171d85051b4ea2e3d5a15190f0c85fb42f513c8b84d6853d439ea1e1d0f988790a51171fa50b818571417c53f0b8fd2822e4181d370b8fd2822e42c6d3b0b8540856a43c31330b840087ab43a521e190b1b4d42e3be20865062287cc43c2a09f106128d5425c170c010432826b42f46200b0f8a82254163e0a9f0ea7877bc39721cb518d685b524017086504d68bdcc39720ab904e38733c2d9e174f05a782d5c6be71cb50aca823846a720bab0635825ac2f560a6b0ab5823ac167616bb0e5d87bec2daa34f384aa827543dda1ebd1879c7f54186a16cd0b484bdce7ce62fb311c28229c15be09df0acf8d4e417560c6b0bd5829ac180e09871e008ceb27ce709c70e6785b3c169e0b570e5a8d4e417560c6b04b585eac14d6156b06038261c3df63c0116a04bece2f463e330ea385b5c2fae0c370e5a8565479661ebd0ade8ca8c5d663c010e71825f43bf92eb384d685a1c130e17ab053582cec15f628a29e59caccc78020bfd06038281c2c0e17ab0435829ac175614bb0f5d87cec42652b338b438261c2b0e17ab0535879ac167616bb063582aec426709d51f6a4f8ce3be2086504d685e8c4ec61ee5040a8585418a6165312498a64c49a6375305018580c3c060a5f0f70856546a721d0f05d587eac18d617ab0435829ac3f761e7b050d85bd429ea08f10e9885d34121a0c890ee682d24395a28851a69c764464a924d384d685e8c167a1f9f0e5a8d4e47a4609fc9ba9c30043be217a30e7185a1c3d0e09870ac38761c2f56086b0535879ac2ad61deb0b5d87c6c3ab60c6b057d82aec3c36217d1ec987df413aa0c350fea87b041292174d0b2083224144209710e5082d24479a1fc89ec9c30043be220750b20827544c3929938600877c42f460c110f088769c14ce1d270e71872d42b2a1687061a8d24e2f5616ba9249c30043be209ad0bd1874f4177a1ebd0ebe8944c142216110533878e439c62d138ead821ac3d0d2513860087e94135a17a311f18738c3d0e09870ac3821ac14d61e6b0ead831ac15f60c5b103a8d4e43dda14990b2087f3c18be16390fb0856143bd2316d0bfb48f8e135a17a305018580c3c0609030fb68297c3dc2159504b08d4e417561fab063585eac10d60a6b0fdd87a6c3ab609db042d85bd4293208f10b1c87c14103127638ef882194135a17a317d18280c3c060a6704b18297c6a721cb50aca82eac18d617ab05358776c10761fbb06038286c2dea0bfd1d9085bc43a620bbd06448549447412fa38600877c4135a17a31f91830443c221da70e93872d42b2a20a30f5e856f46546) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16690e6d853e278df1deb0bf58d1be2f560a6b0b438581c60df3c011c3d481be5f5e3faf926985f5a5f5f1df10bd18bcbc7d5e21af04a687534169a155f0aca87cc4735f1fd50e7a8920c137521af94578e2ba7d5f09ad0bd18280c3c060903046f856543e6216f5057c829ec2ad616da9c57cf0047e5d28af84c38c2be14d60c6b1a9c4fcbe5d3635389797c775c186e37b49397c59a41486171c9597cb4bc665f08650fe7831142dad2d2f946b8b6dc3f5e1d271497c2194136e1def0a8b82ef4745e08250fe74e8be10ca1f9f196785b9414be0b9f04cf87f3c405e16d69417c25f43f220b4e9017c26b42f463b21188d8206c2c361e1b0bd5879ac2ad60a5b060382e1c18b61d870f7e8f9ec39c6097d0b3e872643dda166904ac4cb3e3be2394f058687c342dae0a5f05cf8267c3f9e159f0f988b23c661e274f8b438761c643617ab0ab5859c412361e1b1c6b83222729f1fa50bd78549c3b3e0917062f85e7c2fee0a5f05cf8267c3f9e08b906148fa3c2dad244f86038281c3c0e17ab0435879ac103616870bc3858ec7cf61e150e7182e944b1e0a9106444963e44062fb7043587e6c2cb62f5a9f47c7cc4591e330f0b4385eac180e0bfd045a82e847a1d2c8f8ef8821945f6e3af7043587bf41836151b0f038e35c3cd60c890b1d8f6da661f17a31e078738a7a1f1df1043285a1c3b0e17ab0ab58246c10761e1b1c6b87854191215a5156382d3a641f0b391107c7e442ea13c0f8600877c410ca0c43187b8f9ec4aee0b870bc387e1c188e0a690bd5821ac14d6156b0b208206c2e36175b0fbd82fac15b60b1b176b82be471ae3fb705dc4ebde135a17a317db87a4c2cfa086b188d87bb439b61669138d4c3de3be2086505d5831ac2cd617ab0535879ac29b6083b05c38286c11b6247692bbc27e410ca14db0e6d82b6c2f56086b053585e6c18760a070f2d878543dfa09590fec8726248ef0af912028785417721ecd1fdbc7a9419112fb7843285e8c18760a070f0a87a4c3df923b79728829ca7b6f0ba50f0a4b6de10ca1ee505f2858542ca60c530fcf82ef4446e1faf0bd1877bc136e0a5f05cf8267c2a2e1fcf0e7185a1c3d0e09870ec385eac10d60a6b0ab5877ac12360a5b0f8d823ec18d61e1b161b898dc2dad29378a5a8bd1c3ea121378600826b43e2a0c95061a498de18020b5906488bb5c2c8122378ef887c24662d2c378fd78297c3f9e0c0105348e39c2f561deb048d82e7c78021e8704c38761c10d60a6b0ab587c6c11f60c6b0f0d85904133e16d7176bc30043be21d2d0f988e35c19120c7104f8872843d1a24d78f1687f2271af0a9112164a35e10ca3c671bb382f943f3e0bbd102b8249c3c2e0baf0f0f82a7c2fde17cf1e0087ea42d0e09870ac385eac14d61e6b04cd8296c29b630e70fad8316c2e3209590f988726429f21ee905dc4815e7b2e082f0aaf831bc2e4e08df058b87ea44dce3c009ecbc30043be217a3138b87314158a0c27040b8773c3f520959052d8596c3cb617ab0435829ac17560b6b0acd82b6c2e3214f91b358866c2d421cb10af049c5e662e3607108b8d05a662f0c010ef8830442c22088905338e45e3ab23c01188bc814414b521178600877c43da215d10b848315c13ce3c010a7c85a1c2f5614da9a0bc3004135a17a313738bb9c140609030497873e429b61cdb056d8b1ec2f56086b053582eac16d6159b0f2d85c6416b2366b19334bb9e59ce0a2f1e0049b9e2d0e09870bd5829ac61ce3ce786358d9aa59cf38fb187385eac71cf168705cf8f00261cf0c010eb58266c14b626669bb3c2ef47ace236717d3831bc5ccd236797d385fba7acf086504d685e8c167a1f3d0b1787bf4104a1fa915c34b99e690e36a704cf4999e2e3232db05ac8c99e2d420c910af04f19e1802086504d687ca4115214a9059b85c64177a3f8697d3c77c42f4621a7046282b14184e081705d785bbc3b9e1fa905de825647a8e378690d3cac9c177a1def1b53c30043be2086504d68829c3da215d10e8485c2413ce08250fd48f51c6b0d20a79d938771c3f523d47187d8e81a764f20c719934ac9e177a34869993c2ef4173e2e070ef8821942f4628fb187d8d71c29ca1e250b128d9ac3cc20bab0fd5831ac2cd6324d0bd5821ac14d61e6b04cd87a6c13b60a1b04c38236c2e320c890e71876e411262865053887c126b8f29c70bd582eac6cd529c7852d8301c12b23ebb1b358726418d60a6b042d4ab1e3f2232c797a385d42458f17a305d5831ac2f560a6b06038261c7a021efc9063c2ef47a8e1fce97a3c20cc2c6615530a6982ccc169636d905564f51e18021df1043285e8c104a1fa91223821ac3f36165b05ac8256418220ac50e4c879f413d21efd151c85c62488f09ad0acd8281c2e320c5d0f7e4fe1e104a33870acd4de1e4ff621fb0bd58296a570f0a0719c3ca4e412b1238785668310c590624049ac3c53e429b61cdb056d85eac10d60a6b0bcd853ec2d0e0a070f2d87e1c3dda0959111687262690f086504d685e8c140609030533824bc104a1fa90e7c8536c39b60adb0bd5821ac14d6179b0acd8281c3cb6171904ac8f93439312e0793038d81e3f521fce9303c7f3c740f0c010ef882194104a27fb11fd830442b020b590b2d821ac16d60a0705fe82ad42bc127fb84d68324439623d7b05ac48fee180221fb0bd5875ac13360a5b0b8c8cb6c437521fb8600826b4175614fb0b2087bb43f2a0a430b8e857ec10d6159b0b5085c6271f71f3110bd4a3ee3cc22100987dc30043be2086504d6820943e62217b0608858443ab23d7b852d8796c2f560a6b0a7d82b6c4e361eec90bdcb9ec6cd53e7b8566890125cf70bab063585eac14d60a5b178d8216c39320958963dc536c2f560bab10cd4e1ee177a2d50943dc72d460f7159505de88e527f77168d12624beee2a220a089bddc57c42d121f109dddca4e4140d2bbb8af885ab4155a15891bc487c441666155305e94a6ee2d5a22bb0556486ee2d4215e09f5dc266c14b63e4d0b8c49aee3d5a0ba30ffe8200c2e45) (ReplayFast.packedGroup 6 0x1eed04ea859a4186a1fd50b8e9644615224a10b488c21947e5e1e151a2f8be7ac2230c01043285b94764216b10f50830042daa16a139088be7cb42317a30e96928463fc615ccb908c26b43a5a09f9057c859a417721eed0642892ec14460c4cb208c26b42f461d2d0b9e87cf43ec6156312cd8281c10d6165b0f5d85dec3ab21fd5054885732cfc309ad05da92f8429da15971fd752f86180209ad31908244411220c9105489228491c20895064a82a7c2f024ce138f082cec68de1f3ab8f0c5b542f1a4ae10bd585a1c7802387b05038581c10d60a6b0e6d87aec2ed662e0b570c7ea413f14ae18eb58536c2d7662e184f087f543f5217750fba827e299c30865040a83114108a387b0b03829ac2ed609e0a470c21949cc21fe5040a87394188a387b06038281c2f56086b05d58206c2e3614fb0efd85a1c2bf617871f3d89cbc186e5d6184d685e8c39c61eed0ab3830043be216410644830042f46167d0eaa82a84394216a10fe48324c12b94e61ab308dbbc186d56618600877c410ca17a334d08301c140e16070bd5821ac14d60bab040d85d6c2976168705238736c3d7617870f9d8f0047cf61ce33bd08590419126a8105d28867c3d927680bbd0c30043be21fa5046887b442ba21e470ff38725c132e08570a7c82be418521fa90fc18539c2cae08b90fc98d3bcb3430ba1149b5a68618021df10432826b470f609fd0b0a8f0042d0e09870ac385eac14d61e6b052d8536c167616bb063582bec157609d50fea9a2843da215d1108b82be42cd217753c50c7bb410ba16d4b450c867c47fd48a18ef885e8c129a1d4d05a682a5c3c3e1fd50b5d87aec137617ab0435829ac1756173b063d8ffbc2f1a1dd6b190c77c410ca17a3349082534152e1e1f049f8c1ec3ca6081515f790102d24360212e108315c9c415121852d8596c824317ab043585a1c140e306ea710d48842f5616bb0603830d470f63c010ac3827543cd60abaa910c52ec2d0e3c013e10c275441455c218600821949d8257c1040a8e1ec180e0a070bd5821ac1756165b1e9d85902c0430c0104d683254153e213710518e5542d7557c186009f70416b20a690b2082eac18d617ab053585aec397633febee0c3004135a17a3052d8596c3cb617ab0435829ac17561687050382b6c2c82387b0e58829a478020a0304fc53b0618021781396092b04c9822a9f1e008c144d5014ac1aa6082192e583086504d685e8c140616030f018240c16c678c12a60c2054c983387b119c8828af183086529a08e1ec3dca161535a085eac2f365241057c9dd04e6821d58bba0c596c12b6086b0ab585cec3b766640b5a0c536cec820af8b9a0d55043931534185038581c10d60a6b0e6d87aec3e766641057c5550618021d2d04fe820e4a4820af90a589e904b08276410bd585c6c3ef61e2d055087f22ec830b3b0b5d99906d5021f750f1a5e9063be24c4106449aa047d2a081aa920c536c15b617ab0535852ec137633fea620c77c429621f750644878d46926081aac20c2a342aaa0b71354085434584a0b3aa020c21943bae72810b0a85b9470f62e9b06038281c2c0e17ab0435829ac1036175b0a5d85a1c148e1cdb0f5d85e1c3e761ed70600877c42f46159519ff832441522164106449aa043d9217571f3d8738ced032f9f0fba85dd468760af90b3e8a62ad5030c010f5085b52e5030c0104328fbfc105e15952f008e1ec5d360c0705038581c3c0e17ab0435829ac3cd6081b0bcd82eec2d0e1eeb054d8596c10f61f3b0b1d8785459b2630106489b4042c821db5054689652c60317a3143d8963c159a1ce2b680c77c410ca17a3064882a4415620c8905d28569439c61c990566825643dea08430eb45780618021df10432874b43dca0c531e0085a1c3d0e09870ac38761c2f56086b0535879ac2ad60a5b059d85aec180e1f1b047d831ac15f60abb0f0d827f447fe0a8d19ff8324415221641064482a84394224d699ffc2754186923ff8600826b42daa1ea1042e859043dda0c910f3482d627dff0c0104d68ecfc3dae159513bf8f0042d0e1e870bd5821ac16760c070a9d85b5413fa1ea1042e8f2cc2ea9277f860085e8c70f62e9b06038281c2c0e17ab0435829ac2d0e17870f9d8f9ec2daa1ce30f508963c54ff0c910b204c9fe1802086504d6874b43dca16531e0085a1c3d0e09870ac385eac10d60a6b0f3585bac14b614db0b5d82dec180e090704ed831ac3eb60afb062d82aec13fa09d5139f83244152216410b58857343faa1d950f768590c3f3a0c5d057c82ee415420c84939fc977c13593b3f8432826b43a5a219f1faf87b942ca63c010b4387a1c130e15870ec385eac10d60a6b0f35855ac2dd60a5b0a6d85aec2af60b7b06038241c13b60c6b0fad82bec18b60abb0f0d8313413fa09d510ef85734152225df8eac82d643932166914404877e18021df104d687f54146a1d9505ca82a443dda16430b20832242d621f9d062e82be416e22c3a9fafc219470f60c0705038781c2f56086b0f358206c2eb614bb0b4387bac39b61ebb0bbd858ec3c2a1cd51c2f4997e15221d489d2fc5e8c2d620a9105ac8963c11f232649a2fc967c2d62379e9c2fc30045f3e259f1bcf827042d612f9f84ea87f526f3f1df1043285e8c3a5a259f0644857343d4a1fe3117a4967e2f460a9104e68963c39c5219f8ef8821942f461595154f8913c70f52a9f8600877c410ca09ad0f728f0042d0e1e8704c38561c3b0e17ab0435829ac3cd6156b0a6d85aec180e09db063587d6c15f60abb0f0d827f413aa1fd5061a85b342eea1f7506488322413f20af90b20859a417721eed0eb882fa43f3a0c849ff7c30042daa1cf50f50872c42c812bef8ef885e8c6dde24d310d7825343a9a0b4d0aaf828bc2b2a1f310bc68e6ba6ddf08df049785e347d5d2aef84328585476423a091c3d4b3be515e3c009a77c2c345ede092f04f3828bc2c5e21af0bab4bdbe18021df10432881bc3da209d10ae885c242b2e0c57058b8559c5b0a15951e37827c42c2a387b05038ca8c10d6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1675060e82652bb5308010af897aa42fc21fe10b00906a4f353152b0fa99e7c2d3531fa505d18598c154a3e64b0d4c7c0c575541a9845187c0cf5915ea98f5691f24d55215530fd9878ac2a321f230ace94522d5530ba304a982ccc13161f4b0595954a4e95208a33e1488e6ae95308010f56824ac2a561d2b05a987d4c29a617d305c5828cc3a960a730a56874642a325329054082ba43a42096d0f818307412ea37bb0aa854ca610020ba30a6082b0418ea097504da82c0c428155298400857c43f4a1ead05d1823343e9a0a090b3187294f852092b0a95874ac16a61f530a6987fcc12160a730472874642a321fc50ed4856a48fe2096cbe14c7c8c3a865148b614c7e94174617771f4587ecc10e60c7305398554c16a61f530a6982cac3fe6090b0ea5874ac3e4608a305818320c8e9147c98400857c43f4a1ead05d1854542e2a089f048082eb4f5921e2b0495854ac3a56155305a987d4c29a60b330595856cc1716090b0539874642f520c830b3a821d43d120a790fa69f122f5931fa505d187c8c11460b030641923242f521d190fd9821cc18e6155305a987d4c16561ff304858752c8e9148c98fd282e8c136615b30ed98554c16a61f5305958782c2a96080b23a4c598c16261d130472852b4119a1fc4a9a4c200429820ac10b3a5f526100215f10fd2852b414ea08750e6085ea43fa20a7905048732411c971499e0093222a29315f10fd287ab4174608a3362487c0c16060c830466825b43e9614cb0aa987d4c2fe6160b0f9987cac5c557c4985048e8ac2cc56c498f5682e8c3e4608a30f8182c0c12da1f4b0a658554c3ea6094b0f958842429597f89853996e2429a60b030e958228aaf131ead0a8c9ffc42b3a3b1aadc4c2e8c3f660a730aa98534c16561d2b0b318750c3e456d89840d8a82414361e1b0535855ac15f61d8726445a626623630813b448ec8410361e1b0bd5855ac180e4e898ec38b502ed130865188d878546102083b0b1d85eac3cd616870f038b502c513157106428276c10d61fab1a9c5322661022d40ba44c5e6c2ab633ccb244c2eac12d617ab0ab58301c3df6308105fe54226100215f10fd287ab4174674090e8c854643d5276090aa98582c12961e2b135d87c8c1146096d05818232c29960acb05a987d4c15a61eb30f9987cac39a61663054082c4c3a2617210e9082394295a0ac90ec482822ec131ead05d187d2c12da1ffd060189aec12560b53049985c2c171609952e04c21d42cea08cd06185d0263d5a1fb305398554c29a61f4b0e9589aec12d970098f81826a4114623b70e8c5ffc6efe20800aff8c2b2c15020ad30e695dfc63a3215190f5491fc615d20a80bdf8c7ab42ade14ef1ffc8582c121663f18aa987d4c3e960c730a95825b42a32159d0f91597c63d5a1fff1c955e7c614661550acf8c7dcc2bb169f18af887e943aa6175305a987d4c3ee61f33050482e44114a0bd8ab78c8cec135966f18b0e855a28de315f10fd282ccc2ee60a09045282e443bb162f185d182cac13561f130b315b3c618021df104d68d4e42ba20af90a7c874742ad168f1857b8595c6a7170f18f1b8539c6e7160f1840097dc43d597f718fff8ecaabee31d150b8a826bc183e2540abb8c23643f31677184a98734c2aa60ad30fd982b2caf2173718a5d82aec2f561e6b06038561c72496d7191c58916c161d75718aa9853cc2be609b918e25e5c610ca14db06038241c39f247d105fe585c61802086504d682ae4104a6a710f94852a414ee15770a7b9448412b16a718ef887e9410ca17a333f099044ab620a4d04a682d34394e1497054b879bc3c3e17df0f1f824fc2abe1fd50b5d87aec3b7617ab0435855ac1756179b0a7d8281c12b6387b04fe8764c3ca6273f0e9f8b3641222088d0507822e4185259a0aad8c3004135a58d12e9882254192a1e17054f82604c0426dd1044882a4499c254b10bd585a1c7802387b05038581c10d60a6b0f7587aec2ef6176b25889d2c413c216b135705d2c655de50b0aa58c21943a5a16bb05bd8301c3faa387b0b2985732a1630865040d85d6c2d0e3c011c3d8281c2c0e1e070435829ac3cd61ebb0bbd87cec2c761fd50b6a878543de2379eae98c300410ca09ad0bd1980c4188a6a3105018240c18ae096330c8904c4bda20af8a098c30043a5a0b310b2082eac18d617ab053585aec16f61cbb27885a8c618026dd12c189734470f63c010b438261c2b0e17ab0535879ac2d760c6b055d8ee52b0630c010ef8821943da215d12018580c62ace75d0a018c2be429f216692de885eac180e09071c3d91f463ca616530b2156f46297616871e008e1ec140e086b0f5d85dec13aa4b10b6e8c536c82421cdabae8c300410ca09ad0bd19734470f61e53040a8c9fc1406090330c895b44bda314db292085eac19222d8cab68c3004a5a21cf90534859042d620bab0bd585baaa5a309ad0bd18280c12060af8ae68c3004180e0a070bd5821ac1756165b111d85902b1a30c010432876042f02168123c885a143fca08150e7283114170a084505228e1ec45f20c07050385eac10d60bab040d85c6c2eb614bb0a7d877ec2d0e1eeb0e6d87aec2ef6178738a882a4467fd71518ef885e8c3a5a0c890b588275496221fd533288258c2b996651860082ee43df233090554859a417420aa10e50975843f921e130ee685d34146e1fa50fc9852b412961d4b0aa987d4c3e960c730a9589aec9f220bd70e6b9de429f23370b1f455de462aae57918fd2822e46095479184329ba4470f61e530b0a946447802168704c38561c2f560a6b0f3582cec2d760b7b04fd82bec157643110b6a82584767d519184b0830dac3230a91292082be42a620c36b748c77c4135a17a306038281c2c0e1e070bd5821ac14d61e6b040d85d6c3db614bb0a7d85a1c3dd61cdb0f5d85dec3e761d7b0b1d9dc441406090304b182be4de220a910b24878d2de231d2d2788c57345f3d771186008f004d2220aa104ea830d415226110a588c5e8c3a5a0c352c8887f52862309ad0bd1874b43aaa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17630f3194314a98a6cc58603933162f560bab166c55316b18a64c584c3829ac18d62cd8ac62d32243df6156b04b58b362a18b08651f459e014a68a16e50ef29cd14171a5745a042877f4762a17070bd5853ec2d0e4c88b9a2da62450d55345b72287c649a8a0a4f174d9b5166a720a36a6a2c2e34810a1dfd0bde825f4762a17070bd5853ec2d0e2f01340285c3c3e1e5e458bb482762dc8b1df10bd182a6481f247852e2282e345ab240850efe87a4c762a4e850b838fa2419115c458ef882194bf0a4845060385eac10360c8905d292814de0948458ef885e8c3bfa1e9327429b62419115f8585d5825ac2f56156b060387bec99114785840087ab4135a17a30b438261c2f560a6b060385c1c15f61dfd05fe85ef41126097d0b3e87bb413da1e1d04b69fdc43d460a9d0f5487b3c1502085105ec53a1610ca09ad25029bc14171a68052042877f42cfa3b150b8387c1c110e17ab0435829ac2eb614fb0e6d82f6c14760bb91c4a87bb43c2a09ed0a92989e4fee1408599e08be1469622d3ab782c7b3c8e0a1eaf218285e34146d47058f5685da47b4a1e1904dc85fb4140a149d04b650c1610020c010aca924142c0e0a6b0f9d82c44d50215510b20856444b8949058efe8b5042cfa14fb0e7d85eac10d60b3b0f4d8276c2a761e7b0b2385b54d50264f90baa528163d5a097d2f3c877f416d20c070f0c85eac2fda777904b6937e4293a2d9abc02c2c3c5ab270f0b402c570c2b46170715a08221ac00b09ad0b438261c2f560a6b060382bec70820bfcb3fcd6be413ed47f98f5682cac3e5615530fa987ecc299640f90a8c874643d8e08e9157c537e6180e16070bd5829ac2e36169b0f6d859ec29f6168705238221cf6f215df0b1682a34184617711dc88bb142b260c39171d56be62f8e3ff9207c87d4c121552f9a07c9d3e43ea60a0b048587cac95d14cf98a5a8cb1ae9f31d1904d49e3e2c9f3162d0bb88bb12f1f308010f56874642a321ea9047487da4c0f140f98ba9831cc29961d1904d497ee2eef317a30b4390de4bcf21ce2bdbcc2e344ec15b798f5682e8c297a16e304b687d0c164543798ef8826b42f46081b0b4d85e6c2ab6168705238322429321ce304be89b943c72081905e4859742b255e7984be9d2242f560c070efe8c20439f60afb0435829ac3ab6085b0a4c901e2c4f30801060082aa43d5216f90540872c4a8f30a210b20591e610021ead0e8c854643d5209a90e74853a4c0f35ff104b6501e612fa1638bfdcce2943f495fb98f569ffc412d94fb98400857c43f4a1ead05d187ffcf2d2700921b49d2e43a52172905a38759c3a023e8b0fd9821cc18e60a730aa982d4c3ea614d30e9982ccc2d660b2b0eb98572c12161d4b0e9587c8c11460b030b3182d0c2e860b130e89821c411ca0aad0ee282824397a0ac904a887e62e97308010af887ab4a3b20c8104688251c16ce17e7050b8525c3d2e1f970ff89a764c07245390aa98302c3e960b2b04d5825b4ff1215190ace873a43d3a08e90f91854ac3ea6090b2574994e6105a1f12a29cc7e9410ca1ead05d187ecc2c161e2b0e8c8546411ca1f2304518259c155216a905b485b14178a15430ace8540c3dce096d06228532c3ea61f2b0b3182d0c2e861d130b8b8579c155a1571045a8245c3be26e990432580e63d5a0ba331ec8554c3f661e2b0a8c87c8c1146159d058982c0c12da16630a6587d4c3e5563d98f5682e8c18161f4b04b69fe242a321ce9047482a942e267f98acecc25847fd169d98f568252cc7e21d4aa8ecc20043d5a0ba33f74824542a2a171505138789c2c2e16b70ed78287c2a3e149f048082c0410da65e90a8182c0c19060bcf322c9696486b25f590a568252c3a9615530fa982cac2a561663058987c8abeb30ba30b898598c1656172b0aa982d4c3f661e2b0b15854643e461ff905e685b0a86b31fa505d19f964295a59590f918744c2cc6320514b282caab2b31fa50f15854ac2aa61f53144d8242c70097e598af887e941296174b0aa982b4c16661d0b1c0282822b4b315f105f8931642aa6289b0a568552c16a6093305c59516298b31e330ec59516618620c74b22cc2e8c119a5f990b31894e41656155304a590162c0b308a50b7450166185a7f998a5a82ab2bf3315f10ef887e9410ca0ba3210c87c8c2a861d13058982d0c2e861fef0b9782e14f5320a0905998554c3f66160b04a5874642a3208e505568735c15520b690b62857bc116a1571374cd8a242b1a0ae50b7287b943d4a5e18bd4cc7e9410ca0b493d8c854643f660c730aa987d4c3a6616b304858752c11ca0aad0b62822d439ae08710af7855c41592158d05c88553c397216a531449a6242bd23c0119288c86af6330b69298c874643f661553230c54c663be21fa5043282aa48c3215530b058252c11ca0aad0e6b85b142bde08b50ab885634c5120ae50b7287b94bc336d890644854c413f209f111a28736a8c331d330b5982ecc135616e9043898fa411b20ac8a10cc57c43f4a1e2b0a95874ac2aa61f530a69874cc166616b305d9853cc2be609ab115d828cc12160a730504826e43a3215190e52823942d32159931f485d0c2c0a17490aa858fa6174616e936f48544c8de16de9b07887c4c10e216d90564597a61146092b0e9582d4c29a6093305c5829cc3a3216a92e045fba6100215f10f569f3a4ff1215192bc4856742fc21fe13cd487c8a95d31fa505d18598c154a0bc504725f3a6100215f10f5682e8ce812096d0e8c854643e9608cb0a6585aa42aa60b530fa9878ac2f661f730f9587c8c11460b030b3182c4c2a261743284487f84102215010eec85ba286d31ead0b36879b43f4e17970fd69d0243a3216a928445e5a610021ead05d19b0a4e0d2166d0ffe8300c3f4e17970ed687eb44d7674090f15824ac2a561d190a8c8554c16a61f5304a982ccc2fa615b305c5828cc12161d4b3ea494d24119a0a810f88874842aa170698400857c43d5a5da90640853442da21e0120d4824ac3a560b530a69856cc2e160b8b053987464c352) (ReplayFast.packedGroup 6 0x1f1d1ead82aa42b521d5705408ba6c144216410ef8826b470f60bbd05ca83244180e0a070bd5821ac29f6165b0f5d85dec2bf61eed05ac878d4d5ea15492d0859fd6100255153d7a997c4fee21cc339ca5cfd610ca09ad0fc287914148a0aa30fab8555c3dae17572a8a9e6543aae387b05de8301c140e17ab0435853ec2bf67af532f89fdc43e3a0aa90f76876542e397af58f56877b4fb296af584f685c7415527f70a97ac2194a76a1ce53a7a913d414ae4cf584a28259ae9eb08650b33825142a8d44f5ac7a962543ddd58f58432943d439ee1e452b6a543d610ca5f7504f78251429ad5f75a23a82f5c10ca0a370fc287914148a1f57041b9fee44bca31d9059585cac1156155305a98534c2ae61f730ef9825ccddca15670aab85d5caa2a79950f8c8755cb76a2e9b05ab83004135a387b06038581c2f560a6b0aad853ec3e766c750b2087a8440ea16d50f3e8f902d8eb08010600879043b826664b23ace1eca16944758432825145c4a0c450bc28799c137e14bf0a9787abc63b20b2b04558554c29a6157304b996394d1e15bb58f5685da4bc8a089d11b554ed6c36a1e670f778599c13de1657052b873dc137e14bf18ec82cac2aa60833051b8fcbcd66a0a4eb0dad1954acaa6a352d5a93f5411a21e470bb387f9c132e0857355a56ad6c8aa17a2b55ac5e8c63b20b2b0aa9820cc816a156727ea853ec15f617ab05358301c2e0e09870efe82ff42b4670b58ade88b02a16b14b53fea8755a816b0c010ef887b8411c235390f6882744ea6a4b3505de8739cd66b14b53fea52cd617fa0c070b038d2c42f560a6b169d85a1c110e6f94ba9ac52d410ca09ad0fa89ff5412221ce71c3d82ef478de0a070b03827c410d60a6b0ef282a6c2cb6088705ac8768cb46b1d1d0eb45a8d6100215f105f08251c3e8e08270ad38319c4bca31d90595852ac2aa60ad30419822cc296a1f510ba8876442f22403597dd82a02ffab1f510e8882c445c954fd59a9c8b364f7aa17071aec8221af7ab1da30ad18540c2a86765506038581c696233c10bd5829ac2d0e1f3b37ca9ee54f5aa49d50be387cdcb9a949d58400857c43eae56d52e6a85f843fc21ea70fd38a6942aa156d58b3b85ddcff723e8abd6ac20042be214d10e6882b442bce1ee70b028b8542af15cd58af882e8ca1aa48d50ba2855bc29de09f70ae7942543a5d48d5841b82f5c4bc950d5840083004135a7d552b78829742daa1dc10b2082884150208d70f6b820dc17ae37390bab820c42b522064beaac2004180209ad0a8e85b543d4216410f2082a0411ae4954b4aac554c2be5495585eb820dc63b27fb9059585cac2aa60b530ef991992ecab4c5504d655956184e0817319251956135a0bab04b5992242f56156b060385c1c3df61dfd0ed1951542b454c558efe82ff4a8ab1f9d14d55915629f60afb0bd5829ac180e170704c3941563bfa0bfd0ed18568c2fc622c0b7cac26b42f461da30ad185e0c3b062d60bdcac26b42f4615c305e18ec42e72b1ce90ad48241417620a80becac20043d5a15ad0bf688dac16f214e922cac20c4150179958f5685aa47b4a7f71044c857b476d56195843287ffc176a72950bd382e5c11de0c3f0f5f96a54128a1fd6ad4ac7ffc5ab235390feb5ca5610021ead264a87454135e5c9585d0852d45cb14c95a98a855143cde1eef05c697054b12b086504a28235a912b149d054e82812a12b1ead04a98754c39a6155305a982b4c3f6616f30ef982b2c5296096d0e7485464293a0a04a98ada45416de17df0a5f82e3410ca574504a282f5aaa2b08010a8c8746429d215a905405a45610ca6e1504688251c2fce1497052b9a05412cd6e1585d0877c410ca7215058485c242cae0b8d2e0a825142acd7215b80a8319c15de1e3f3c0a826fab82b40850efe8ec542e0e17ab0a7d85a1c5a8178158432820dcd02b0945240acb5646a7170158ef88c764ff7225e5059585cac3e5608ab0a558554c16a61f530a6982b4c106615730fb9877cc10961cf30ac58532c12e608b30f5a9db943e1208890f3382e34ddca40850efe8ec542e0e17ab0a7d85a1c4e096ee58432825143a8d76e58400857c4b5ca17e10ff085542b5cb086523d298b943a7e09450eeb58b9610ca40e504f7873dc146e0c450bc28b8942a5e1eaf1a9c96396c9122e9b045e8293c2d523da519c55039610ca09ad0bd1825143f0a1e45052282e347d1614d72cb282eac3f560c6b04b5992242f56086b0535855ac180e170704038261c3df669650efe56596a8ca4164b4b2ce254750216a3044987e742af941658400830042b2a3dd93540859043c8266658540919963d5a17570fab8555c29d2151911b58f294293a1d57048282ef417623cb304eb5519629f60afb0bd5829ac16760c0704c3877f417fa1f570aab85654d502387b140d8755c16ae4705207c51e96854a4ca532d2853ec3df617ab0ab58301c2e0e096b0efe95694171a63251d8a556966a72286ab2d2d069413de6d4505d5831ac2f560a6b06038261c991141a585c694a942c0e408505358221c2b46264511c88550c165e166f0ed887f343fe952a58efe90c9417f942a58af88282415127f252652c74fc171a70a50efe82ff4864a1efb0ab5825ac814970a5860385eac175640a59a9c8775afe4b52c53ae282e34ca4a7b25060385eac17566324bd92c77f417fa43250f7d855ac12d663259a9c8535a864b2fa10643879ac117609ad0aca87af4f14165258ef882194135a17a316ac902143bfa0bfd1d8a85c1c3e0e0887064385eac10d60a6b0f358206c2eb617db05dd859ec29f61ffb0b4387bac15361cdb043d828ec11760c8917808ea04712a1ce30abe8c51414260c130fce8317410ba32950b6a85e546a9635390ab492f143c2a2e3b0f6490f12978b1df1043287a942f9243c585dc8743439f21db5100a82bd2eb8b17a304f7873dcd58a0bfd045e9c714535a0afab8e2d3224130e0a6b06358b364f00a1ead30028e1ec3e3a0a4f04b6826a416220c58b562c301c2f560bab36a254b162f46))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14cb0a95937341145683d8635881ac5d35703d8600896843be1603d8f5682e8c3e960b2b2d6e5bf763c620b88a7eec219417ca3c01188b825628fbb14cb26e6903e2b7bb08650f728f0045a261638a9eec200488da7c5d3eeec2c442aa215910a6c90334150155dd860085c143e0a1da10ff4567763a621d48b4eec21ac3d761fd4b8eedd434433551dd8ae0855a2c3bb2a090afe5077610ca15bd30ae57b7610ca0a250ec182be2edbb0a6b1e7355b76184a2180b36ec21943ca617dd0f5156b762cc61d4304b652b763be217a304c985f242f4942dd8ef8831242d215cdd84d68537413ba1eecba6ec7bec2ad6096b10cd5137610ca0be51c8b5637618020c07050385eac10d60bab0a5d87aec2c8209d50ee0830d2eebb0ba30fd9829cc2aa614d30595874ac11461f230ba187d0c2cc61d033a045757610ca7a5d0bd1535762b3a096cbaaec736c3b061cf8b2aec57c4e2ba0ba2bcaec57c4166616b3056482822e2bb17cd0fe68ba22c2bb0a251f3d505762be21fa505d1853342b12166305cc99976294a0898a32ec7b1411c97a5d85298214c39c56a5d8e748730c3c09725d84328785415f2150505dc5f1762be21fa50fa58532c2aa61f530b0587ccc7b41785d85488997c69fa0b59049892872a0bb1df10bd1874b42a9216130ae65be76d2aa1fb2a7cec2824399a7b9d0ef1823928f3b654d1d355ee763f4a1725302c5ae762be21e890ac485b02a73b1fa505d18598c399a1f2504e2823929b3b0ba30f718278c1439659d9e1c87e928b3b15f10fd282e8c2cc61ccd05898762411c9619d9f958568a833b0c010ef8821943f1a1f830f988fe243b4617070f8382a1c2f56086b0ab58206c17761cdb043d87fac764209f10538855c43ce20c890eda85904184a21f50b7a5c27610ca09450f51582762af23a8aa04ec20042be25b1d0aa98254c16660a81050487644185a2bf8ad8ec57c417a60833189c85d442ea617910fa98a5aaba3b15f10ac485a2414e9751d8ec696ad4c83a4c6d16a05e47612a617530aa987d4c12961f2b0b5696fb415597e1d8b5682ab4dc3b15f105d185f343f9a2698b30eca6245c75461d8ed182bd43e0e086b043d52876135a0b1d042a548762be209530ba98554c3ea608330f9987d447a521750b20ec301c2c0e17ab053585a1c110e701d8ec68d142a03b0bfd39b885d34140e09d5043587aec146977ed8af887d442ea21511165d5efb63ea63074adf6c57c44ea20ba2a5f6c57c41746164d0f26822b287db7fb90e8c5f7b610662e9517a35b7b62be21fa5043282e8c181215450ea282d143e8a082705f387f9c3e6e09af0f37855bc3ade14ef0e7785fc410c60c63387685a143b0a09850f778235c2b9e1e530bd7973b6109a353905d5831ac12d617ab0535855ac2e0e09870f7d9be52e1db08650f5697eb488da1eef0f29989b439720ab90f278223cdada09530ea98554c16a61fb30ab987dccd19a65f1054e9e332dadb14b52736535b610021ead0b058782c1216155305a987d4c2ee61d73063990334d19a0a8132f887da4f1994e6d84009a9b4150240cd0e88875cc50821f50b536c7da42b2217511a4a87b62c4db17af0e5a99534b1995c6d84c6941b498db1687300285eac3b863188a236c7e943f264dcd04728c5943e95706d9c1682ceaa0db098d2d5a8d1447c4a4c88afd6c7e9410ca1ead3e169d8b43dde1e532c4a85ebc396a5f2d34d68254c39a61553056987ecc2c160acb0a8c8239412da08e90f27872e4aa5969ad8fd2932b4d95a1d190a8c93ab43e9615530b059d4b29d5b08010f56826b412da5fb90f8e82ba4111e0a8105de8e1ec2b5260cd06038765466d56cadae9687e92995b08010432872e415721e4f0447903e43ea60b7304799033415021f690ac887b62be5b14b5261698cb412a6155305e9820cc3f6615730e8c9a33417521f110fa858cb63f4a792d0e8c974b618e61f5304859d4b611ca552db0ca986d4109a08d6bc96c200410ca1da905d4826a42b9e0a8104478209414420bbd2e688e1eaec5b1fa50fc9823942c16090b0aa987d4c3e960c730a959d7346095422d8fa082a02f85b0b0d0bd7872d4ef994c2d84008219439720ab90f278223c81f274f90fa987ecc14660b730aa985d44819a095327e6c5644150177cd84328235ca79a1eef0f2982514e59a0bb518d58c912a79b1fa5043287e4ccff2088f36e6c2ae4435d4dcd99a287ab2eb9b1ead3df882074114545cda44a87ab2f39b46551d9c567363be208650be1855c43b1a15a30b838221c150e17ab0535855ac10360a3b0ff58ec8413e21e150a988fedae59b086f1fc496332c59b0801041987eccb99b17510e9085462999b5ab52042877f45e0221951d8a5e336113a09d8ac66cd4e411ad68cd8f56826a43a3215ed0bcc58336c2e215cea066c7aa43a220b98afa6c7da415016f4db6a68537c137e31d905958554c1066094b051b856342bbe0bcd0a5a822b42ea21791129c5b536131a084d041b90532aa9b2cd932a6c2eac18d6096b0bd5829ac2ad60c0704c387bec5a81414dbfdc8979463b20b2b0b9587cac1156155305a987d4c29a6083304d9855cc2de61df30e798532c12e61e5739fa8535c2ace1d470f6b8275cd21a17b936c49f8342aae510d040087ab4135a750d323a8301c140e16070f0385eac10d60a6b0f3585d6c3bf616870f758546c2cb61cdb0bbd857ec2f0e08870b1d922343dda1f1d04b682354f51a1e41054099a3416d214e9364687d5c17861ea2b346cea2c13521e18bd46c30043be208650b20912342d421de53646892ec2f1216b0b646c5e8c3b061ca30e71859f412b9448d8400830042c82608d1ce2522363b2a1ebd0bc19abd2c11b1ead0f8e825b417521d190af691c343aae670d8e88831628e1b1df1043285e8c177a08250f0a8d17c74be24bb132f8760c19120ba50e715d43617560c6b0bd5829ac180e098716a05a4362eae5e0d3f068555aa21b14fb0bd58301cc8e97e0db662991d2bc1b0801060087ab4cfea15b914a5825b4fee2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8870bd5829ac2eb61edb05dd859ec2d0e0a47051d9990c2b6a65fd045787f3cda0608b92f099fee44bca5d032e5185d443d1e62a32bbe82d3abc271fa504d682c94b9060b4f2bbe87a3c2d523d5b323c87864cbe20b6904f68a204e9117c138600877c43f4a09ad0ed18568c68a248e30be18770c2d0e1e8704c38561cda0608af0f7685eac10d60a6b0f35878742a3a08eb0b5d82dec3ab60c6b055d9417474d608b92cf182c94169e34fd0f60879242c821691052c8c5aab3c75d030fa88244469f971e3af719478e10ca16e51d908c46c4b095ee3843292b8c62361e15041d828ec2f560a6b0b438221c68a14ae38e929038c47562585247185c1c3e0e17ab043582eac2eb617db05dd859ec39b615b52ee15238e135a1da30ad185e0c4d8140e3a3b187f3afec71deb0ff585eac2ad614fb0b4382a1c68a147638fd292d8c2fee08b926b152d8e6cd60bab0635825ac2f560a6b0ab58301c7f554d638fd282864130a48a3320e89614f5461fa52d3187a3c3d8a16a92e519fee4115e1d191f3a855c4cbe209f1054182f4440c95a638600826b4153249a305a79218c3dda1dc30ad185c1c2f560bab0bcd85f6c1776167b0e4c856d4b58548638600877c410ca09bd0f7e85ef46e6279a30b2082a8413e26da30488831243ea20c89041987a942aa608af0b3985dcc3e325e44b6d1c26b43ab20b590e4c874747782179abcd1c30042b821ec105ac5268e3be208650ad283224177a7ea38600877c43dfa37310fec87564817a0c4915015ea8e14b6165b0bd5821ac2d0e1f071a2858a8e100217690ac88ec2ab94708010fd287b142d527fb912f29740c79ea0a810e8887d42914708010fd2853ec39f60afb0b7d87bec2f56086b0535879ac2ad6091b0e4d8296c120e17070fed879ec1436085b04c385eec12d635750ed18568c2b6a150304a185f0c3b860ae3045799b0c3d1e1ec50b549fee44bca206514d28f3d48b2966238fd2821942aba17dd0b6e89c943eba5c430a7d873ec15f616fb0f7d85eac10d60a6b0f35855ac3bd6091b0e4d8296c29b6083b04ed87f6c3cf61647050d8216c130e08db0bdd825ac764215b5045c9730c3a4a14e52ee187f3c130a7ec2aee1c30043be2086534e185904154277fd04f8856946d0169c38600827042b8209f10a7c855c417717ec38fd287f3ccd861e8f0f6285aa487d966c3860092b0c39325ac3bbfe902f42c814ac38600877c410ca15a51eed9aff419115cc38fd28c46c2d8a664332fe9b40c115e1fcf206182c94b9060b4f323c95df43d1d40c3bfdc89794aa295f438fd282ed4d0860c8d0bfb8312c149615530fa9828cc2ca208b90fa885d44e0860b4f0ac882e4480f94d43843287cc4184a41432e21853ec15f617ab0535877ac10760a1b1a855050e3be224c51e84896146aa209f0bb21c5f0c2ae21f04b321c5f0c2ae21f0504f885de43b714a438419858cc2aa614d305958542c6e495c43980c826b2d88717a30b8387c1c2f56086b0b438596c538a1ce2b421c5f747f12366ab821c26b4b30616dd0fae87bb429f61cfb057d85bec3df617ab0435829ac3cd6156b0ef58246c10761fbb05c387a6c3ab61647050d8216c130e17bb04b58ec84d2055983926288e44c83a25850b8387c1c110e3b210bd5821ac14d61ceb0bcd8556c29761687052382a6c3d7615fb0bc3828ec89f942838be195772f9071553203e5720e3f4a172522415320e39a61ce9056982b2c12d944838fd9831cc2aa61f53051985d443ea21d91203e5020e16221751046482822de070c010fc187cc46a1609f10eda82a842dea1dc10b2052c0e100225e53fdc874642a3215a92fa65740e67ca1fa4b681c7e943d0a098504e75540e3f061f31392e8268af20740bd0eb48db92d2071df1043285e8cac061e150ed28569439c60c890f669d80e3a624dfcab01c30043be208650bd18539456fa164104e08770413e258030eda85bd439ea14a30ff18fc5439c60c8904be8ed6ab0071df1043285e8cd1fa16710ab88526419120819049293ff680f21ce2bbfec300412e21ea10f06854342f864adcb5fedf7f413e24dfd05508252454b61640befec77c412620c491a1a537f618023a030ea4557f6139a785cb2fec77c410ca17a30a7283094144a537d06448738c2ce23150bf7ec77c410ca17a30f0a8969439c61e9305d287bf419120bd50bea96772e5fb1df1043285e8c3c2a59cd0ed28569417721ce30644854c4bdb944fdb4de9a3f42932797cb47ec77c410ca17a32bbe853943b4a15a50e71832242b061dbd1c7c55df63be208650bd1878542c4a1e2506448d4ac39c5537d8ef8821942f461e150612828944ab54d7d860085dc43a1a325b0ad08ee42f2fb0c010432826b42f466a7d05be8e254f0fa1e7d04be87bb439c61f95051282b342e3a34fd0be0825a2d4fb086504d685e8c3dfa1ebd0ade87bb439c61dc30ed28564c79b626e50b1682942f0fb2f2d04d6561f610ca1f831a8587cc4833a14e5117a501f6100215f104a982ccc80694fbda3de9def63df6156b04b58d9aa8f7b641d1b3582eac6e6217ab10e087bf2a77b0ab53a6e9c772877b0ba30b5682ab43e9a3d50a6dec2ef43df975bd843282e8c15c61e2518e65e6f6abba08aeacdecd1143be569bdb69e859443be217a32f9e825343a9a0b4d3d5e82e7c177a387b0aca9a774140d7abd85cf830042b2a44bd0bd5853eca54a0a070435853ac3d76087b041a873d43d8242dca25ec3004167616bb0fdd9aa04106a1cf505e085902817b0c010f608dd6abe7b4f3d1a9c90cf29e7b5c150fd794cf42f5614fb29528781c3cd6149b0b1d8e362a67b089b041d8e362867b1faf2e0a5f4f639e609f31cb25b4f61756096b0bd5855ac180e17070f7d8e112b27b493d04325a4f65c1217a2a49ec7ae4f399713d8600877c42ba2156716828279abc7b1df10bd1825343a9a0a2f0fc1918728c7b0865055c93332b47b0c0104d687c54112a17cf0b6a87e0c117623050ed15b0f63c320ad90aa85d0f63f061da3148285be2887b) (ReplayFast.packedGroup 6 0x1ead0ad497eac3c323e7504b6877b416f21d790632827142b8a17f905048a26cc5e20c0d049a8811282d70801043287ab4140214e90f0c854642fda4dcd04b68597c393a149d04a29feac1762080d0606878143d6a6e1d04dc831e4132a0974a235c200415021741383587f345329706b8af8828243d1228aaa035c752c74a97faba4d58567abf571ead0e8c85464aa2a1da9264159eae3f4a08650bd1926ac2aca09850f4298f2c2dae1fcf0457853943b1a17c304d29673439c65c430ec1853ec5e5609a2a4d5c219456d663cb0e92853942dca6e2b2e2195aacda962584ab55c52d4d5560a3b05358221ccb956aabb5959f2ac169e16d70ec69aa4cca557cab8ef8821942f4615a50ed285a9419121ce3045785af42dae1d8d320e9c074f5467f633f5185c1c3e0e1e8f0bd5821acb946175b0e6d9cbf43f9d6b2b8432826b42f461eed0b6b87634c83a6a93329582d3c3b4a1e7d1584594aefbda220ea295c21942f461d190a8c9d3e4155217690f47822bc12b209a51b265b8ae29f61cfb057d85bec3df617ab0435829ac3cd6156b0ef58246c39360a5b0a6d820ec3f76170705c387a6c3ab61647050d8216c11b617bb04b5852d4f796155d0b6e87d742dae1d8d33119a40c169e1c9927d95ef2e7f76099f0b6b87634475648a30fe758f2e8b96081b050d85eac14d61707057d9710ccb97701d0b6b5172ec196155d0fae9710c29f61cfb0b7d87bec2f56086b0f35855ac3bd61e9b04ed8236c12d6330905d09a32c133e168d0b6b8e9ac7642311b33219350ce08616c505dc87f3cda060b4f2fb992c0ad1970bb50b6b87634296a6622b065c7e949b160c2931a582e84a69614b533a555d2e2f061eecb3a5c5b5c3b1a3b21380e9fd8ce66616c5278954d2eda9623aab1a5c7e943f9e098526a59b52e3b1a16d6a6a5c5e8cfec6414b0a7d85eac107609070b838d5d43b46094304099f62a829734510b838221c2f560a6b0bcd8556c2eb61edb049d82eec2cf60a47051d8581c2b6a5c4b16a05f12e2cca25e4ae25c22d417421df1043285e8cfb1616c50ef296e2c169e478b0f47858943c4a0c890e718270c2c5a090d0b068c8e416e20b54a3c5cf694871608aeadc5d5df43d1e149923f990e2cbc2608aea1c5d990c2dad7d8b843287854a3c616d6a6c5c7e9410ca168d1fc48e584498a239134de9fd8cf54617070f838221c116a17ab0435829ac39d6169b0bcd8556c2eb61edb0a5d8291c15361cdb0f5d857ec2f0e0a3b22f987f3c3b720985198482e84a2161e15338585d64f0fa1efd26de822f43d1e3cdb0b5487b143d223f8b0ba859c2e2be21df10fd282e8c169e1c993b799f7cc3d1e220f0419993cc2aa609c50ae282ccc16560a090b3182d2412260c890fc49b10aa21708650b628779410020c010ef882194135a17a305d093fccaefa16250f1282d3c393276f306448738c96067fb912f2858b4138632390ac987bb416fa389504f6997c47cea0aa90ad485c742ab20a810fe0951e29fe71e8f0a4c9f7ccc3e647f384d69fee4794a48f31ead82da4cbe2163904f68a202fbe70b4f3b798f694794a08af05b485f0c65d545f38b6b8ec84b0f959f38fd287a142dae419d0457547ce513630dcb0f9c7f3c3b7276f32bbe85264156a797cbb79c57c43be21fa505a797dcc164a08a50f8e8770c115e32eb0f8282da42ee2236b06448554c15122614b279d290c3f4944f3840087d442ea21d1127e6523ce96067fb905a787464aefa16a90f4757dce3f4a0b4f21419654aeee71fa5043285e8cd526159f0b868267ca766155d0bee85b744e4a1f5d2e21853ec39f60afb0b7d87bec117217ab0435829ac3cd6156b0ef58246c39360a5b0a6d8776c10761fbb0b8382e1c3d361d5b04ed8591c1436085b04c38236c2f76096b1d90876d4d2060b4f0e4c89d6c9f66311b378185b143f9e1db904c292c0c86a60b250f1288d6c115d4fb38fd2821943a4a14e52a8187f3cf2060985258187b143d1d53b38fd2821947f1269bd25b185fdc11724d333799874942dca56b30b8387c1c110e17ab0435829ac103616870a8d85e1c147616073f7e55ace3f4a17a30ed18568c3f06158305c182a4c3f9e1ce304c285a1c2b0e1d87113285eac3cd6156b0457877ac39360a5b06038316c3c365ca30f479e40c93461c98b799c21946236733313b085a1c3b0e17ab0ab5820ec3c362a1ab999c21942e0e08870bd5829ac10360a3b150d534ce10ca16c50ef285394c8a63d0917c299b4cc0661e8f3b198768c4c8a1f8304579b40cb9461fcebb19c30043f4a17070f838221c2f56086b05358206c2eb61edb05dd82f6c10f60a3b3781876d4d2a61fcf0edc85904130a16a105509728c160a08aeb019c7e9410ca17a30412878943f9e098531e985c1c2f5616870e7182ef43dfa097d32e982d3ac7a7276117d0899143d0e1efd0457821ac3ab67e92b2e9c5e8c2e0e17ab0b4d85d6c3db616870edc8738c3f220bbd0ba887bf4ba06167d04499e6f2cda715f10ef887e9410ca17a30b329794c2e0e1f07044385eac10d60a6b040d85e6c2ab6175b0f6d82eec2d0e0bdb043d828ecde061db50edc90d4c2c4a1e2506448738c16920bcd05de87bf412fa282f05a78d6e4510a2285050450d4e18021fa50a4c9a54c2c82316b0b5082a84169e0b052ca9c2c94115d69538600827043b8216f50e7a8560c7e2a1524af29c7e94135a27610ed18568c5f4226450f438561c17061efd0457821ac3cd61eed05928756c18b6165d05a78c8b42c716453860087e942f4614fb0e7d82bec2df63c210bd5821ac14d61e6b05be8284c3bd61ddb041d87eec2e0e1d5b050d8216c130e17bb0e718568cde061db50ae187f3c115e6d033f4982c94169e2b7d05de82f543baa1641349e822c439e97e93bfdc89794ba065ca30ba887a3c3d2262a30b2c878e4169d6a93843285e8c2bea5f4304cf9988cfec671e30b628779429ca4b630bfb93c4c29f60afb11d585eac14d609070b838261c3b46357504098250a9e271fa512c29f04c2e0e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed50b5682c348db6165f0f8682234133e5027058882e24b84e14c1062c8d9d4173216e30a5e87e4439b2096d059a87274133a0b22ae13c20043d5a0a810f18876442f72288b0a5e825b414aa0b35043e8b82aa04f1ead0fff94fac51161703055e87fb42bda09793e9e82fe416457bc78fa885d441622282f0f4794f1e177a366b11638c932fb8f15f10ef887e9410ca17a3050c9151c182a0ae50bf2872e415720b4f0f479487489e608330519858cc2aa61f530a6982ccc2ee6168b051582cac135647dd05a58c7642cbe7347057182f1439c664f3045282c94141208af0544853342b861cad0b5687734161a15a30b8385eac1036171b0b3d8291c191215930b3e82f349afa159eb9a3c57c43f4a0ba30b3185294c9e61dc505048a26c172234253cae5151e10021fa50b6b9691c2cca096518ec9fee4c9e625e50a5582b4c11662eab0f0c82004fef677ed05405691e3f4a6adb058691b6c2cbe1f0d04468567c133e76070fd9821cc18e60a730aa982d4c3ea614d304a98574c166616730a7987d2c16561d730f7985c2c3c9616cb041582aac1466090b0ea5874ac9b9a408737439161c2e0615c50591825e466ca0bf93fdc5161e2be21fa505d18598c105a1cad29ce873342b7209c50f44879e2dd0f15f10fd294fac950e608705e29fee42ea208c9224152a1e2be20ba32a43872b4185a0a0904168598c3a0614bd32ce5521e100248870e668c5e49b3a08c10f4a5221e2be21d8920ae9fee2c10f603d22835021e100215f10f5682e8cdc0e70bb054082884fef6790729f5826a412da65070a668778c3dc60a093fdc82c8c3e9208c904ce85282ca0f459d2283c7a0c164579078bdc85aa43d1e0bbd208385d442b222f72a083c2ad4112258dd05fe5b81e395a0c2d22415d81e100215f105d1975ece7f64dcd1825854641552423b35fd82a0412a617530aa987d4c3c6614b304d98252c13961cab0f9987cac395a0c2d0504820b42cc67bfb3bfd826a4a7d577fb8f56825b42f521ce9297c5efee3b52170323bd5afee3d5a0ae932dd5cfee2be21fa505d187d2c29960acb0aa987d4c15a608330f19852cc2ae6160b04a58272c39561f330f3987cac39a61cad061682824105a16630be28239410021fff327d878643a327f7b05ae8748c15020be3055e85c44173254fb8fac82262c9f70801287d82a042b521ea919978a4bc3d1d50fb840082804def67f7b927a82002bef70ab523ce5bdee2be2151905ae8748c4852477b8fd282e8c3ffe082d0b3185f1417c60abd0ecc85aa4dfb95d7b8400857c43f4a0ba30fff85d34165a5bdb275d828048b767dbb0a8c937343aba0b5d0e9187d2c119614cb0e658554c16a61f530a69826cc2ae616f30b058592c13961e8b0be5879cc15161f2b057987b54ef761e890ec485624299a08e50b31872f4294a1f25044c856e410b2609cbbddc57c43f4a0ba30fff82824399a1fa30ef182394f8ba08c9053e85cd2fb7708010f568748411420ae938dd996eeea76096ca2ddc20043c32304b0e9082284e37708cb0a6582d4c3ea61e8b054587b543a694ebb8400982ec3e9608cb05658554c16a60ad30b698582c1616164b0bd98734c150270bb0f0c874647cea0b5d0af887e941746169535ce93e72e17715a90f5494faac1770801043287ab49b9a304b0a8c82aa416d2423b05408254c2ea615530fa987f2c3c561f2b3a9d825b4ca761ce90bc2822baea7709a90ed494faaca7708650f5682e8c2f46096d0e74823a42b3a08af05a782c8c2ae216a50a8187b8c3d0616630bdc85aa412262f8d0f478738c2f561e2515ad508ee10ca1ead04d682ea42b521ea904b687f3c665e1e8f0f8e873a411d21f310412822bc169e16a5188d87bb4137a0a4312bb827e476423e890a6d56f6e10020b330b9987ccc2aa60b530fa9878ac3d1617cb0ba98532c8fba4dcd182587a3c2a3251db0540856a4565d51db840087ab43a4208a10fb482ba412da081d05918d26c3e6946db84328788c128a7772b56dc2194b1b60b330f998554c3ea61fb304a5878ac29960aad282d8597c128a0bcd3fd55636ea1b6155304198252c609150db84008219412a61d330b5982ecc29e615f304c587e2c3e960b2b203587d4c13a615330ed9831cc13e61f0b0bc5830ac2a56505b0b2f82514ff56445b223582804b4b616ad05a58534c2c663559040087ab4be36096d1e7a826a43b5224f51d455696e100215f1370e87a24155a0a09051882d2c2b6217b50a6985fd42c660b210ba85116e10025beb0457856e48e36779b05405416e3d5a4dcd1825910f43e461519040e93572ef3708010f5682e8c3c467fab30cd878643a323e750b90874841142096d0ef682fb43af21fcf20ce8267c12ea6e1d0fa682334181a166305899e572c33708010f569f26cdc3a0aad05a58534c2c66429b354d825b42fda5cccb54dc7ab415d216550a8c852741819429bac4d82002f93708010f5685ab4169614d30b199a26c12da5f1b2c4dc54842ea1689b8f5682074183a1da904ba87f3c833a099eaf8dc7ab415d216550a8c85274179a0c0ca38dc200410ca17a3050093fac2cbe7fab240d9d86c15821f4105d4856a43d521fcf0f4790674104a099f270d825d42a06168305718738c134a15c339999c2729c3722bb14ca5d86e2be21fa50f5682e8c3c321d191f3a85ba412da1ded05f6875e43f9e419d04cf825d445761f4d04668598c14121ca505c882b22903715f10bd887f342e920aad05a58534c2c661750a7f5c7ab49b9a304b0f918546417524d5cadf5c200482d60a8131f58e952a7d72b2f0f4758fae10ca154b0ba582d4c15a60aab0e85927ac2cbe094530f59feac3b623254a4f5d373460960ba934ec587ae10ca1ead0f1182514ff564b6b04dc8c714169e6aeb05d49a97412d96aeb8af887e943d5a0ba30e8c8f9d412da15ed0ef682fb491d60c650f9285c942cc60a0935ce82f8a91d71fa5043282e8c2f4608e50b0285b142986166305718778c39c609750ed28267c3f1a6f32a5b5c57c43f4a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9670e6b8795c17ae1557041b8755c3eae17570b548f694296a1ec52e5185c94b9063d5b2b8b991e4cbe214e90efc857b452963f8b0b799f20c3ea1720f9e5987af4503632a30efe5f03e13ce3da50ef35b03e10ca15390b5c872e4157233093ffb82ed417420b57064687e44296a419705255ffde39ae15d70aab82e84100215f10f5682e8ce9ee154704b38795c17ae08370eab82d5c3dae1f910a5a85d446b72521d3d8b820cc186616330aa982d4c29a60c8b0fa582cac39661ed5367b82cb4105a0c2d0b318c81414120b1105c48ff142fa214bd0540825b414aa087d15205b3de510a1f4d13dc5d3de2f8e6decaa7bc5f1c91ed64f784078563c2e9e14af1ed2830ba91ef6ded04fb5c3de17560c6b04b58b5642f560a6b0ab58d8c4c6ed7777bbcb97a5c946e56770fa9999dab6ef3c8b0fea5adde2f560bab1a9c5cdde16762555143c58dde3dae43778b868275afaef1f170b8682c5adaef1ed104e8827c2eaef59770432555de137e7b170527515dec32a6f4d297a565de39720ab938bb525dea46e15f0b8bbc7ab41746163d0f1e854f4cf2d5e778aab999dc146d4e7785ab913cc3aad56778f998e122ccef1fa50ec29416af4ef4a77057794b5c3f5d4a77b9db872d4a4ef0a5f062f8545c3a4e1def04db82e7cfbda29370ba88200410ca40d70bfb9445c3b22179105a782a0464aa1f4105568eaac93ae0bcd04cf8597c2b3e168d0b6b82514b30573b7b8db85ff414be7ded149b9df5c2ea209110627876442f2232550b568eaac2e9a287b046f5c6de180209ad255b87ca4295208f704db9f7b4526e77d70488854dcf56f0bbd0aac8eeec70f54ab78600826b4896e1f150f0f8727cfbda29373beb824442d1e0bbd3010512defc6e654d3b9b8317cda6e7ded149b85d44efae09110ec885e44c86e1e8ebb9bd5f5cf66e0c67042b8d4e2f66f6d371a9c9f7b4526e77d70ba88244439ce1d910bc8990dada6f0c010ef8830443c227ded0ba89df5c3b2217910b638c954177a16ad0ba699d5afc6f1df10bd182534169a1e3f3ef68a4dcefae091105c782ef4cead4a378f158b1242a5552378419858cc2aa614d3059982d2c2d5a34bb0556550de2b3208e4b21bcc954177a501d0b56560de2be208330b198554c29a60b330b4582d2c615616ad046682822efaf6f97040055f5e106e0bd728eb51f5e10026d71051b9f7b4526e36ab2bc854f5e3a420a80b1ebc7e9429be1ff70f2f87614d52e1f530639854aca0b545d7bdab9945c3cbd59d7a6e693ee2d3af775d2fd55275e3f4a1d852bc85475e10027ded149b85d4412221d910bc882a0464aa1d110b568eaac3aae174d183d87b5ae5af7557296bdc35c18de08013ef68a4dc2ea209110ec885e44150232550e8885ab4191e174d143d5c35ef6ae22aaa86bcd4e4109a4654a06bc21942f3e15ef3bab859142dad77578fd782e7ca6ad675785fe8b65414697b578419858cc2aa614d305a58a6eaa6af4357062f9d55a86af3c0104c3829ac18d64d579b3585b5aeaaf45570f5b9955e396a554ca2abda95c92ae1cb534abd95346a71495784009f7b4526e17510488876442f220a81192a874442d5a3aab0ba68755c50f61ed6b52bdf7b42ea21f510b6b9815c3f221d910bc882d3c64aa0bbd202b82ab475560bcd04cf8567c3d1a7d671f919f39ac0af7e6704005015e10ca1fa904128d71adf2f17512f3387d42ef2f1f4b168d8532acf2f178f26cb8533af72f30f90fd256e5e2be21f5131cb8b4a2e72f2a090efe54e5eefda218ab1cbc20042ea21f5104c88744415014d978fd29487489e6083306198554c16a646f10eb98c3e2e32f09530aa9820cc441d41978fa9828cc2ea15e978fd98b12418e54e978ef5827c2ed2f0b3305958e952cd2f16ad055687d34119a655cb54bc7ccc3a961f2b3f0e54a5e3e9614cb0aa987d4c12961f2b21de5325e2ea622013c8e5525ee9ba5cdcb24bc760c3b454497a8ee83002f12f0b3304598554c15a6094b0a558c764155940978bd1859ec2d0e3d750e7153c5e3e0e310504fc55c5e3f4a17390f0c51c5e6c9a0958bd8bc7e94172617930b328259416ca64f33fea50c5e3f1a4b62be8bc20043d5a1d15060f8b962ea2f08650b528c5aaca2f08330b198554c29a60b33059582d2cfc395117990787e92c22f1eb70af798b9cb9ce099f36738788c3e1a159f05d0873846cd61e610fb082eac3f560c6b04b585eac10d60a6b0ab5877ac1236083b060382e1c143609870f7d8ec849dce1fa53a8694f9c3f9e200b0ac29e79c441e1f9125b385b1410664ce70aa982cb44f7153e7843285e8c83ba1f311a858738c29ca0ba517db9c0f42faa2a50bcf3c7e94174617b90ac28802c96ce220f0419993cc2aa614a51e3a53b9e3f4a08650bd187ce416721e8f05a782ef4795a1efd0f128b5d2c5cf3c013b6e8261af9cf68430b2f5739e111a6ce7a5b18597a99cf1fa505d185e8c106657670aa9827143b8a0b2b0fe787a3c2cc61fa90f988244c39c6366b0ede8b9eaaecf08330b198554c29a6289b05a5872b296cf1fa50bd182b8c2f265d670e715f59e3b1a4fbcaeb3c200410ca53bd0b6b85914a14e506729339c99c46366e670fa885d44505e53c73f33c7a3cbccf1d1110c55b99e2be208330b19993cc2aa614d3059982d2c14121cc905565c99e161a46daa933c7e94135a17a30b6285714178a1fcf0f4782ef4a78e3d470f498224ce666311b2ba599b72a0cf1fa50b2f9ee9c2b8a0bc50f4794faca78e088d14179f7b42ea17ba78af89869c3ea21751141794f1c3d1e1d112ad38232414120b330aa996c72ab4f08010af887e9411ca25e50b0582a042aa60991130a5869e2be21fa505d1820cc1466163332798554c3ea614d3059982d2c141208a50e6485c94169e0aad0e56822bc3e1a088d04f187b8c2b3e157106118c63415523f8b3e9e94faaa14f08010fd287ab4174617c50a669ef1c10660c330519858ccc9e6155305a987d4c29a60953064585a2c3e9609330e59875cc3de615cb0555854ac1696) (ReplayFast.packedGroup 6 0x4d5cb65fc52d4b72d4cbf8aae87b7411ba0bdd259f82c34c17e083704df85e34995e1f5eb05fddcfc146e178d0ac68537c296a66debb9fd32bc8e7e14b53f2f51cfe2f1a158d0a5a9b0bcc7ad4b3f84d685e8cd47e17fd05018580c3c060903062b856fc186e4caf046f8d4e415aa14d505d587eac2f56086b0fdd87a6c13b61e7b0b7a823c42de2150d142d8277c81be16aeb51fc30043be217a3341f87b443ba215970b2b8c204995e14fb058b85eac3f760907056a89932d07f086504d685e8cfdbe1d3d059e85cf43e7a08bf0e5f85f5c995e0b5f3cef872d46a720ad5057082384175617ab04758726c14b616bb0603875a42bfa0be504ac8c3caf3bf1fa5043282e8c15721cb90fc78733c8ff26cdebf6fcc2043df6156b04b59f37c6a720836b36fc20042bbe170d2f4b9175c46361d190a8c85d442b5253d6be6fcd4e4296a58deb66fc7b142d523da53a7c92c0c294a279b19b25637e10ca606f3f2f8755c157237b4b06fd71bcbf5540df8f869a75afebf086505ee82514296a3850bbafc5b3415221e34b3afc321c2b45475f8b829ed7e4ed615a2adafc52d4fb8d6b5f95c382ff296bf1cb525275cd7e396a528ea9afc21943f0a15a33dca8768ababf0c0116e685654d5022a7f33c75957e2f46155b0b4393ff2b2bf08650fc1829143b45715f8441825e2a2bf15f105d1830b47fb17e5f8fd2822e49cbd6e5fad6788e129cbf5677251b97a5cef2e1f532f3b5e97e4aaa3080ad2fc26b415ba1ddd0f765c97e174616ad188482ab284bf1edd0e7e85df411fa08dd2b785d17e3ffe1fd6aa2fc7e9413ee08b936f65e17e12aa353904d682eac12d617ab0ab587d543bd61fbb0f7d827c43dda0a0d052185bd28f3f0c430566827d2b73f1df11a9c87b8417560c6b0b3585eac14d61e6b0ef58246c393614db050d8236c13e216710ab883224177214f9057c8290c71ae4496af4fc77c4135a3539047087b8417560c6b0b3585eac14d61e6b0ef58246c393614db059d8286c11b609f10b6a859c42ae20c8905dc8e35ccde214f8a44fc2194105216e50f148ec846236081b060d8286c2c361e1b0bd5821ac14d61e6b0ab5875ac39360a5b0a6d85fec180e0b870ead8276c3cf60807063587d6c18b61d870a7882e846a72366b0a5a8245c18021fa50bd187ffcf83e08b9134a82ce43c1e090f0f7b90774177a1ce33cd1825f470d57c1f8fff8549c10be1fa504d685e8cd7de176d0bfb857bc3d6e179f0bd78767c2cbe0c5f0ec29f71c2aba179d05ce8321417720af9062194dbc39c56bef8600826b493de1eed0521827e415f215c10b34824742c3a0bb90b20852643dfa75170f508a45293df09ad0bd1874f4167a1d6d061e87bf2bddf1f913ea75bbbe3be21cdb056d821ac14d60beb0e8d827c4f55e3550a577c77acfec617ab0a7d9710a85df0c010ef8821942f463b2104f8877ac17d617eb0bd5821ac14d6171b049d859ec148e1787051d9077439c609a50611878545c760c250644858b47722323921375cdbe1622409ca9b7c3004135a14f9057c82aa42b821d1d12fa855a43bc21eed048882ef42cfa2075126d5c5be10021f4b0a6582b2c2aa61f530569820cc3e661cd33337d4e5c2ea1466f840d8286c3c3617ab0535855ac180e0afb2744509be13420b550e86571be3f4a1fb30439831ccb906155305a987d4cff721e4b0ea5827142b8a51f2b037c57c43f4a1ec5207c85aa43ea61d1912fa828cc3e6640833fdc56ebe1802086505f2858547802168704c38c86c2f560a6b04b8877ac29b60c6b0fad9a70c2c8159af8bd593a5ad35f08650522825142ead51af858687c3413e2159f04d8855c4115e17690a8c9d5c43f6546afb0ee8206af55f16cd3b0156abe2be21fa529ee831943b8a0a0905c8855443a227dceb657c597410314caf844693ee2e95f3e3b0e71552be3d5a17ed3466953ec3c3158af845a942bc915f1cb50ef75c2be396a1eb6a857c72d42dae0801043282e8c156a1eb73bcb9f7b452aa09b7288b959dcbd2e2937267c9af3c3b2277d705a787d4c80fa3255054087a3c397209f30aa985ab4155a3aab0ba087d042a22164b05e68267c399a159f3a1787b8c3bc60b790fe783114c45e165f0f299a10ce085622f98258bb34565d7c2f918d97a5cf4ed6c2f8fa5885542995742f84cf87a342b3d642f8f7d855ac12d63538ac17c738c2b7a16fca417c7e943b8a0b113dcb9ef3c11c97fcf843282514a1ad6fcf8fd2820cc2c167f712a1b855428f9f14b53e8b5ef3e29b21550ade7d2f3cd79f1791267c52f3e2be20a0905998554c129675cebee7c200415021f110fb49273aeb9f14b51d555573ed51e3c0104c3829ac18d63b38b4e7c7c0c12d949cf8f0c87b643d321699327985542fd9f14b5329557b3e2aae14b504b388c6cef2e75772f4b820dc8fad5acf843282c3445f21e570e6b8551c2ace1dd70a6b9133c2a720a150b5c9c33c2aad44cf8aca9753c78022eb30f5e8f2cae19f238b20675433e65ea249505a85033e2b2a4f4f0a6b8775cba9d4f4f8432872e4157233090eab8259c17ae0837051b82d5c296a1f9105d09f53e832e47dcaea7dc1b4ca9a6a810b6a82e8459b23cb304aa9b5c42aae330905de9801456d61d5739078259c17ae0837051b82d5c8fba14b538cb87d4c146677d6a527c788c3a8e524f860094a3c2ace637721bb82f5c2b2a15d735c79aa041742354b35478555c661235990f208570413821ec129c789caccf1e26952a7b9363acf1f0865055c82ef4e6e27c20b5c7c2194e0da17e539bb54e3e10ca0a450fc19a6f43b4615e5278b5363e10021fa50aa38259c39ae1e57041b8755c2eae16a90f62852d454560a812f47c254c11a625e50aa98534c3f6616f33fb882bcc66956a8f843287ae4ca9a3b38a947c21942bea6c0f383699534b8da16850f2287e14148a508f05d08cc244d2a54f70aeb98c3aa11f0bbd1c3d9cdc4180e0a0704ea85eac10d60bbb0b3d853ec3d7615671dea5ac3e132e14e70e739f03c2dcd630f8fd287ab42a8e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4d0b5382a5c3fbe093f0484828bc173e0bdd0426ac8842abe1651691087e955a4209530ba98554c3ea608330ab98582c3e661cb57590897943b8a14b53bf696c73d643086579908233c3972f740f990c57c43f4a08a50504920bc117a08e11a9c82eac2f5608eb0b5d85a441469ad21da90b3d039a431fa55c20877154381b5218fd28219410660c3305198554c16a61f530ae982ccc2ce61f4b0e59875cc18e640f947a083054397208cf5f10993cc3b8a0bc55e606f886100215f10fd287ab418ca54af0452852953d02096d0504894e43c321c9d058887aa417120a8105e8856442942353904d8966bc1755b2218f98978f3a44314b53d8b648863be21fa50432a63043e121da705338771c3a4e0bdd0426b24059982c02105c985e4c2cca096518ec9ec5c3e5a7fb9059585cac3e5608b50aa982d4c3ea645770ab987dcc81f21cb97cc08271b8043ffc10e5aa1303ff8308010af887e9410ca1ead05d183054397209c778e083194114a14a552e0820cc18660a330aa982d4c3ea615d30599859cc3e960b2b0e59875cc18e640f905048598d3d0254af0588853343c32096d05c487aa4393a0bd10540827c42b2209b10a5069706100215f144e087ecc10e6155305a982ccc3ae67ddd050462707808274f8f8e0c7e9570821dc505e2abb054383bec10aa987ecd148274f8df60c20042be20b330bb9a4d035d8308010af887ab410660c3305198554c16a61f53059985dcc51361ed30639903e41412ce8105c8823a43ed216193cae997c4150209b105f6874449f7e16c0de60c52d43f22515f2279891044f71ccc1843285d4c3ea61f2b18ec872d5ba82a4c184e3872e509835c153a8e85c9d410208a6cc60c77c42f46db81046285314398a08170bb785bbc3b9e1faf05ee82134544a0c6f0432add04129e1cb947a073d06296a77d6c7a0c72d5ee8346551a9c6dd06100215f10fd285d6538820965063287714178afd410fd9831cc2aa61f5304a982ccc2ee60a3349a0c2824172215510e88826645989fd41ba7ca7505ba8314b5290e67506100215f10f56a990410660c330aa982d4c166616b30bb9853cc2be61f4b144d87b4c1412ce81238282e4416d208e90fb485864165e0ac932f882a0413620bed0f20874442d820b0505e887b6c13b617ab04358726c29b61fab367869906100215f145208554c166617730504b3a0417221f695f406290610021ead0ab9b5a0411d21f690b0c997c4150215ed0e8895dc42aa19c418fd2be1042ccacc4198ec9fee44bca0b2b0b9591fe42aa60b530ab987dcdf301f841d820ae1063f4a08e53fdc897942c1674f90aa985dcd6301b0418fd282c9520830b2f5dc0a82042cddc0418400857c43d5a87810540856443ed215510f0c82c4413521e990504997c42e66089d05a9967c30f031ea90e889b0f3770317c3580076e0610cab3010fe78297c3f3e15175ac08557481f21f53051987ccc3e5631d946c0872e4169e74f90fd98554c12a66cbec6c0c52d4e4ce5676dac0c7e9581021f8d0ec68267c2b3ed20150407e60610021ead6740823a43ed2161932f882a042bda670cd8c0c20043f4a08e56740993cc9ada1f69046cafa0615021d110aa867a0611d21f593466997c39d03080124e7878642b2228f8eb40e92043c32159104d49bf3b8d0308010fd285da4164ac281050085644176292810aa9826cc3f66668d37e764a0629e615f304dc830138503080152408554c12a614f30af982a0413721ea905028c7143c3214c30ed88c814ff71a481840087e943d5a1fb30b059d3e43c3208e504d487aa43b8a65f1054082274d3e19081a2eb88c6c89e5a0818a5aae0038103c9015900b1c04b15eaf012de782c44526daf01860082194133e1f311fc497054a71e0c155380c57045405c701adafa1c062d0e09870bd5829ac2e0e0afb2caf9238c133e170d0acf6cc0617ba084d7300b0c0418aea600e180c30043be21fa50432b68043da209d104f3b240413e21de5060a9c4f4162ee90105c985e4c2cca09653d8b87cb4116a4576f480c72d4296aa100e480c77ac3fd617ab0ab5853ec2d0e0a8737ca6840610ca8e01060a872e413e216e73fb19487489e67d773dab63806ea3ab8010f8b6d80610ca2d050af297053cc031cb523bf69806135a17a30501be80644d66b770b83768066356b2012e76830bc296ab8017900d1efc105db2018fd2b4806172617930b3282594c9e66b34c100c21943ffe16bf0bd382e5c16ee08ef0f8f830fc2e7e1e2f0f5f8217c148a84016200ca2bcbab98401ae76be006c85ee800dc00c5c34992e49773beb7a006135a1cdd0aee87bb310031fa504c2a400360037b5f3b2174006296a5dfec800c52d4a9fde001beff8219340031fa50b328c764ff720b2b0f95822ac7ab61d190aa987d4c29a665f10ab985bcc39e6097314a59e6542b717dff8f299ff3abbff16513b3f995fcef7e477f38b7953fce5fe2cef257f82194149e7fcf0e5c85c3c3f2217511adc820cc2c6615530a698542c1696208505e697efa95ff6dcd04325cbfe10ca16570e738794c128a0ab9231e9f0bcea3a7d76aa7fc7e943d8a16a9303797a3cefae08330619828ccc9e6155305a987d4c29e61ef306398f56c669665f0a3bfc2194135a17a30e9e82cf42b2e1cbf0f2988c8c2df97d7f8b5491f74cee21f53051987cccb72d657f8beb9a5fc3c466e5f3f2f5a5fe10ca0a370f2982194e2de524f2f4b88c6c94ee2f473a3f5d9fe10ca0b0d2f4b88c6cef2e4a372b3b87d4cccee647f0beb828dc80fe1e533dab9cedce8ff0ab90e5c939dac8ff084d0bc6856348bae14df0aef85d44cd2e6bcf1a69501fe146e0b8d0f6b57efe2b1e31ab052753efe17a209f0bbdfdc5bcb77e4dcd303751efe10ca1e53340a56efe2be2716f26e693afc3ea61fd3051987ccc1416090b0ea587cac2ea21f513bf687e443b2217910f88901f42b1215530e5687ecc105a5fab34d453afe10021753063992afc3a3217030441856a467554abf8f56831cc2a561d190a8c82c8c3b52) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85b56e8b4d443a4e3b210a4c877c43f4a0865748882d3c3f9e1e850e5c822bcea2e1de10b5282cc4623656dd04f86b747eba21fa4e6e8c7e952ba2f5d18586ba44416ca2936cae8c7f3c3f4a0865748882d3c16ca1cb92d5a92cd46782298143808a4db13a31df10fd285e8c17ba084d748882d943d0adcd17b68a9b44298a1cc5151282cbd77022a85149b7db463be217a30aa68753507220a2ed368e1b443b4e477ec368c2195b5a2a4c1616876b4618021df104328574413ce16e70ef3ad8042d4a0b175dc0a82043e2dc2d184329ff3cb9da1cb90b2777346180209ad0f8a82254175e1e1f058fa7e442f9dd4d18ef885e8c2eb2b0d10a62873143f5e1fa505ee82135d2222a2505b287a1520820c6ed868c26b501a214ed0ed387e7c17ba477ec068c26b5d2a20bdd0fae85b743bde1eed0a7d873ec15f617ab0435829ac3ad61deb0e4d8536c2e0e1e9b04ed8286c130e0b9f060085945b722e35169a8c7a043b021de0f1a8ede843a4e1fa51d90ba4443f9e1e8504579125c4eb6855104cfa820410ca159f33d585f0c2ae20ae50642615463e621f8304f88268c3a0a16f8f4a8c30043be216516dc8bd145a0a208410444856043b8efe5104268749bfca3c9010e9387e9410cae9110f4282f1d09820c15057285794526e09ad562885c1c3e0e17ab043582eec2cf60a9b0e6d821ed04a21f310fc1827c413f21571224b82c74474982519742856d42f8615710a868255464b5ac51acaf8568c2f862e84fa28c30043be21fa50432829042ba2170904f3ac1454a22b6010b72ba4443d0a1de75dc09f5dc526db05184268545ba0a30c0104d6bae443e2a08950f0f85f3d3f22084d0ef767e463f4a17a37488877bc3d0a16d50f9782cec117617ab0f3585a1c190e15a376b08768bb7231fa505b2a3283d7231df10fd285e8d9b22154d0ea6828bdd2220b9f0f428213507231caf5910a76444d0a2936cec8c5f0c2ae2619d0486736470d225ced149b82194161ac90174c885b943bca0c15188d9cccc966a870116357a64618021fa50432a5a44133e170d7488a1c042b3e1e851b7a99eac115e0c87057285f0c2ae21e6b330e827c43ed616a10598877832d230c011fc487cc54e02538ec348c7f3c109a31ab23df852d5e4020c2f0b86a420315230865060a919bc7641d2918fd2821943ffe1e9f0e9f8799c3d7e09ef0e5f8595c2b7ee9110b2f82d9414ca1e650f42a744439721ecf0a5a9487489e608330619828cc2c66155305a987d4c29a615d30e9982ccc1916168b0fa582cac39661d73052582d2c3f227ded0f6aadc443a22736edb88c20042be21ead05d18c7e443320bcd0616820b4191a1fb105048598c7f8a0b890a5e85f4412da3d2b054078c462f460bab063585eac14d60c0704c3960bb3a2359d91677a3e835a231f312dd7734466a4a0864c688c21943ffe0b770f2982bdb2a2355030a729bc0b4a230c010ef88310414821ed104e8b240413e1e911860082194135a17a34100be9843e5208a90a54872a4118e1f670e5b829dc2aee14f705c082db4166e0af704db831143ca60bdd0426a70442dca1de5060a8ec84e666ad61060d8786c2b46086b0ab58756c3b0e36f50e7185edc80f215c30e9b85cdd1942c680ce08c21942f46dfe10e928539415ca2d050e5aa204573c2081b0f0d85eac2ad60c073cb88761c3bfa15bd0f498738b1023086505a487a942b4a17370e9ba3285c9c2c6810ef5b39843fd5dfe18fd2a6b855ac293e16b70aa7842e6e166504b28c764ff720b2b0b9587cac115664790aa982d4c3ea614d30ab9877cc39e614cb04b9a598327c308650bd1ae78410360c1b0f0d85eac10d6156b0ef5820ec2e0e15eb0ec3878542b461da31b7a8738c3ef215c30fb8827c373c31df1043283224184adf60d4f0c7e941692d6e10b9bb07842f56655f4ab082c943a6dc1e18432877ac107617070f0a8768cb2be1f790edb827c42ce2b6e1d04085edbadc308650538afd843db617ab0ef5820ec2e0eb56104f866b863f4a08650bd18579439721d374650bad85bec20b495c7085eac3bd614db0b83853e439f215a304788760dc9c20b250b9b82c142b8674aef270c57c43f4ab84178e0877145401b8e18fd285e8c3db616875fb085cdd8d020b250bdbae1046dea32050f838244c10d6755d0e716fd8614e20b04efb0c77c42f460c890a98853e429b61cdb0bd5821ac13d6168705f587c1c6dea09f10ad18768ddac21f70f5b0c206c18361e1b0bd5821ac2ad614db0b838276c3b0e14f91b7a823c42f6e0b05634085cdbdac31d8317326b58610ca0a250ec19cccc44d5b5618f0a87de43b4595618af887e942ab6c961050487714162264f35c20855445cea1d36e4b0c7e9416661f330aa987d4c10661fb30b0585d4c81f208e5452085b143a6e7333324b9957b9cc317ab0ab585edc2d0e0a871b7a65986137245cd2382997c4113268ccfd30c300410ca09ad483087c54112a0baf0f0f82c7c153e1e9f0be7877bc128a1e5305ee8213410ca17a30e5a968f42daa17ef059d87cec117617ab0535879ac2d0e160706438568c3b4636f50ec18207c39c6170d0449877f439727ecf0ea76418709421d3f0f33827bc397e16570adf8597c59deafa0f7d0c52d4ecfdafa1acecb5e851f4368f17bd0c72d4ca99b7a185868a4dbaf4308010af887e9410ca1ead05d1872e43d9e8ca170d083194114a14a50592a468410660c3305198554c16a61f5304a98574c3a660b330b3987d2c165609330e59875cc18e640f90504952bc2cc69e810588825b4299a1e1905c4872743d521e310540856442942a0810fd864687ba82a5c0f0d0c7e9570821dc505e2b3284100215f10f56820cc18660a330aa982d4c3ea609530e9982ccc2d6617730a79857cc3e96289b0f69824cc18e640f90504b3a048e0a0b91047487da42c320ac932f882a0410e20bed0e8885b0541021630e650f75059a418ca18fd28599412cacc40ea50c7e94172617930b32825948aed84a18ef8821942f4609450f29a4884129a) (ReplayFast.packedGroup 6 0xc0f5fc46012610ca9f890b1b6fe2613ee160f57c467e263c8a16b979c46be272f12bb88e7c4c762c1716155305a98552ced2d9789843282f843c8e14c70b5c872d51d61bb898432ace242a720ab90b5c85bdc1742f8f0f9c4c72d4b8d9b3898e5ab76c4b8d99389c184bc624161ac989048b8545d5b11bd8984d68ba8c2f459d898fd2b8c243aadad898fd7ad6239b1308332d8e82c443ea1b589852f82e7c3a4e16d7062f857bc3d6e179f0bd78767c2a4e0ba10a5a91b6b9313e2090432626272d620c8ef8c4eba25a311b1898f95a17c3a31308650fd78856414be15170e9382e7c133e17f70b5c90c5c2dadae89850c85e7c2f5e0b9f0f5b852d43f5e15170af78297c3a4e099f0ecf8549c122e0c5f518482e843f4a08650b28822e5dc121fa50432b8224130a1e850b6b87f3c115e1f8d7f0482094833a5c430a7d82bec2df61efb188d85eac14d61e6b0ab585b943bd614db041d87eec2e0e0a1b046d85eec12d69308f044dfb3cfbda0b4f0fa885d442f221d91192a901f42aa61fb30b6b820043f1afe09054cbac24efda1f413c4b87464179a155d2cc18567bd61308010af887e9415025b1d15dd82624f8959309ca8882193c61317394b5868c2610ca1539590460c26176a0a5f690485f74b8860afb05358261c2f5e0c5f05cf8245c2a4e179f7c8487e9411722158fc84c5fdc10cabe090b8685b5c2bde1faf0a8b8749c3d6e1d9f0acf82514174267ab055cbf82766621e8edf04c767c10caae097704c25142dadae098af787ebc2a2e1d270f5b87e95e41214b57b788cbd4e1ae166504b282d94c9e67fab05e69e25d8be18a0992f28cbd3e41308655904c2ae5e811d2098432a9025c4131539055c85ae42bde1eb70bcf85ebc3b3e1527048b8317c2feef4098f47ad026174296b0ea04c9f143f4994098fd2826148cb9a409d0f882c34173e15ef0fd78545c3a4e1eb70bcf85ebc3b3e1527048b8317c174208650bd1b37c4116a29553ef6ab7c43c8a1651288bbe7c4169e1e8f0b6b8d9ac17560c6b0bd5829ac12360a5b041d878ec2d760a1b0e5d8261d27e21e250e71825f4a78d93f19d90877c410ca17a30f0a876942b4a1ce30644876f4abf9adf1855aa4bc39be316515af8852d525e1b5f18a5abdbc5f3e21e8f341e9355b8be3666f0400617c663b26a96fcf8c7e943e727b17206b667c617461fff0ab985bcc13963b6b04bc85b8c397991f184c5885542b15a1f18ecf852d418be091747788545c173e1d270fd792d8c2dad8ef185d0b5bc3ede317533df69325bade3aaf10b6b857bc3f5e15170e9382e7c3d6e179f0bd78549ce4cdaaf18af7859442f3e1faf0a939517d25e308010fd285fdc3d6e08b946788599412ca0b6518ec89794c9e6d4f0c678d325cbd2e7797293b753c62ea214ab0ec882b4c150208b33bf67e3c63ffe8371045ab23c5a1e21cb50b9f723c63ffe2725058787f743d7dd0f18fffbfdc4396a16bf05bb830fdbee1ff718fff872d43e3ddf718fffb5dc4396a17a705cb823bc3d7eb671048775dc63ffea37163b8872d411ddc7718fff872d42f4e0b970487bc9c596e27ded6a5872dc63ffeb3711aa585d7b66e31fff0b8687f5c635616ded1b8c7ffc396a1ebec1b8c21943ffed171057b87a7c3a7e1e67058787afc13de1cbf0b2b856fc3fba16b97cb88b894146df971d8b8a65c372e31fa505b2b528332e316e10f709b97c296a7b17118d9cb5b62e364c51e00745c610ca1fff1392ac9c42d7e17a705cb82ddc11de1f1f061f85cfc121e1e456b38ad9c6c98a5d5ceb38c7ffd14e214b56a589ec5cfbda9a710b6f8c6adad619a718fffa82043fae48150baf629c63ffef271842687f5b64e30c010432826b42f461e53603887ca4115214a90e5b829dc2aee14f70f1b85ae43c8a171904cd8766c173617ab0535879ac2ab616870b038321c17fa1dfd0ade8738c11261e93203c8568c3a6e0b0d3f67701c7cf62807185fb87b8415adbfb18bd185b5416761f3b045d85eac14d61e6b0b438581c190e5054f3d8c26b42f46abb10e9e82cf43b4e15970f079b3142df9abb18432826b42f46bdb105018580c14ce0c570e8787914cdba4cc50b836f6c75b62ddb18432825143c8a1556d6d8c2195cb6216a7054b8283c3bae16b9286b796c77d62f9b162d8c535d0b631ee10afb7e6c610caa1b10b5c872e429ce1ef70aab8213463564815040787fdc2e1a7eced0d8fde85836370f1166c87b842acdbeb18ea387b84398d9eb18a5a9b0bcf85daeb1a90e9ed5c89e58eb18432879148caa2cd8eb58dc3dc59b196b1850caccc429ae1fff4d5887f5c10ca1e53051b66ac6146eecb10b428775c2dae1fa50fff87f5c12ae1d47056b830dcd35e0bdd0f62b22c4396ad000f658c775c2ace1fff6398a22c5f1621fd6ea58c5d443ea217910ec88744416222d00fc58c30dc2faebb3104ab85b5c15ae4b5ee458c5aa5400188b18fff87f5c12ae1d47056b830dc2faebb310fd2abcc416ca16d75398872d56e61af318b6ba9cc52e62d7315b98c52d4cafdd731cd98821932e6308b53d8b962bb4e6316b52c9e71cc63ffe1fd76d98aecc617ba16d6ed98c52d596619b31ea50872e519420b56e598dec5c2dae1cb53b3f6ccc6180209ad0fffa20059a22b1310f94872a4118e1f670e5b829dc16ee0b37057ba3444136e1fa5042682f75d2220b650f4285cdde2621db75b7082195770214e5057296733e2631f313a1e6c4c610ca09ad0fffb4a459c621ced05338315c2d7e1e53052f8213417baa600e718ed8c504018e31e2008217bec631fff042f6d8c610ca1e536d188744416221fa5748882994296a409ced18f80c4116a1cb50ef782e7c3f5e7b170fa8b08c4161a1f8d0ec69175b84631f9f0a8b830043f4a0865748887f3c3a4e7ded0f429ddcc115e0c15057282bf4b3e6c90143808267c2e1a159f1b7a855c42f86170704f8998742f560b310b508b633c063d4d10b28a27443bde0b9f0fcf830043f5ecdd12e21853ec39f60afb0bd5821ac14d61d6b0ef58756c1436)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14cd32ce85eac117a0a5b04ac854dc297a16a918baa67c32033d7e9197a78067995208010fd282e8c12321d41063c859e4150208e50f1087c943c0a59bd0b3175fa63f4a1ead05d18254c3aa617530e698554c16a61f530569878ac2b561f2b0565937341646170304418e8542cc6096d061685c947b35dde9f2f487e9410ca1d930fc982bdc136e0bdd5f74a55a585d1e5e9e4f4a344523d21fa50b9c874e42a6e1d3727ee875f4b7b9c9e9d8f4a87a4136df1e995b5a75a363d31fa5045ca47a6174214b53bbb687a615ee0bdd6ab4bfba785d2bee984268255bbdd31fff5b748217bddd31fff637482e9b9dd31fa5045c8cbd4eeedb6e9cb548597badd31ead0a659a73c8879a6e9c37487e938dd396a90b3361ba611720b515d74c20cc146616330aa987d4c29a61f4b0595854ac887a0b4b26e6a8ba6e4be1f22e174c788d7ad20c010fd282194135a17a341b4ab5a42a521f290454852a42e8e0b670a5b85adc18ee0977047b830a5f6d217190f1b822e4174289690a9b8e1ecf56e0bbd06038581c12226b5f0bd5829ac2d8a14e50412878942d0e088772b482cdc39c615a30e9b826142b86d368fdb4c766c17360a6b0f3599d7c2f46160704c3877f4e16a0bfce9b4c5cdc164a64f312f29fee59d5183698fd2826dddad1bd69d6b4872d4136d9d698a5ab6ea3dad30c294b546b5a6661296a8e6b4cc4948ebe1736fab4c54dd6ad30ba144b4755a610ca956984a28255bcad317a30e719957c12fa7396fcb4c7ffd2d521f1f043287ffc3fae094578b4625a731521fa4f8b4c217d62d3f801240a745a63ffe175f0feba85a610ca1fff04a2aaea51cd23b21050d829ac18d63539042f639a7ed521df10fd287ffc1742085f0f70825846a7208e1048782eac3f560c6b04b5822e42f56086b0535855ad7d9216eb0ef58726c14b6083b0b83857ac3d361d5b04c387bec109ee8010ad1889aca6be6f9514908b1ac2a8681c9475482abcda06afa904f887dc56f5215c904e48ca542be61df3049c85b142aa60b5305678582c2e5631d96a046bea63be21eb105248312416b1b7a98ef887e943ffe09b10fb885724139209397ed482b3bb753f6f1197abaea7195270d6d5d4c54e5ed521fff0b6f85c34296af6f158c487d4c18e60bf36ed47f6a6164a17690482776a63f4a08650fff82e8410be1ee11a9c8243c17560c6b04b5afb242f560a6b0ab58213c2e0e09870f7d852e5d0026f95056794d7c2b461e2f05579b40c2a860b250bb498a8c3c320a050ba887ee4c9e5cea9b151855431d535a3504d67daa63ffe085f7c008c6ab2d530c010432826b43ca6e8a9048a87c54112a1627050b82adc2b5e0baf0b0f8787c3a3e0b1f0e4f82a7d59521539055c85ae42d1e0bf705d0afb23595348af6a54732a639d2096cc654c7e9416ca17657c24752a610cab8a962548251415adc4a9856b877bc109abfb0dc54c2f743bddd8a99ca887ecb315317395f647a2a7a1521da7785482f743f3df0a98bebb98043f3dd0a98432a4e2417ba9b2905268729c2d4e1497054b821dc3cde0a1f0bef878fc127e1dd704a28213410ca8f410a9c82ae42d720b8f5a048283b365309ad0bd1a4ca414060a67062b830dc109afa00c994ecb253a5208d104a385f9dba529e2904b3774a699ea0864ce94ed4a417c21e470fe382195bc521546da94c21950a520aa70e4b825bdbc5215d6c294ea4a42a8a08270ff382195bc5208d6d494e44a43e8e1767045b8795dbc520864c894c21941742ee290ad38265c16de0bd76f14c25153c531cb579147b8a76452ddb16d14b16c54c520c67041b8543c109a9ec8d314ee8a42a72beb14ae4abb237453beb17514768a62ace1ee10a737a8a6396af2290e6bb7b255d91f2298426a6f2364531fa50432828642ca208b946148309c102e1daf05778535d131209450426a03231853086547e4a2b2590521cb56014b40a410caafc95f64a7f2415724aff341e9757c3dadc82986338215c3ebe47bf041b740a62ace0b1775e4825148c79c02984328751c2e4e0945231ea5d233f93098f23dfae9235f931cd723df82fbb1f93086505dab0f242fca0ab95d24821352e921cb56de48215d3791dbc9f5e4a6f2757923538f5e4c585d0891abc985d5825ac6e6217ab0ab5b8c44180e17070f7d8a5e38793edc90f138319c5d0a1cb55cb8a7ac3db93f9c946e4a5724106d8dc9dae48f1148f9db5c9f2e498ddd2b931cb53fe779726396ab9717000bbe856e61f9c98fd2821942c2e08570ab39f5dd089209450426872d572e20bbd259a8279c130ad000c0e4db2bc1359fec98a5a9d5db7d930a994b5877b27a2e2f2c8cf64c21942d724b62d764c751ccaae1556c764c200412821e510540824843a69e6c98400857c43f4a0ba30fa6823342cc60a090e5285e4457ca2bf8c564c213480fdf2c991e2821936593098d7fa4855143f8e0c270bf38205c116e1daf04b782dbc15de0ba15464733261002094b0aa582d2c2aa60b530a698262c17161633161c8a534791a154105a0879d351931fa504328535c128a90c9045ca16c32193c0c90647a2625f1e1c0c98432a032615728f40ffa4c2195e0920a195524854e4182a17e5055c872e495de14b55da465d263e8e1e2705538569c18ceb3310b636ed2726920be104a387d1c104e1e2705538569c18ceb4090b6364d2618021df16aa4823443da209d10f2385d9c3fce16170e4b8265c10ae844904f8a8523aa9331ab046ba852412ce15475d2487edc183e1f4f0ec7872d4949e4bed04a582d2c2aa614d304a9858cc89e5a149840085e843f421cd70f2b820dc2bae09670aa382f5c3aae0b57054088de412a61f910aa98d6e41296735f1d2a6e92639ae1e57041b82f5d3b11aa49d92487d1c2ece31ab0f2b6c92744921e270b0b8c6ac39ada2498432bce24128a096705d08235c2bae14b50aa3872d4949e08370ea387e942ca208b905ebae5c4cafd8449cb588739bf0931fa50b328259463b225e53279852ac47b2c5f0f824c219500929f8904738543c3bee) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0105f085f843fc21e470ba387f1c2c4e1ca704d382e9c2a8e14b55374b5ae610ca14c70b5cb9f634d7308010f56aeae43a2a5c94dd5cc7ffde5720b770f8f87ffdb472fe3904877cae7a17284b9415cb0ae51a72da390afb70ae7b4721e0ec15cc26b414329cb90a76bf8e339731df1465cad2e43e12b938c65cc2ebc915ef338da5cf94e43be20b09799c822d4396aacd8c25cc255db1721ee104db762e6180209ad0f94822a429521cb7053b855dde071d0b98432854e42d720ab90e5cbfce301731cb50bfb7fce61742bb396f9cc7bdc2dee14b557586bce6135a1fff057685ff410ce1f770a4f87cfc2d7ea4996d9c8743d7673ec393ae776ce716720c36cd9ce94e5b4721d0ed59cc7e943b0aa1d8c59cc7b8414bdf339fe9c87d1c2ece0ab7043ba8ce63d6ec5391a9c8795bfa738d39048a8789c2c2e0a1f0af7b316439ad8d39dc9ca54e43bddb5398ec2a01c3aa731ee105fb654e7b4728070f29cc52d571b1a539850cbf8e38a73096b4fac855ad9731b939e49c85a9c152e9a390a5aa90e39273da39409cb44e5fc7217f6e89cff8e429cec1392cec8555b82739f5960d8604e6398efe398a5aa4f637c731ce30a868324c3c19ee398bd1853ec39f60afb0bd5821ac14d61fbb0603879ec130e479f4dcc7e8e6185ea2390ac7768e6296a9838cd1cc52d56071ea398fd2822e47ff2446d3b168d7d42c15d239cb548595b247309ad0576a926344730bbd30b8708e6180209ad0f94822a4295214f7781c7b0e612961d4b0aa987d4c3e960b2b0a95b5ba49b9adb98d21ce9e6530720a0ec21cc21942c2a46af1d90760e63fba24d2cc1cc7e943b0a9038d41cd325cf6aed758c41ce40e42aadf039eef4878db60730a19746c740e61432b7d8c81cc7e941172ec5967748254c2ea61cd30aa987d4c15a6094b0f9582b2c9b9a9e58dbecfef6511b1d7d9860b8307dd1b1e7d9e3ecbf76545b1c7d9dc6cadd642a4dfbd98fff823442fce14970f4b8765c3f2e096769ec87f74122dd3d9e86c8245b27b31fff48ec82c657bb21f6f7eecc7f742f5dbdd98fffb57642d7e17a705cb85cfdec622cd918009697babb31fdd0e93aa7643c8e09a70433973743df6156b04b58d9ac2a8da9d9f8ec8725c2b2eacd8f8ecc297c3b3ef8d95c6c64767b1b2c1d8f0ecc7b842a2da1d9c5cc830db83b308650fffadb6417c21e470e538269c174e08670b5cb7d642a4db6d9c36cb5b663ffe258d0feb79b663be20c896f4c8e35b0db308650b5ca336565b2c2d9052682a9c392e163f6fac8767b65b308270ff3879bc39dea2d9efac85ebb85b3bcd90e9387b843a8dbcd9d66c87b84186e15675c6c6b36614be15175c6c633663b4e1597426c82eac2f560c0712cd872d43f3d84d9966c87e7bf1b31fdd0fcf6e367d1b2d8d98fd787b8429ade8d9c46c8775c3dc20b9ec46cf836581b215eed86cc2e845cb1d0d98e5a8b3bcaa99e0d9c06c85e7d81b31fdd6fac60367eeb28f590b6bb7d6659b29f598635829ac130e3c017bd063d663fba16d6fbacfe5656eb31cb5662c75d662be20ba348f8b3e247556eba904a58552c2aa60b5305998322c2d160b2b0e5987b55dab2082d10cc82f34185a1663161c8282416065d1d66647b566100215f17364a3b2416a2294d0bc882a041412154105c471566396acc59041b7e56610ca16453173b59656cb2a1594bcc87e9416721f3905a787a3c177aba58d0ace5965dcb1c15985d187ffc3f320b990af1872f33cb3a2e904517b9663d6e0ba10f308bd34ef2e7c2edb2cf19643f49d659aa4b97deb2cb31fa50586a19658cb31f936f74619665d9a0c5f308b6e9666cd608650bd182eac18d617ab05358301c130e1efd04be879f439c628fb0f128a71bf8b31cb54e2c6f166ab9e425f6acc6716798b20bd6f62cc78ac6bea4a36e62ccd4e4b3b22cef32a66d166155a3e8113bc651672d5209eef22ce5aa414ada4598fff82afc2d7e0ba705cb82ddc11de171f0f8f830fc2e7e1ebf042fb416789321fd6c82cc7ffd7f31e059cb5485a7b40b31fff0a94875dd2d521cf6dfccc52dc3ede96a90f777be6618021fff0fc0aaa642f4df799cb54854fb6f3396a904df75e672d5214becbccddef4b9b9e799f6b4874fb4f3396a90e9f71e6610ca96a90b5c82c3b7733f96968b476e6677360ba2cdccc738c780231510efe72e663df63080c5ccc297c3dc21d0ed9ccc21943e62350b0a7296e7b47331f31244f70e6610ca0a25062182be37b3315f10fd282e8c178a1dc50b318282418a23ac4daccc22d5dd31d59999cc9aa3b2b3308010af887e942fc21fe104088571c158e14c705a887b142d522804c4ccc7e9417ce1f3704d787bbca8be1f93197a8ffe462ca0952df4ce5aa4397dde998e9885cc4e079ee998fd2822e4174277bec74cc7fe41231f69985d185d0d41321662cb4cc7e941746160b0f158239416461f250441ae2642cc5ea9985d0a5263553396a90f3372a66174632f504a985d4c11a615530fa98534c3c661fb30b798272c39561f2b0579824642cc615b90ed48856c2af1d4998a5a96efb29334cbf68007926665ea6676d24ce5aa42b7dc4998426b100562d2d168dc4cc7ab416561f2b0aa987d4c2c1617530a65b8063613308790b3c82814df3a0918d04cc7cac3ea61753197ab54637e331fa504328739413ca0c450bc282cdc2e6e08b90af887e95ac329e196bf4b54643ea61f330f3982dcc121616ab528c82b8c2e0615c50472b50242e4a1d37044c82824cabe14cd32ce85eac117a0a5b04ac854dc2d520b1105cc7546618e614cb26e6954534a331fa505d185e8c12161f2b0ed58598c12261f25329ca50242f7a0c7d0a9b874dc2c72155b0ead85eac10d60a5b0f4391c5b3c330ba30a9185d0c3e860923550cb62a4bf55d61985d1a40642a4617430fa18248d543216630f9587d4c2ea632f4d50cc7e943d5a0ae30ae2b70643ea60c7304f98532c12da1da938af85fe41231dc198af887e943d5a1f330f398242c2d5608e56a0485c9417f21d37044c82824cabe) (ReplayFast.packedGroup 6 0x1f270f989e17b584b15f10432826b43ffebc4575a2823441012094705b385f9c142e14970f4b8765c3f2e1d174be28239d4f8a15390f5c82ae439720ae757e282c343e1a0967048b85c5cb3b235f2d7e2c52d43f4aeb450fc982e8575d2220ecbe2c21942d72c7c4d3e2e1f14122dc7c58a5ab40e30f8bb75904b37ef17378a1daf5bac8735b378bcbc504b7aaf176eb215d6e5e2fcf1415dec558f9e2c5654396acdc551e2a16c56eb1a3c5f5a28788c571a6e5f0a6b87e95d68a1f931984a34e39b8b1fa575a2876146612a5c55e2c82b8429ada5c58ef887e942f46eb45516282314158a1e09045c8535c2f1ad2c50f86859bcb3b209ad75a2852d41742353904709c5bc17560c6b04b5937342f560a6b0ab5823ac14b60b3b0b5d872ec3df616d504ea825543dda1ebd061a824442d2225f505548db93a58b1fa575a287e4db471a2c58fd2bad143f26b9390586add646f6a08b90eab82e85198b47dd0fa9828cc3e6614b562f89dfb412a6155366c47e3163f4a1ead75a287d0ded32096d0ae2876a51d32ae44d862c77c42f46bc4504a687534169a16a7054b829dc3c3e093f0eb18557c3bae0b9f0bc6872d42b2a6b7775a28788c2d761fbb048396ddb768b1fa575a287e4d7271eb458fd2b21143ffebc457ca282afc2d7e17a70ecb82e5c3aee0b770fb7823bc2e3e1f1f041f830fc167e173f0baf87afc3fae1f8d1984a38c57731c54586009b5dc3be1f9458fd2b3915cf321fa556b487bbc2b7e153f04df8295c297e1cbf0b4f827bc3d3e16570b2f8799c39ee0a370614ae6135c8b8a092061739163f4a08655e22854a416ce14b70e5b85adc18ee0a7704bb855dc11ee14f7057b876dd1a2209b704ab85e3417ba0945617485ae415720c297ab4878db788b0bb56a4282c34111a170d5422b6115888aad690a94852dc2d6e097764c2711163ffe1d770fb782cfde089d8458f77852fc39eef044d422c7e95908b17470614bbba3e08b08010f5687ffdcf0a09150e8a82c543c4e16170b5b876bc183e0a1f0a8f85c7c113e149f0b4f8735cfebe15eef3c2c7e943ffe8385055f85afc2f4e1d9705cb82ddc11de1f1f041f830fc2e7e1ebf042f87f5c1852c40150b460e163f4ac9854ec2830a5c8b19d858fd2830a5df3292397bcca9e65a472b7995f4ca51652d52dee9117c87a7d730bb759043282ae58f32b56905277261618021fa50432826b4174608a90e5482d9c396e0c77053b855dc11ee14f7057ba3444136e095705ee8251585d21539057285ae415721cb90614b35a43c6e15370e9bbade43d0a0b250bb48754c2ea608d312f282d4c3ea614d30f6282f143b8a1df30f9582bcc137269f10b318544c1409d4858fd287ffda20a1d930fc98599412ca0b650bb287d95df32a0594ddca4165ee0a0b670e5b85adc18ee0a7704bb855dc16ee08f70a7b82bdc4bcaeb790432abee58471f7058fffbc415ce0ad799059f79c16296a9505491cb91652d52f79953ccb48e56f32e0597b7887a7cff7264f318ecaeee4165615536f74a741410ca0ab9197a955db3a0b08010e5a8cbd5a9421f510aae87464c59a422cca82c7ffc157e16bf0ecb82e5c11de171f0f8f820fc187e1ebf5dcca29c5bdd1f1058fffafa642e7dd1058af887e9417461fff4d0287514168a17c705f387cdc296e09af0ad7855bc3ede14ef6d02830a4296a8605751cae8130c0b1fa50ec2ae81727b209f6ed02eb5a43ddd9a058af882e8c3ffed8050b2687934294e08970fdb831dc183e161f0eef820fc147e33097bcc852b412961d4b0aa987d4c12a61f4b0639854ac296af805050ca4f63f00b0c0f1f85b9263b00b1fa50fffb4de42d0a15650eb2879953ff20abf05d385e9c3b2e1d770b8f82cfd48b2bf790fd267fe6135a8ff90576aace549318ff98fd2821942f4693f90a718729c2d4e1497054b829dc3c3e17df0fef878fd4f321d85050785ae571b208b5799c64fe63f4a08654fbcac3e5abf20a3d0f538569c2d2e09970e8f852fc3b0a160f0b5cb94e3abf3e5f9052bae7e3cbf31fa50ec2ae7e4128e0a1742bc6e7e63f4af1f94a2c8761429ae15f70f7087ebbe3f3def904dfbbe6540b29bb90e5f85a7c3d3e16574eb4beee3bdf31fa5043287ab43b0ac6f90b3687e9c18ce08570e4f822fddb72150ee37cc2195e5f20be10f238589c134e15470a6385ae4296ae7d8f97cf8be42fae1e0f0f7087e7bc5f30865527c822d4f6aef6f14e7c85ae501719cf9da7cb5d64122a1e270b0bb5f643bedb4f98fa385d9c156ee8d90b1b693e610cab8f94c7ca26e42c6db8f98432a26e43bed98f98432a34e42d720ab90e5c82e85be71b0f98fd2854a42e8e0b670b5b825dc11ee0af75fbcc7614296aa838cfbcc21943c461e53502ca6ee52d520b670e5b85adc12ee1577047b826dc17ba14b57b78bfba5d6f308650b5c82ae43c6e1537197aa25a3a6f31fa50614820043ffed979044083204128e0b67050b85a5c3b2e1797722c852d50af20a190fd2822e4174252972ceb615e610ca08e70b5cbef63b2f315f10fffabce59cf21fa7047b82afd6f3226bb0f15854ac2aa61f5305998752c296a16ad0556823344851ae798a9c928db9cf30801043287ab43ffebc790a94874a416520b470fa385d9c116e0ab7043b859dc3cee1d77502ca49e42c6e16b9519c649e6296a0ba13857bcce42a725e970f0c6f1e63ffeebb977cca6ee590f20b9705bb823bc2e3e1f1f061f82cfc2e7e1ebf0fff8217de3d208650fff8243c3c8ad058e43cedee4396e16b7053b825dc2aee0af74688b7ee41432c2390a9ca75a3bf7308650f1b85ae55f7317dd0f22b0ba57dd209b6dbdcf5e657d3296a9702cb48e43d3ef1e97ddcc52d57773c7995c6c82c3b3773174777747aee610ca1ead0fffbc6e418da0a3d0f538569c132e097705b78747c2fbe0b3f66dc82865db7316b90a5ab83639b7315f104328583d93721539055c872e42f1e14cf0a5a960dc3f2235b905a8ad16416222428e4dcff1642f3d89b98b5cbcce3e37308010af887ffd4d72))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa190ec287e95788aeb450fc9bd154133ea8d5045a82ad5207208b94c6ac2c343e1ab664d46ac7e95d68a1f937a2abcce5a1ab0b0d0f86a0d93c1abf4554d1c85fdb81ab0c010ef8af1143da209d10ae8877442b2e0c570f4082c5d2eaae1d90a7365d563f4a086575a2bd15414321d85045c8545c2f1a1cb50acaae554182a0ae50af285f9415721cb962a28739c3bd60beb0bd5821ac17561edb054d8736c10f616f50a8182e84d9e26b0f04f3857e4160a0b691bb26e5563f4a08650bd1bad143c461f936d1c8b61544aaf2550622b15142c2a1de57d2ab0e6415f20a43732a873ec15f6ee390435829ac29aa1e7b04c3af8e3ccabf45518408bacc65462d40fd2afd15429b61cdb0bd5821ac29f61687050393223e4ab1fa575a287e4de8aaea9904f368957e8aa1deb0bf585eac14d614fb0b438581ce291ac55fa2a8255dea2a16d6fa2ac3004135a1fff5e22824543e2a0895064a82a542dda162704938285c3c2e0ab70ad782ebc2c3e1e1f0e8f82c7c3e3e1c9f054f85e0411da17ef198487e9410caeb4543ca854e42d720ab905fb85a3d4f2b1d8563cac2e858e4987958ef7a6e5415ae178d55ca66e563f4ab53975a26ae57aa721fa575a287e4c143208b9465cbad143e1a081f0e5a82e85f32a16d5059d85cec3e7617ab0435829ac2d0e1ebb0b038f0050e2a1dfd0ade9025bf32b1fa575a287e4c2abac7250b4782ef5a93208650bd185f3c188a1f310412a0a543a9e96950b0a8ec8429e2843911c38306c64361ce30435879ec7ae996958fd285e8de92a3c0111c38738dd52a1f2f0592b4a53d52b08650ab88308c134a09f118208c96ba52b17690a8c87ecc2aa61f9116e260a5610ca17a35a4abd254780223870e718769412fa33dafa4ac9d3c3be1b495843285e8c2c2a14f1421c88e1c64362d74fc4ac7e9417461fff75a287e4c2d521ec54a04874643f660a730aa98534c3e961d2b678a8cd94110617030e5e8598cccba3b6ae78ac7e941746eb450fc9b50243e4a08990b3196de476d587158afe87f54159a4096ed8ac7e95da2a17c7458a830a5c6298b158fd2bad143b0a08d70f70827dbc62b08d70fd2bad143c461ee104fb822e4b3b28998f68af045417ae15d7041bbd4563cae154704b382195d68afbc50a9c85ae43d72245b19848735dd68ab115058687c354aca1556d88ac7e95d68a1e230fc982e84bd9dc115840087e9410ca1ead75a285e356eb21539060a8285415ca17e50b5c87ae415721cb92cecaad95002a1d290b9482d1c3ace1fb70bbb85eb42c6e09370614876142be21fa575a287e4c396a159505d0823846a723e8b05d5831ac12d61fb3043985eac14d6156b0aa982d4c11d60b3b0b5d872ec3df60b330eb98572c2daac159687282c44176e0a090f869af3b002b15f10fd282e8dd68a1f9375f2859343c9a14a7044b8307c147e1d8f0607830a43b0a0ba123ee87d4c3a9614b50e567af96100215f10fd2bad150bca17010f8085f843fc21fa70a63830a43b0a1fa575a287e4c174215510419828cc2aa61f530fa5831cc2a56505b0f86a24930bcb1fa575a2a9b942f2e150f061487614396a1fa575a287e4c2b2a0ba104708d4e417560c6b321785eac14d608eb059d85aec397616d5687287b7c3e1a26bb0a5aab9e34dcb08010f56bab943a2a0b150a5a8e14561b1eae58fd2bad15a5ca08e70614876155849d2e585d08258411c2353905d587eac18d6096b0bd5821ac14d6156b0475877ac167616bb04ed854ec11f616470e5d87bec66121cb5487287bddd68a15950b6ab4394101e1f0d3f677439669e609acc872c7e95d68a1d8504d6856542daa34f30ef887e94135a1d2d75a287e4c2eaa085d0f2e82975c622159304968772413e20c850f98993ddd6cb1f0d6d1c6ad963f4a1ead05d1831b414da0a630f5385a5c18520ba17f6460d963f4abc450b28822e54aca0b270f6b8267c10cabc4505d0add641572c72504c76959610caeb450f11ad9942dae15470e5a9b97df78a15951840853f415721cb90a7d82bec3aae0b570bd5829ac2d761cbb04ea830d4296ac7250fc882444a19db665c4928549c2b3ebc650a5abc9938ccb1fa575a287e4c9b9a1f4b05658554c15a61fb30e6996abbe4cb9b2505d087e95788aeb450fc9b1c943d1ed49915976f1963f4a08650f5682e8d788aeb450fc985574296a9fa50bc28ccbc115e60df197a8254c2ea61cd30aa987d4c15a61fb30f1587cac1596f8c505918220c2e06096d0b31a5a6439d21f25584c67e9610caeb450f11a6c951d4ac6a50ef28ec854732081b0f0d87f3c2f56156b05c38761d974aeb4505d09f5fb974b1fa50f5682e8c2f46bc4575a287e4c3d1ed49905de8cbd412a61d530ba98734c2aa60b530fa982b4c3f66160b0b258252c3c56162b0f9582b2d234a1ce304898598c2b8a17030591be3142d86159d654c646963f4a0ba35e22bad143f260ae33ade8598c2a06082d05919167439598ea58fd2bad143f26ad1105d087f3d8e4a5bbee352c7e9410caeb450fc982e858e4a1e8f6a4c82ef43f9e1f310412ac295994a17ab0ef58246c14b6083b04f88e35cf346329504b89c0f3994b0c01043285e8c1756081b0aad85d6c2d0e6eef785282ee429f2c3990b34829a439c6bd891b9585903e14b157121776c29610caeb4505a787e44a35e17510ef582fac2fd60a330bd5821ac14d61f530bcd85a1c2cb60a3b0639872648a561e14e392e3315d68987258af887e95d68a1f93429266c962be21fa50432bad143f260ab90e5c87a3c169eb9250bd08cbd446f209530ea985d4c2aa60b530fa987e441066160b0fb98222c3d1615ab0f9982d450a4bbd9905888f683724bf12575a2764963f4aeb450fc9823943b8abec0c492c52d5c249f125a3ee948743ea60a33227978496396a15952cec8b3bc95fe8a9134ab87e9410ca09ad75a287e4c2fca1cb905d08d4e411c20bab0635825ac2f560a6b0ab5823ac167616bb0e5d87bec2daa09d56e129defc61e61ebd0f76825542e9e5eef7d1c770972b32) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x171f041f82cfc2e7e175f3a2f8217c2dbedd8d0614b4433bb1b1fa575a2876141852b70d043287ffc2b2af68d062285e143c5e0aaf0fd287ffc1172c30d0fd287ab5d68a1f93197a8254c39a61553056987ecc3c560acb26e6be314164617030441a5a6412da0c650e74ac263ed1b1fa57a2aacbd41172868d1d908c2bc1435868d8fd287ffdd68a1f937a2a82e846a720bab0fd5831ac2f56086b0535877ac10761fbb0f8d8286c130ee48d5646ac0d43c5dac8d8432bd155a1ea0b0d597aa743417cab398f246c77c410ca17a30fffbd155a1ea0b0d597a822d5521a1f3123cf96e7c39c6082506128213c1912c72505a4859c4772217a10fd08cbd45a021e9104a982c444909b70d8432854e4182a15e50bf2856543ffef45505d0825846a720bab063585eac14d61deb048d8286d6a1a9d0d0f17b0c37fa1ac72504277f4363f4aeb450fc9ba4333a1bf455687a82c3565ea1f313c2f97a7b6a1b1fff7a2ab43d4161ab2f5548687cc58e4a09f10427859c5cdb1e90d854cb5263521b1fa50fffbad143f26b5990f177443765ea82f4c886f5035bc1abe0d04a38789c18cea80cdf06e58355c19de0d8bf3876bc15dea80cd706f1835b41a174705b385adc11ee81f4cb06c5ff43f2e149f41fa71836134e1e970a8f822fd03e9da0dde22bd15565ea9c0d7106a0fd42c2e0bef0e6bb04542bdde20dde22bd15565ea08570faf820dd822a0c5ece06ef115e8aab2f504688745c12cec115048b75037788af455597a828f42b4e099704bb82dbc3e7e1d5f6d8a85e7b501b0c010ef887e95788ab2f541fa87e0417c20c110b08878443e120aa70ed38299c2e4e1d470e93830a5afea1ee17d5a75fd63f4aeb450ec2822e527ea0ba10aca872d5d7eac7250b637afd7e8aab2f505de91374186a20a33d2f85aeb27eb08650a9c82ae58f2a16c6c1fac7e9410cabc4575a2bd15565eaa9f50fe38205c396e096f0bb785bbc18de1faf7de2854e42d720ab90614857dd4f2a0c8ed4faef115e8aab2f540fa8791c2e8e09a7043382c9db62a1526c0faecbd59dea1f67063b855dc29ee33095a7a73bd765eae6f5637a858fc186e3309611a79bd765ea3309497a71bd7f5ea3309657a7ebd7788af455597a82f7c12bedb150ecf72bd765eac2350bebad3d365eb1fff5862830fb25eb1fff0e4b82e5d81aa1566c17af5b6539ea0bdf505a85f5b39eb08657a2abead42d72b4f555e28767b69ebbc45505aab1543dade4f58fffaf115e8aa15290fa385d9c116e08770f3b875dc3eee15b70f2bb04543d6dd0f58fffaf115eeea15290fa385d9c3e6e08b7043b879dc3aee1f770adbbb6d43d6df7758fffaf11596ea1e270b0b85adc135e1daf050f8547c2e3e149f05f7bb6d42bddcb758fffaf115daea1545041387f9c296e1e6f61bac75bc3ede1cef0437bd155b62a17aef6bac7e943ffeeb4562ba82afc107e0b3f0febaaed43b0a258ce2baef115618ab175051e8569c132e097705b787cfc3abeedb50bcf6c5d7788a9e750bfe8319c10ae08f70577822fc3ebeedb5062f679d7788aa67505538725c18ee096f05ef858fc12beedb50ecf699d7788a9475553a8535c186e1ed70ab385f5d58a9aa758fd282195788aeb45463a87f1c2fce08170e5b85dbc2dde0c6f55da876142bee16b97a2abef143f5d8c75c23a8219c3f2e3309505a651d63be21f0905338751d08eb0c010fd282195d68a1f9355da875943b0ac0750fc082f84128e1da70e6385ae51a71c0758400bd1552f6acfb50b808791c134e14b56b5c73ed7e8aaa0b5046887a5d2f8a08e6cbdac3004135abc450f94822a429521ca90ba382d9c2aee8f34d5daccc243ffebc455612ab6d417c21e470ba387f1c394e09a705d38219c164e152776dafd155da29adb58fffab2d54b6a08c70e5b829dc16eea0b504ab696d7536af9b5050ca12d3f36b1fa50fffbad143f26da3904876a6d62f46b0c560da8238c3b4ea0b57c5aaaad41432cab4e0dae7ad43f4aeb450fc9852d520719eb58ef882195e8aafab50b5cb5ad43e12bb44eb5aef115e8aacab5040b831bde78a1faefd5aef115e8aa17f70e63857ddb969aab5d95abb2d3956bf2b50fcfa52d3e56b84b5595ac7ffd788af45569628243c141e1cc70afb8783db96b14e7768a87fdbd96bd2c50bfb6b2d6135a0aed0fd2bad143f26f4554d9c652d63f4aeb450fc9bd155927184b5fa2abf8e3f16b086575a285ae448b60c370beb8559d616abad50aab6c2d63f4aeb450fc9852d51071a0b58600826b5788ac2350f94822a429521ca90abb853dd1e6b1db704dba8cd43dc21fa50432bad143f261e376ef4876141172bf1905d0b1c95a9321537059b87cc4104a14f9162d8db93466b1fa50432bad142a720ae50af285f942d720ab90e5c878dc2a6e1d370ec2b4b143e1a17b75f1a8cbd412a61d530ba98554c16a61f5304198582c3ee6088b0f45856ac3e661f2b0a5a87e450e4a0b50df1ac7e95d68a47dd0fa987f4c14661f330f3982dcc11e6090b0ee587cad8ccaf8953a7c82cdc3f661f310aa9853e412a6d9250a6d82c942f5617370f6d855c41609c23584d685e8d788ac0d5681a8280c3c0608df052f85e342b2a1ee10fd2bad143f26f4550e878761411720ba11a9c82eac2f561fbb0b7a87cc4125eb035e392b5263a06b09ad0bd1af1159daa1d3d059e85cf43e7a1d6d05afac7543f3e1fa575a287e4de8aa178d6c1c872d42b2a24d30f07a10e42aba1d8555eabad9415bdabd58fd282195d68a1e230fc9bd1542ca208b95eea831142c5e0ba1341f6f7563be208657a2a823846a7281d505d5831ac2f560a6b0ef58726c14b616bb06038286ceebe15fd064482f942ce236e504f887cc43ad1b1d5843287ae415721f9f0e5a8565503abf45504708d4e4175617ab047585aec61e5ced58fd2af115d68a1f937a2ab2b55b62a9ad50ffb87615b472bad5f5a2bd155a1a99ad58432bd1542d729a38e56ac219539aa15390b5c87ae42fee1fa55e22bad15e8aa1d8504cfa6355a5899cd58fd2bad15c1aa) (ReplayFast.packedGroup 1 0x7ffd788ab2f57bc685514104e1fe70a5bb0dd3ef1b1fa50fffaf115d68ad0f50f86b93d5221a0abf0b5f82e9c2f4e1d9705cb82ddc11de))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 102 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 102 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 5 (by decide))⟩⟩, ⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩, ⟨(sz.holeEC 20 (by decide)), ⟨(sz.scStep1C 5 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 0 (by decide)), ⟨(sz.scPropC 8 0 (by decide)), (sz.scPropC 9 0 (by decide))⟩⟩, ⟨(sz.scIncC 9 1 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scPropC 10 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 11 1 (by decide)), ⟨(sz.scPropC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩, ⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scIncC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩, ⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 102 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = false) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b48 : f 48 = true) (b68 : f 68 = true) (b102 : f 102 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 72, 76, 79, 97, 137, 205, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 68 ||| neg 102 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 24 ||| 2 ^ 72 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 97 ||| 2 ^ 137 ||| 2 ^ 205 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h24, h72, h76, h79, h97, h137, h205, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b36 b38 b39 b48 b68 b102 b103
