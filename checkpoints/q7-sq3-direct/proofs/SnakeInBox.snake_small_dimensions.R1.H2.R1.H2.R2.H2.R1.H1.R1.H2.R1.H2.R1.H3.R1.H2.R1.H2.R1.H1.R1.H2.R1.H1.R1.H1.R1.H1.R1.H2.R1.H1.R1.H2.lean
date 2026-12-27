import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
        Bool.false_eq_true,ite_false] <;> omega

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
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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
  rw [hg]; split <;> simp

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  simpa only [List.countP_eq_length_filter] using
    (List.filter_sublist (l := badCols)).sublist.length_le.trans (by
      have := List.take_sublist (i + 1) badCols
      exact (this.filter _).length_le)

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

theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    rw [h2] at tk; contradiction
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
  · apply right; apply posOk; rw [ext_hole p w i hi]; simp [hw]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : !w.contains (badCols.getD 0 0) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by simp [prefCount, badCols, h0]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount; cases h : !w.contains (badCols.getD 0 0) <;> simp [badCols, h]
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : !w.contains (badCols.getD i 0) = true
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
  by_cases hb : !w.contains (badCols.getD i 0) = true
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
  by_cases hb : !w.contains (badCols.getD i 0) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 9866109059) (.fork (leaf 13087334531) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 12645390409731) (leaf 39033669476355)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40133852209157)))))) (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 92919001325703) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452))) (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269272494218) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 96217938911367)))) (.fork (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922))) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 26939175854089))))) (.fork (.fork (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697059465) (leaf 114908697043081)))) (.fork (.fork (leaf 114909770817673) (.fork (leaf 120899075936032527735685256) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46731190509573) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84022336846697872777953286))))) (.fork (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 122713866609000723063652486))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 88520954929301) (.fork (leaf 84122774184073) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))))) (.fork (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 14698127515) (.fork (leaf 10671579275) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 88521223397525)) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (leaf 88521357615247) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))))) (.fork (.fork (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 125906229502117) (leaf 126943852662114104741478532)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 88859811084653856798556166) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127548389367904913555996806)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 101716168335497)))))) (.fork (.fork (.fork (.fork (leaf 128104984289417) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 130304812884139)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61026184060943) (.fork (leaf 91276186993368266130636814) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807))) (.fork (leaf 131403384971431) (.fork (leaf 105015105904783) (leaf 131404458746027))))) (.fork (.fork (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 131404458745999))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 35737416622125) (.fork (leaf 35737416622097) (leaf 35737416605713)))))) (.fork (.fork (.fork (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 106114751766697))) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995733) (.fork (leaf 99517816152213) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65424633258007) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129)))))) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 4362592305)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575921) (leaf 8657575997))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))))) (.fork (.fork (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 127008023060679)))))) (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 137221566956385805480247430)) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 48933166964745)))) (.fork (.fork (leaf 57729259986953) (.fork (leaf 48933166948361) (leaf 57730333745161))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 130306155323589) (leaf 130306960662733))) (.fork (leaf 121510062301325) (.fork (leaf 130306155323533) (leaf 139035177109791426989342916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 52232104534031)))) (.fork (.fork (leaf 52232104501263) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 1712209) (leaf 53331750412361))) (.fork (leaf 53331750412305) (.fork (leaf 53331750363153) (leaf 132505178579145)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 140243660158007591654981776) (leaf 102158438020455122562727954))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 64327135158341) (leaf 46734814781461))) (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 64327672045589)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 121510330785941) (leaf 117112149942421))))) (.fork (.fork (.fork (leaf 134704470319253) (.fork (leaf 121510599237829) (leaf 134704738771093))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 52232641470487) (leaf 47834326425623))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427317907527) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 119311441748167) (leaf 135804250415315))) (.fork (leaf 122609976631447) (.fork (leaf 135804116164807) (leaf 118211661586583))))) (.fork (.fork (.fork (leaf 135804116164759) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 53332287348809))) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 53332287332425)))))) (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 136903762043081) (.fork (leaf 136903762043033) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (leaf 142662397308512430458568904) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057693)))) (.fork (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 140202699579551) (leaf 144476007398866557538582734))) (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538517150) (leaf 1843297)))))) (.fork (.fork (.fork (.fork (leaf 53332690051161) (.fork (leaf 70925010329693) (leaf 106389051217826615441096736))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 55531981545509)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 65427854876743) (.fork (leaf 108203214782563847118569510) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500738633) (.fork (leaf 108807751488355205487820840) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429613)))))) (.fork (.fork (.fork (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016382146554406048989228) (leaf 110016824881924623227781164))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438094895))))) (.fork (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 141303419363565)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 132507192107185) (leaf 132507191877809))) (.fork (leaf 132507057660081) (.fork (leaf 141303419314385) (leaf 149916247450678124873580752))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329300565) (.fork (leaf 64328208916533) (leaf 112434676543674628493180980)))))) (.fork (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756))))) (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046))) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414))))) (.fork (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615723))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833435)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443))) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980599003))) (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4276487))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503))))) (.fork (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749)))))) (.fork (.fork (.fork (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4276519) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4211023) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4292943) (.fork (leaf 4309327) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805)))))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4260199))))) (.fork (.fork (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585))) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4325759))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4456839) (.fork (leaf 4424073) (leaf 4456841)))) (.fork (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4440517) (leaf 4407751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456903) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4424145))))) (.fork (.fork (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4538837) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4522457) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4506087))))) (.fork (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))))) (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))))) (.fork (.fork (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))))) (.fork (.fork (.fork (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))))) (.fork (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 112161460944936) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 112161729380396))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 136350985551916))) (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 112161863598126))) (.fork (leaf 117659421818926) (.fork (leaf 11677687854) (leaf 14698266670)))))) (.fork (.fork (.fork (.fork (leaf 11677818926) (leaf 131953073193006)) (.fork (leaf 11677884462) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 112162400469046)) (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179)))))) (.fork (.fork (.fork (.fork (leaf 1532011) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107724912) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561923440716))) (.fork (leaf 117661435084876) (.fork (leaf 13690953804) (leaf 14698512460))))) (.fork (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 117661971955796) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876)))))) (.fork (.fork (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044971) (leaf 16108052592)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))))) (.fork (.fork (.fork (leaf 38119047188) (.fork (leaf 38521847846) (leaf 39058980934))) (.fork (leaf 39193231434) (.fork (leaf 40133034092) (leaf 40267268206)))) (.fork (.fork (leaf 40535769206) (.fork (leaf 5210681) (leaf 5292669))) (.fork (leaf 5374599) (.fork (leaf 44834103871) (leaf 5554845)))))) (.fork (.fork (.fork (.fork (leaf 5636775) (.fork (leaf 5718705) (leaf 47653020231))) (.fork (leaf 5898951) (.fork (leaf 48458424905) (leaf 5980881)))) (.fork (.fork (leaf 5997267) (.fork (leaf 6062811) (leaf 6079197))) (.fork (leaf 6144741) (.fork (leaf 6161127) (leaf 6226671))))) (.fork (.fork (.fork (leaf 6243057) (.fork (leaf 6308601) (leaf 6324987))) (.fork (leaf 6390531) (.fork (leaf 6406917) (leaf 53156618839)))) (.fork (.fork (leaf 53290852951) (.fork (leaf 53962023513) (leaf 6587163))) (.fork (leaf 6669093) (.fork (leaf 6677085) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x55cd42c903ffcad60896b070f01c401cbc073003b103b180ed40edb076fa3b8c1d6cd60904f3858a29f64100114ac8b6a47ff95735ac12568e453b814f014f40a7b071b838e81ce60e76076583d380f5007ba07bb03de81ef60f7f43e081f080808080b05b7816e80aa40ef244f382b5812c73efa12268fff2b3122498144e0e32038d039b80e700ec707ad83d781ebe0f6243d903d980aa40a566ab495735195656090777a279cacde075044b114ee008ac53e345693ef1852b2258c14acd5692ae6a18a01956560929dc011581ea6d3e34569533787ff959741f940fb603f05627862fb5784ac9a8bd306370392c1c9c0e87074501db80f6007e202a902959ac120963a8550c5f6b1ba181018d60e53072b03a3c1d24077207e302959ab9a8cab0f7ca1a810cb40cd709f7958e513ce3bfeac1253e51dff562743a003b5c1f640fba2b182279c3be429590ef88963052b357350c500cab2b0494ee29f2458a00800891347ff957d8ac168873021d021d80e180e1f07198391c0e4c0728439501c79ac220a566ae6a32ac15ad4d6a14acd5cd4314032acac120ad6a81555cd42c953b785b5a3ffc1724071c039d03d3c1eee07be07bf01f011f0c0f870b141223414acd5cd4314032ac0b254ff212268fff045f024781c340e5f073781ce80e82074403a321d201cc6d5cd44f38164814acd5cd4314032ac0ad54dfa14ac8630459b031f81c8e074103b603d6c1f6607da07dd81f7812c655d244f38efa852b357350c500cab02c953f0852b23ffcab3688fe04b11313098584c482a1d130401ffe55bf2ad534ef074743ffcaad20e5f03b203b2c1dae076e076f01dc10ee40ee603ba21da17abc0eb742f40279c0a244b4a658982cbe9ddc3ffca9fc559f07e501d181efe0fb603f001158164c043079b348a929dd13134983150fa14acd56707ff955a4ab060fca07e5839480e8c0e8e076f81dc01ec40f6307bf81f001f6c0fb703f001f840fcc87584b14130a077f555e01ed40fcf07df01d280fc80f8a074b01dd01cb41628a87b55690659155ac95088764076f03b980ed0874c451302cc872b64a7e96950a5643b64c1182b802c7eab2c387c12c72d4614ac8fff2a7e2329c0ca80caa0655814b014b6052e052f130b09890543a2626154c91cbe0764076583b5c0ed8076e076f01dc10ee40ee603ba26d2c2fe086a446a5235390cb40cb7065f019a01a2c069003370336c72b60ad3075ba14480bd04b4a6a9a22cb87fa23b4e0e98d50398010fff2a7f154b9982c1f820ad4552669dd1313491524c1829de03e2aa1e43ffc1f940fcb03a303a381ec60f7f03e003ed81f6e07e65ef605fc169bc4c0b4352235291a9c865a065b832f81a2c069003370336caa104a5703ac22cb87fa23eae1ffe0596059983ead0eb0b0c262c5a2d888b26459451cf0fff25b007e18489a295918be8fff2a6822498144e05140515838c80e340e6e039c01d881d8e0f4e07a783d6c1ebc0f5f07b121ec81ecc54d143140115812c6056a0777b4ab413ce0f53699b94d890ea08a1a050f01e790f288c1b046994da18b2aa21e95083daa12268c5f47ff952d9166e059c072301d000ed40ed703dd01f601f6c87dc052b2258c983085b2434821a490cb40cba065981a501a0c056a9fa50a5644b183ffca94e8e1a072f81ce80e8c8e8f2626a18a00ad4073c4731a279e940c244d1ffe53fb2a4a2394c0ee40fca660ba7be50d4086a2432d032e819ae069202b5016d116ce8b462e490fff2a44225ac1c3c0710039803b181d940edb076fa3ad913cf4fb21ffe54392616150e8a9020f7f03f04b1b8200a2dada882897204b9839880ec80ecb03b601db81dbc0b8603ba2f5781d9cd47045694878852b218c11d6e89e702f401448969484d246c92364d0d948d9646ab01ab01ab60d5e03600382c1bfe0dbb06fd12d180e080c064603a316917d605f40617a3ae918fe89ef02fd0194498d4875e42770291c0aa44a8a03a622b4c165c11f20769a14e91466ff2296c048a929de03e280ad44c0d27f18781870fcb5185b523ffc0c50542942de02f4c1c960e4e074501db80f6007be07d981f810aa40ad39e29541742b50100116d48fff2a10214f01ef653fe1eff0fff279aa387c0e380726039421c49a55a09e7a6f50fff2a03221cc0e180e1f071981c701c8e072603942386d0ad4071e43892279ca55a4f28a66f040045b523ffca7e2853c07bd83dfd0ad44fac0938d3e487a953f085b5a3ffc0b900604039503b8c0f8407e207e5b4ede5af42b4e6e7d4fa90e200730076502b589fb83adaa76e8a76071d039d815a74e760ad53f8e0ad54eda12268c5f4515028ac1c64073803b103b1c1e9e0f5f07b3131311eac862807a9a29591dde856a136f34cdca6b289de04ef81d417de28a6f050d03c591e0c8bd203cf2f4810b2807ac430e09fd17a4a867a543ba785a4548e968569cf2985b5a17225af42b5a956c2b4e7e9d4de8a760896b072f83b2c1daf3f4ea7568a76039d03b281eef3f4ea74c8e1a0388038e80e493f4ea74288be0398039d80e853c0ea73a8e6f03d713f8c3bc54e65166c074127ee0efaa9ca01df01de40e63075b4fd3a9be14df90e80076a1419a1a410d24865a065d032cc0d280d06035102da97bda291e0557a156118ac8c5742ed02e7939053f35a5021cf21ce607ba9fb904004489a1018101c080f0439810e810ec049203860387c1c66071c072381c790e24cf28299bd35a8334033bc0d40048244f9a2818315410011226d35927f1a2038101e043a043b0d15a820c244d14ac8c5f428a028a814560516071901d881e9c07505f78a2f4815ae4f32299e81e517a144c012798916341e2c9bed04d3a227c14be84c625b289c6852b34b9ca5e4901704ef8ee587834244d14ac8c5f428894ad90a280a2a0515814581c64076207a7024680c64530442f00a4310de48de7695fa35581ab609df06c9036781b360e0e07832405c17d64d6f03ca34c20a61c0f56660d81eb116a40a9705b3b3064557c306c18ae86a0432d032cc0d293f461a0eb5fe465d8306d399c29590c60d2da03ca34b9c202e52f244ef827781e0c8f1645f586cfd820e0bf32854817e84884ff9a14ac8a5f536f233dd19f48c1b032d032e80d2806a2148f0c57852b2382d9e7a0d56078b2364813bc04d4452fa9b7912ee067c460d9d5984f794b5d97e2405e14acd2c9456b93cc84fe63b962798830191e2c9bed05f70227c14becb6509c90a5669628297d784b4afe14ac89df04ef03c191e2ca4eb820126de452b2297d19ee8cfa432d032e819660d06825904004489b3f8d101c080f021d021d80878048ca5590857a1510a56694a141dca51e08b2438b2277c13bc0e27471522fac14765285080b8ece9521886f246f3a778d1aac0d5b02990361c0d849bb65648291e4390adc90988438fe564807216621038fd6e480c1b290fa315d0cb441420d450e0e679ea356c1bcea4320800891347ff81020102408be045f8118008c20462048f0247c09200e6f03a083a1c0e88074643a402018122e4f2828f92215c68aa8511291ea178017a4290c43792379d1aac0d5b06bd01b0823e45254434821a49a498065a065d039a90d452dae16ce8b52073f32fb41cf6b724159424c2e90fc2da90d208692432d032e80d2806a403510315d18accb531e8c937101cf6cbef78335204148f1487d0cb406a42913a1a49197406a2062ba315996a606181e8c8d1880e6c8e7e4735223e89746cb8049070d9285b3b484556500b5204bb839ed1cfc8b2b427f0b6a462fa1a041a3c06900350016d118ae864202d2218300ae40b7f42a60556862fa2d9d0b68cdc1559402d48a2ba8e7b473f219080c880b2b25ae51f3862fa1a516e48065a073da33bc1a3c069005b3a16d116a405a4473f219080c880b2b04f98f5e0735547941cb6848043342334d19ac865a065d032f80d2806a403490351e77b41444a31c85e0148621bc91bcc8de746f5235580d580d5b0358035e81b2406dc036901b600d840d9b07070357c23e410170ed9146ac09a28a5668d6219680d2806a428de81cd113bc089f0459a331d0cc88cba065dd0708318346d1a2ba8640063fa294896b4853a44db09ab862ba31590c304b531e8c81cd91cfc852631a751a318bf0c5f4263143640e68898f039b346750cb40d1e034801a80998405b44a850c5785b52317d19e6069403520282d0c380c37030d039f916fe8c6f65f6839ed0a853f42a2140552286b02959a29414ad46c92364d0d948d5603560356c0d5406c0036601b440de40e0b037b0384c0dd00dfa080b91635a18cd17304d5d170a080303b0591e6cfe16d6863065ad031fd0c8005f4030022fcc172685ca28a99457418ae8c5646098a5a91756865a02a0a83f835021a850d44865a065b832e80d480d1f03490aca1362c100509148b6b5a2981750104cb44a024e21485469c2959a23c513d4379235581b2404d444bb943640e68cbdb04c78402e888544eca1b21cd208028b6b43182132094decf3d04c9020991b248d9343652405c17268a9206ab01ab01ab604c205f301b000dec0dbb06fd02ead0c0091f21a62017e85de414ea14ac86aa46afa35580d600d9206f50135112ee50d9039a2402c131e4bec073321cd91cd4851a147e2eb9027c4122916d686304435876c90d548d5746ad2357d1aac06ac06ad81ac01b2406dc06fb8362c0da406c206cd838381bd411f2080b94358a1b0d0d9039a342a4131e0992039b22e4d0b940be61a62077680c00b464029d22d9d13a40c7f4290816a016a4049c4257223d873f5431452b4134912ef432214aca91e42f101a516e48065a03300198819fc068103480151016cea053155d0a56686101cd113bc089f283b88b3852b22da916d686306854826ac1ccccb5a063fa19000be8060045f982e4d0b9404c107352146809f0cb5c4677a306c0cb435fe034a280485f5ccac862fa3ffca13886040635818d81ca60e56074903f181f9489e79fc70fff282f2178009a005922845238c80e34073807af83d891ecc0bd21486237a97afa06b01805875087ff8c84ca10a0728076fd03185e9141fd10e6071003920393a7eac10011226d06e421d021d809240e4b022c21989198e8664432d032e8197606a403510349a6e0d41a90e60074207454fd5a83323b8c1f7407e29fab506147d90a4317e9ab00c1bd54fe345e983b6e7eed414c1c7c0e7a282c83e5a82c4279de81c3d4c0e3c3d0347c903e3a7f1d41440b25412e144e0e33076301ea00f5c07b09fad04004489b40d9101c080f021d021d8092204920725811610cc48cc743322196819740cbb034a01a900d440d269ded0fff281783b7c1ec40f7f07db01f827eac279c9fd05020190993fc90ed407d81419a1a410d24865a065d032cc0d280d0698390913452b2317d0a280a2a028b01c680e70076207a703d6c1ecc4f331ebe81d410a221db24355235691aac0d5b06fb83838202e500545f593ff0783429590c008bee27fe83c1999580f1644ef4ff4852b2277c14be8cf7467da196819760cb303323bde844f8a1502724c84c9fda8e4e074501f8a7f1d3fad0e213f569faa87300771cfe385e983b6c1ebe0f7b07d94fd5a7ee23b180f5007b007b393f5a6274164a7ead3f351dac0f7607d983eec981c85929fa73c61148f4ebc9e30ced3948f0f7b5ad9c16880b6892dd5187040045b533dc514ee053c053d029ec1ef407c102020202c16de05ba2624a15489ee688fe0288829591956059227d613ebd0bc0290c42ab2ffa06e6e0f6f67258f7283db33e749f563dbe10ae5eda9eea0f726197adcdc19743fea466781a3851108b52159221870160c889e989713ff1ff52215c18becb6922be075c90d20865a068701a909ef84f8a09dd231bd9f0c8bef080bb3cf43c64317d18c43c1c45ab9744862fa4ee918de8bee05ab06cfc0acc8784444f022bd39ec317d9ef28c1668c10c5f4315215d10c984446165618ea2d95453e26580752a795a16309eb44f6327b513bd50c5076f214ac851126a4232ac989048a926a2cf5285e913d499890862802c70164038be8ed2679b0ecfa60b33c51164e058e02c803ab90fa8cf360f9d0592245483f389e840552277ab3bbc164c0b1b058f814441f5e87d2580e0c1406014bd0e9e7e97d067994b5da77ab3bbc7cbc382d1c1c8d5606ad836481ab40de794df051198e5371e1a6f4f308be827661eacd2f6e60549e143b029d8b1a6ba61442da4154808ad3c6a385b295e6a162b2a4533029ac14de0a73080ba78f81c1c870846ad81ac01ab40d866acf0a56678693c509e264ef54655cf05a68787c8852b33bbc9e1e8cab96bb4b5d43b34f03852b2317d18d44c17465593c199dde1f2a43903aca9e06a1c81d2f4f001ef68f1866e8432cd0cb8865e432d032e8197c069003500352c0d2c291e9b834c48245483f383b78075a630ab89a852b214449a884d5426ac9392914b44ed92624122a41f9c09de04ef83c991e268beb2349121e01f5e87d26657a2cae609418a00b244e68275c8f1849da4291e9d310a5644ef0277c1d76875c45f5932b0995e1db207692fd9c8200b74e45a902a5c0ae03d2a065d02b6c0ec0868e030e05829e30870b47912f2120bc0290c42f301bc91bcc8de7437a237a91aac06ac06ad835780d600d7a06c9036781b540e12036c01b081b3606d406af847c83b640a5644ef0277c9d1a4e9843ae33a5117d735be78c21c2d1e448f7b5e424100116d484b6025c03af91d9e8c1b96b9040045b5215c097da4b69062ba3159182606182739813d89cfa880702dc01d719afe3afa9cf0ce7903c7336ec3c54263cf17539d59b7628fc0f450798430e0f27949792f4808e009ee04ffa27f9890e04c0029806fb58a82d10e12268a5645b52317d181606060f7ca277813be06a0435121e491e24865a065d02fac19ae0d1a034902d9d0b68a88805ab81f59124eccaf45a30a4310fa08b2b601d0b6a66a9936f49c8685be260bb36c1db1c100116d4cdd5425b025bc097005b805bb131210eb8bbc343140215c9c2685e0148621bc91bce8d5606ad835e80d8411f2052b2317d9c360ebe428d0fe290cb406a425ae2306c182e0ecf66e0031bd97da0c5646198ed2a70c937d8767d2fb497a44dc0076921d810c38315a7ece4df60767a2b6c9c080ebe66e381d817af08b2b07692dd390c380cba03472888852b23ffc0a343f8a432d0f0890d228cb70675019e01a6e1db844f92305c2f84244d18becb690eb921a410d22865a065b8335c0d080d0e069f01a9019d40d37055b93769115c044215920249d16ae05664567a155018acbc21064b0c3e862fa3ffc136489af464385f0a6e2922a41e26cd6521ba41a79e44cc1c9e3092da43ae4a91e03482315d18ac865a9b7d1e0626e14c44a1ba3b63a5e912fb43d142cade5dd2d3062bc1a8169001a8a0c192fba17d64db69ad3374e465d01a8818accb5918af0b6a5db1a215c10bc4dac42df0f7b51966865a03501ef9a6c78ece8367e8bee21ba2100116d484b604b7025bc0b700b76075f336581d9ecd7f660d815501da48b5205b3a4441fd1415c03ae4c100034823aed0cb4089f96970b6a42f00a4310de48de746ab0356c1b240d9e06cd870b47bda85b826b783af996ce0c5f4767b306c1da4b74e5b9b832e80d0006a202a20315918ae855642c0030cc182e65fe097c349c451d8134509ac89cb3bc74c48245483f389ab685e01486304bc0fa4b00e459583ebd6ec4b74e537f3deda1ba0e9fde40c29591956052c052d814ba6a6cd42d780c29590b184d484655814b014b64c48245483f3836963ded8b090592245483f3a60ac2c7e609c329c14cc0a6b05398405d3c7c0e0b470721c211aac0d5b0358036481ab40de706c3076c8521827db2538129bc70d409a7426a2131812ee27d90dd886fb49a4a858c60af3ada42002295916d4c37444b7812e00b700ebe43b023aed0eb88a47028d0297d7f14867c432d032dc19d60cea208409c6852b22da918be8b7705bd017a817ac0bd702f61305919560592077da279c990a4c9f44ef0277c0f208f0f45f5932c50a224ced480ba382d1c1c8d5606ad836481ab40de70ed90a430c18c244d0914b48503ea332bd0bc0290c43792379d1bd48d5606ad81ac01af406c206af876c8983607ce665e133090cb40cd706870344c3aba181e0493a24e8168c049c42da223d80a50069154692778d196e08cb051d8345c0f348c1b15d70681034801a800ab085b442b90c578489af7b5115e0cb3432e331b10cb40cba05ab81a4019b4ef821d5c843071354cac0ed91306e080418c10d548d5a46ab0356c1bee0e0e0300217e817e60c7f5221014812264244d775488571ef6a10c019668cb6432e23ab90cb40cb7065d014440ce806900687833680b68b4850eae81f51124eb9d405a303c3d98361f3a0ad8350b15952299814d60a6f05398405d3c7c3c23070721c211d5cb89a46ad81ac010ae0d5a06c3386a85e9021bc3946300e25f4271ea5b6c2d9d20d661c208028b6b4318322a512e4097304bb01d900ed80ede077301d851d7e8eb744f3817a009a48d9246c9a35580d580daf0705836ac989e0c7f4527aedd851f28e9a4548f6ba454874a87ffcc2f820021088477d22a43e243ffc12d60edf64548ee7a61122f4a5d2429590a220b2b260d8720438f416c80713aa43013be213f4a56a9f6c94de08b253ec81c591c54bba41c5f0ec707b1322a47b5410051ffe081f25af8e5287ff83e7d16644c0b65b22bc7547ed2f49978a8a730299029a83bc6a432523cf21216564c125e4340610d2148a91f7d48a91f9d48a91f8f0b1f182ba1f49601ca432950c3efe0ed80fb764548fbfa4548279c3c0d29e252fd2fb11b2486ca46ab0356c0d540e0b06fd0f42883ec12fa5c1c100516d68fff04b9025cc0ec80ede03b823b98170c0ed343ba2f5781d6e851296910e0e48fdbd0a8f0b0c5f860b296a8595c88985b5a1351134e84c138f74be3453989df04f069c303075191a0c4ea1b851b8e8d5606af01aa81afd1216080286f246f5235580d600d9206af8269d7af8135208e04bcd148612f1516572e760914863043792379d972a8d5606ad830acf084100509148b5f0f0312dc1320a0d9246c9a1b291b2c8d5603560356c1abc06aa0360036981c160dab06dd837787a1411f21e9aa166908e0090b423d023dc09388826428f01301e89c1661ebc41005134e84d465cb2264c0980400a7aae4b9646c9236591aac0d5e06bf48b49ebb0b6b8200a12290de48de746f5235581ab606b006bd036a80d840d5f0485a11e811ee049c441321300f0cca5b809a8bd0a81b90401424527818320a090b446d8237896e08d9246ab01aa80d800826424e2264c149c9c9a16d694ad5eba04d48e502237de6b4315968c4315e0d40bc870d450c1b13909d7293c30cf787ff81f99144c192e94f148a90fc948a91cb548a91f9f48a91f2f09f25d720c5785292744860d0305c16d48c5f461b030cd3a0c2da9969e317e1ffe4b4d0e510c37030d3d15a454872c9e868c56867589c7831412c6a5a0d2a1495521da20c608dfa0707030194fac301e964e840145b5a18c19508897204b982e2c9620857e075ba13491b2486ca46cb235581ab60d5e03800382c1bf407041e98830190c5c8c9e189f0a566542225ac1c3e0e5f076383b2c1dae076e03b901da112c60ad690f10a56456912c18961e89632454a1d310b220b1e03b432a14769c295912c648a9470f8397c0ee4074c6555010c1c46d2be014acca86452b225ac1c3e0e5f076383b2c1dae076e03b903b4d12c71a4a08028b6b654292a249508841204b5825c812e604ba070f81c441cbe0ec7076583b5c0edc0772020602e1817160768655502c7c09148a56431823add09a48d9246c9a1b291b2c8d5603560356c1abc06c006e5037cc1c160d9f06df037381bfe0d7206dd81ba01bf4070408f90152818bc862e4e2d030bd0c400c8e0645819180a7484de030023ae917ec89d30294012719560885704b18277deb34122916be3cb244a30738411742b6a15ae3b3a14ac874c44b10164495148bcf02cb129ed0c608d9246c9a1b291b2c8d5603560356c1abc0e0b06ff837e80e080c5e4e2d03afd185e8c8b0603a2b487bd834de13c2ca598569ca588200a29590820096391534a830b1448a98200a2dad12e40973253ea17a075bd29e872b604d21d6f0d9264440d9687ff922a40e500746076f83dfc0f804a6e94d509e394d704f058954a6707ff82c983ac460c04d3c3ffc94c20758451303bf9601c4a621c991937a4c50b6ba52aa2b4d859c3ffc1f3eca5303ac216440861295a11a6241e7bd840c37afb0ad369d105520569bd7d87ff82898919e4a3e4299029a823e4aedc0ef181b010d848d5606ad836481ab44a402520a76c877f43ffe46842dad1fff262e14ac8fff058f926781f56c9ff2500a14b81dfc89df04ef01e210f22ca2c42f002b587bd83ded6ec50fff25050402d1224848846c923659119608e7247c835581abc48c70355035dc0da20700070581c101e94a7a50317276ad23da0f37430c0304c941c8cba056b432f8338019c819e40cf691e90d7a46bf235fd1aac0d5e035801bc81b2c0e0a8b2f496542f04988842b812290c608fff077f276c910cc086b03552355d1ab48d5f456b035580d580d5b03580f7b07fd0432f46bb035e81b6606dc038101af01b6e07010707037a8197406700339033c819ec068c0347034ac1a6635b342f0018b93b56bd2f13d28186018260f4a479bb26bc9386090e423f21250380e8a3306470148913ee89ae934d048a431823ffc11cc849404a3814e9148c0c9f02952313d09c205d605e325f050a84054e02bb2263815fe141a080088cb046b02439102688e702a702ab915c62c1e08008b6a47ff82e68178c897a454d8106055743ffc931e8efe45b5a76c90d548d5a46afa35581ab606b00381038381bd4498a24a30b6b47ff8e4c191560efe45e502f385c9c2dad1ffe0efe45e502f38163e0b9343792379d1bd4c8ab06ab0356c0d600fab46bd01b081abe04885e9a8239c1e948ad305b52ffa0865e8cba0347034ac152e496742ab230e943942d48152e16121ffe393007d5a2c6892ae8d7a46bf235fd1aac0d5e035801bc81b2c0e0a91a1091242442232c11ce056a1ef60ffa0865e8cba065f819c00ce40cf2067b01a381a5604004200a122916d4863047ff904bd7bda0efe647c9231c1e94c8fb46ab01aa81aee06c00368836d80e000e0b248a020990840085304798204d134e849c454301b291b2c8947046d82ab91ab60d5e079ba2a6c1b76070405bfa14e90c5c9dab48f683078193e0618247a213842954100108028b6a47ff8209c11bc083b0409a3cdd09a89c3702a703659155c97c146af02ec8175e0704042522c1d0c5c9dab444d02b8a47a436480e05165e080286f24a762355810a6d1a20802848a431823ffc0f22ac4a46c9a1b290d580d5b06ff836ec91b40826423f2209c380e852804ab028cc191c1e4444fba30bd135c05ca12f504014210010a010a609da4523029480a0c8c4f42eb098ea2cb8efe84ed814e091620fff07d5a2c680ad43dec916548c046bd235fd1aac06b0070583829e97c2dad0910c8b446ab036480e04062e4ed5a3118141e0b9342ea09a6835501b01e9acf7b6095c2b4c915c0b1f729908571c982178209841bc9313048ee08028b6b4659117b914ec053e053f029fc0a80071c071d81ce81cee0eca07a783d481eee07bc03df03df81f0c0f87040d020780b840b8a02b51223113ce3bce8d1ac88442f40ef38e4b048a86ab035781c1607046fad0f6e456b815b08d240f73643c01ee11654487a22e50ea6847f0289a43bc2c7e05842959241e469823562215c8d5c46fa64181212c8fc4870247032381d0e088e0a46ab01ab01ab60d5e035801b001b4c0daf06ed8382c1c2c06c4036d0384c1b760d6a06bf8b47110e48a3302980b5405d4807a064032f3958fd089de235a8f1a82d0920d917d6060063980df591c168d5606b3021c98f368d2a4695a32dc19740d0f06a9033681a160d4b055bc81b852b23c298f0689df066ba4355def4295919668cb6432e21968196e0cba033101a401a1e0d52066d0342c1a960ab7240c82d9990360f0a44ef8a10e258429598f1c317e18be863042d402d5818de864024060df5918fe87024310035581bb62c4a0e0c8708435601ac00ddc0d868f3b479b23f121c091c0c8e074705235580d580d5b035801b001b4c0daf06ed8382c1c2c06c4036d0384c1b760d7f168e228cc0a602d50175201e818fd08beb23980600852b23c2913be3bde578b2a388cac429590c5cbd2c1beb218600c400c4703cb2382d0e0c870843d0235580d5806b006c3836cc0db80dd606ff01bb80df40d8623e203c2913be051a1def2bbb5148d197609148beb030022fb817ec84e123d9a335d0cb4069005b3216a0162688f6048501271147e9ac214acc79d05b321a411a4c865a065d8199819c40cf30342034380cc80ab70565b035d159e854c054d0295c113c098e2b1d0913633c048a852b2317d0b4205b023ad2196819ae0684068701a900d500ab723c1a2fac0c008bee239811b100c5c8c6f430c0311c4e868a4a0f41048a452b23c2913be40d74332232ec19f647654381238191c0e8d5603560356c0d800ddb0705838580d8806da06eb8384c1b762d1c457b215e9128e2d50030885228489a29590c5cbd2c062381e590f40851a0cac2297d168e72ce14ac866206779193514ac8beb22fe818010f2c8bee2398018b96facc72b430c01880188e070646a521a991a9c87a04356032dc19760cbe037d0338c1a1e0686066d82fd9156e40d7427082b2d159e8a5702a602a68113c098e8df90702635a835581bb60df38bdf04004489a295916d48c5f4317231796fac861806238304c1c1687a046ab036480dcc0dd602b122bd910fe08cb022d2116114ae0a5a044f0226c13ee881344bb812f009a48b7f4263015308df88cb7033603428124e8ab705a382b2d18de8d1253a1a32ec6a9c33380cf4563a14acbc611e449069c79548f0a452b8296813bc0beb22fe83c690c00879645f711ad40c5c8c5e5beb2186018260e0b4383235580d580dd6037711b590cb4069005b3a16d10b5005a10589a242857b42da91ffe0cd70342034380d48383f5a33a2adc0d228cb7033c034dc1a9e46c063620322917362f8a1226977d05a387b74567c2da9155c855842ec07a0980a60b9a0645227dd0b4208cb15ed070247032381d1aac06ac06ad81b01a42429590a5d1612091491fa1beb21c091c0c8e074705235580d580d5b035801b000d880e1306dd835fc5a38891242442251c9bfc14c814d411f2576e03619397cdf5a1636432f465d019707bdb191a1de685e80289118698d08858c230502cc8815e1ee28c52045623229192d0afc465c458f81ee1241e29754603a83a233a416a016ae0b134b18092787b72d25d0be806141a47235580d8c0d9206d981b701bac0dfe03810262c0c5cb7d642692311c0e0c86ac03640266d09d03d470a7546545ef603db90f70c1a7090783c2917d6301e7d5807b849078301d14aca82e107403c2913beef7a1ee68b1b2197a32e80cb83eac846b08571ef6a32cd0cb8865a065d01a4019b40d4b0bf8118e01ee68b1b6e9d057e0e1322c7c0f7091fa09078a5d56fac8c074381238191aac06ac1a472375ce80418c10a640a6a08f92bb700d808d864317231791aac06b006fb81c20180ea7b9180d0ea6630a0f5cc7afa8b260e16c0c382c6118288c16c5fe059783dcd0f70b4de13c2a7f8a061b72b8659a19717bd8065a065d01ee10d200cda06a582ca82fe028671ee705967ae70614051d811c00af88dd646eba37691aac06ac0358036981b740e0606d72db58e260bf685b5a18c18b3085c605e982f6817b60c7b031f01c981c9e0744074583b6c1ebe0f7b07d903f180b820b870639018e88bac85120efd45d442f4077ea2e4a16308b980eaf459902cb81f3cc10d1f55056a02a9010c1ebed16a81d5e9ac30300237dd0df88dfa46ab01ab01ab606aa06ff81b281b8c0e07062f316d110ae056a1ebea5f403bf516c0164c0430056b389a87c922b5c30d8055a4617a9f2c3bf516783586060046fba37e91aac0d5b035501b000e0006be0703bd398d61818011bee8d560355076c83bf4154a2bbc13517c3e269e35109e16119e120a08008422047f82bf81026882a15d50d924e1834bd820022d8d306888ea04a9212090842c2d214ac852c052d85fc136962eed06a72603206bc34591a2e865a065b81a45c1fc10050914863060b710e910b184408220a11509118c08c70465024c812660e93040b810381254073e458d82c981cfe872e45130f3a4883818ae44872115814d43ceb0439217a05de2aab413ba21c091c0c8e0746ab01ab01ab60ddb06eb8384c0dd0301d5688831fd26100600455d02aec57b514fe29ec2dad39e818c2164cf5a2164c1d4a091486306256a24dc144e0a2e05178146014640e33071b03b180f5007ae03d803d9c0f68092f063b83d5d16360b2607ad21d4589d28857055582a9c15540a5645b522dad18be84561ef6a1de119668cb6432e219790bd0065a065b832e8197c29960c47063dd7ab00d2e06978352c0d2c0f3e627506e6517dc44d54379237991aac06ac06c901c080df414ad426a276ad0c5c84c605dd025dc1826061805db06f3016fe8f0742e82146817be1b4b45250c6fa26f8a56852b21de10bd03d90056b0a658311c18f74ed91136113be3e814783a364937bc0d56037912268dcca2fb889940b6b49132f9255396870446ad817001abc0df606cb0b1285fb4100116d686f246f3235580d5806c606c901c080df414ad426a276ad17740c260de60262d1e0e88272258219681966068406870204d156ea0b20cc428904221045a85b5a18c189388c0f0304018f01cae0c5b458d82c980e048fae4759a3558387c86aa0ed907808245218c188948b3602cf02cf8167e0e47072503b581eb60f7607d983eec1f368b1b059303e9d0eac8ad322400efa851d811c04ff4100512248488446f811f0413429590bd03d6107a3aa6583b64446509133115d0e089bde1ef6a35781e1c8cb3432e2365813be065a065d09f6c58940cf706a583ccd1e3e97f0789104014379237991aac06ac06c9037580ddc04d44a56b1160104c842a394529a908030a56491321c1137bc0d5e07872365813be27db162503ccd1e3e851a7af54431221f83bfc0e240eef077d83bd9164c0e9a60b9a215deb2417a07da03076620a85b6055728ad2058d82c981c360eab075703aa90ea0c2520802848a443d021ec087c071a0392039381cac092e03902389916360b2602f401c890e1c9ad2572302b5810aeba7e1c168e0e46ab0356c0e040de7171cbd3385930eb2845f038681cde074103a4039ed16360b26073f2396d144c2e2b1cc709db029c0298c0a68053602790279c13c404f4073183bfc87aa077c058d82c981df40eef039901e000e240a56477903bec0ef00e26075b03bd91dd48eeb477ba3a6915ac19135e99af3a410ae07025ead8cc285b708d5603bb219911b4c051a065d813d819f63d5807772291c52fc2f2c321e0b1b059303be80ef80780071302b585c7286f246f321bd11aac06ac06af01b181b5406d8036a01c480ef043a7074d23bbc1dec8a564a82ad37c7ac604f6077903bec1d6c0eea4775a3bdd0eecb30a16dc2ba980a3406644777232ec148e6d3210ae0ef64b640e9aa18e2215c872c8538029b0279c0f000efa03bc038980e640ef64218105c474d418c1871c863c03e8a1e010bd0051202184252a1c2a22f81cde0741073da398d0bd00512178db455a1be10dcd166c0e47076b03d6c1eec0fb307ddc3758513838cc1d8c07a803d701ec01ece0ad30e16bdeda1b2a17a05c7299124c87838981bce8d5b0361010c07ad00e9a4599047c8a82d0d4c86bc851221aea1c301cec074286af077c86a9051221ab2bc6c1ede0e3f07cd02b5a19e50d5115a6fd360ad50d321cac0e9203e823bfd0a2432ad02180eb2a19190d1110e6070c071fa1c490a2432ad68ad434242183d68a19e03bbc1df60732077b2bc6e19450cad11fc432e219b0bc6c0e410cd682e81cfa76d632ad1dbc01f380f98b0af7bdb0d4b7fd7071a039c0cab47ab4d150865084301d5d040042180217810b40e97385d040045b5229dc0a780e3707a703de9fe550c2d1c6e0e3a0739839d80f500f7603e081f081ede8ef242f40144813ce32ad056b0e04c3a94100112268c5f6161222f8117e046002308247c09200e1a073781d041d0e0e8f03a40245c1cf68e6342f40144813ce0ad619568396d0902866846692334d0cb40cb7065d01a901a3e06920bf8016d116cec2c305a9039f91654120f0c6f0f4cd31482ab9564481c091c0c8e074382235580d580d5b06af036981bb60e0b070b036ac0dec0e1306dd81ba01b2c073c5a59816911cd48642032228879595073c85b52317d855e86040635818d81cac0e9207b383eec16dc07d0477fa17a00a2409e7056b0cab408accb9e85404299451381c680e700f5b07b303d591dde85e802890279c15ac32ad1ebe875083860391c0e54071242890279c15acfc0e08ac0ad61ebe8e5807ad041a4214301d511dec8ecf03e703e680e7c072007ab81f4432243b78211a87cc852b309600f000efb03bc038980e64077c075b03a691664425e45e38b8e50de48de646f3a1bd11bd496c846ab01ab01ab60d5e0358035e81b0e06dc06eb038480d9006d2070b81b081b360e0e03750357c23e42da984b50a56611a83bdd5c4e0eeb44ef3c1882f4109488488872403a101eba0bac2dad0c608c0f0304031e81cae0e930759a3169166407024c5ba35580d5476ca0802848a611a1084d10f4087b021f012680e200e4e049701c3916642ea703912a0ba0f9410050914863044630231c11940932039803a280e5c8b32073d3069c1ccea82e20f902fac1cfe91e309078489979d20600438123819121c8d560356029a81bb60e0b07098b445e6d5083c841a87b019568eae87630edac74bd07a98406420919568ea785af81d4516641db2555ca76b43555069c83ea87514783a2cc83b648beb03552357d1aac06b006fb81c081bd4484e655a282e19862295961a28b5202960296c0a5c34d70da5c0d7852b3075516640b2a075523a9d83be0e9b44ef905ed6614e9fe14ac9b3f45f70a0b861a28b52054b814b869ae1cb281af2ab960e6107400f542ab51d4f417820e68aad60d45069c783c122916d686304379237991bd48d56035601ac01b240702037d0357c295a862e5e9601778834cc1ab4517028bc0a300a320497831dc1e5487515f4086e6517ecbc610805905ec783c478d601c0beb074daf1860bdc1ea85620478e0c608b36072503a181dac0fb303ef031d81f368efa43ab217a077788b3205af8f184830a9db243552357d1aac06b006e7837dc0e040dea056d2483082f6060045f58f0e85b5a2d7c82ee0ada60bd83c39367e9bde20bc26f4c3174295913be330a79031ba0367f0dcf54df86e89956bf4d85993e61955aa5b2171cc2cc8357095055c730b6b4318305210c080c0f0304018f018f4072a072b81d201d260ee307b301f081f7407e2058f9056915a6fda20f0085e802890316915ac070247052f5f41aac06b00759a1aa80d800d7f0ed9047c85de03de31f5d412a42f0017a01dde0eff0731c13f865d01a900d24aca20e240efb052b304cd0a5c077c058f83bc81d6c4134056b3c5f856b3f68877901df01d6c0b1f056b0f7b07fd03ded6c7f0ad672b5411b44ed8279c163e0eef073183bfc0e24077c077d82b587bd80eb607790f7b5cad4fd290b1840d6459b0391c0e820ed607ad83dd81f660fbb208522cb81f4e8ad31ef60f7b5ef1c1d5915a6fc02115c26be0d8086c246ab0356c1b240d5a06f398318805b037120168d9246c9a1b291aac06ac06ad81b001b940e0b03620367c1b7c0dce06dd81ba081d811f281cd063045af8148018fe85fa0d9f8ada8245218c116be053a4529014a018fe849c45f50b5fc56d436490d948d5606ad81bc8c1c4f36c20042b5881988a270719839bc1d8c07a803d701ec01ecf02c2818488be038601cc00e700e7603a103a281d2502c268f4100281728873070d01c400e340e3a0392039381cad02c2815c0712077d81df01de40e63075b03bfc1dde3dec1ef6beac8489a317d0a243f725dbc1026516740e4603a001da80f74283347d321a410d24865a065d032cc1a340d061ef6bd8085b52317d80ea8b7b06058181818d40636072983a3c16e60c6603eb2244d1ffe0b52054b8a2211a348d1b434721968196e0cba0348019b01a140688069d82d8d156e0b460a07a1599124e84500bf10b6a462fafe0880be85bc05bd02f5817ae0e4b05b901f5116a40a970565a343d0d108cb7065d032d87bda5f060cb40cb37bdb0913462faffe90a280516071901d881e9c091a0319018d0809c1eb216d48fff05cb02dfd3aac2f1a16a40a97052b23ffc1ea6c016201821a051a0c865a065d032cc0d080d0e034e0331c0d240ab70565a2d9d0acc8bee02970227c77bc05f8478321758367e9c713b650400452b22ab9155e854205431006c1026889b2011060bd11668661429734e783312331d0cb40cba034203438156ef67a16d4865e4e59232f8175cb7ae14ac8b6a47ff8215c7bda8cb3465b219713964865a065b832e817dc06740348034d81a1e0d0b0d9f82d9d156e0f06429701599115c09b344d7a17382f84100112268a565ff6a10e810ec043c0390aac910a580a5b02970bbb44594f7b07faaff962fe0dd3a0800bfe116d506814e0793ff8e6c255f820022da979123fdf453b814f055742da97d588b76076922a5c16a417c15a6b832e80d24ff4610ae3fd003db01d99ef6cf91452b4100116d4885e1fe0229dc0a780b6f02dd3fc6852b273f5ba943ffc7912055645e321a61790e34ce08008a5645b523ffc7bda84b604b7816e016ec0ed2454b82d48505c3fa2432d019800ce80690069b0f07516c6865406550296c0a5c0b460c1a217c0113c04d838490c5f47ff81a101a1c069c03520f089156e17f00348aac9115968cb70457822b8113e0bee02fc233a81a6e1b3f063101d710be026ca18be8fff033a033bc1a6c1db844f9219042f8410011226846002310247c1d0e0e7e454b82d48160c8d1a468da1968196e069006a52b4d9fa68fd947eb6b4561a2a810c00ea40e97075701d407bd8f7b61a269c2b0d150b6a462fa2dec0b7c0636072983a3c16dc0b731f928eb29faa81d481d2e0e1b072d83ab9f5d410011226bf4e445f81180123e0e877dd134786ef50e4603a001f71f9ecfced166c0e46039201d000e8407ae03ee02c7c15a6077c42890fb401d56b45e7027056a05b52317d7e408b7b02df018d81ca60e56074783a481ece0fbb05b702dcc163e3f270759228987da03bfe11fc0eff42180fc8956541f2a14ac8fff69db3ee1447f016447e003f194731a1449f86cfc380e240efb1c09a3bbc7bd80400442f8216c1d6c0ef2102705127e193eef02002fbdd0e180730039c039d81d143dec1a3d3d7d8489a12441c66ae5608008e4703a083b581eb60f7607d98e2297bd8d1ea7dde09135f78212441c663456572b345471210430702704004489a22fc08c0091f07438d154090286684669a1968197406a403492b4d9f6ca22f81c340e6f03a08396d144c3ed01cc73d681efaafb54163efb3e10e6070c07198391c1c36aec87c753e601f592fadc7d863ec61f6023b581eb60f767bc90710038d038e9ef241cc00e700e767bc93eb91f5dabb21144e07a87bc9075203a83de487630bb2074bc39381d1407b007d98bb207574f9387cc23e541f51a3dd81f66f79208008a5654170f22478c23de31ede214b87b845fc27d408e4e03d83e558200a122914acbe101f43221e810f6043e024d01c397930282e1e448f1847bc63dbc432a032a80a580a5b029709b844faa0e2b438a2723ce49c12290c60be6c4517028c9f3e4295913be09de0783a402c78bca0b879123c6103d5229597bc63dbc432a032a80a580a5b029709f5408b48f07443fbc0d852b2f8e8505c3c891e308f78c7b788eaa42970f03d7b2cc1ba7cb8122a091488571f270f969126409337c6f3e541f29239380f600fb31f1d0eae838d03d6df284f7b07c20f7b6144e3e3a0ea10710039803b181dac3e3a1d2f06ca0703852b57c3e13523ae49c26432a035290d4c8cb7065d8343c1a360d3a03433e1e9e4c052b57c5813520e5c98ae5e4c035e91afe94ad426a235580d6006f207053e1f8200af2687c3e87024705235580d6006aa0360035fc23e409125ebb848895fb8b6b8489a2da91ffe0a9705a902d8d156e18344a07a1599094c045002c222ecc2fc4100116d48a77029e029e814f60e3a073b01ea01eec080b02dd01d4929e8bb780bf823dc90d488d4a4a1b21968196e05320535034581a362edc28393dea458f81c481de40eef077d8f7b01d6c2f300801065c541f371e858f83bc81df60712077783ad87b9a8400452b22da978c23c89141702a5c16a40aae4557a1508150c0b7f45d7072c81026889b0459a15a10a5c0d0e48881d7282002295978c23c8914170f6f10a580a5b029705fc1369608b346a72226c197c0813466da84382002244d16d4b71e0eb92f17d0d208691434921968196e0cba066b81a101a1c0d13068b82adc303c3d9e45530153015340b7f4409a2e5c50ea0576422c211a8f6ec100116d48aae4be0a2a18175c0813444d908883552503838e2bd4046ab030fcb4b4f6301d54870e03a8b46b84b5021b8091486304d69228b8145e0e3607ad214e9323428921b770b52054b8c410be0c2c99c97c13000990209a148e1b4b751b16c87977085329c504d444d3a1305a7b418c1156486e146e32371d1aac0d5b06af0382c1bf407044f7b0a2602890e9a85690cc29e6c42b5975ac11c00c281406188e08fa145f858a87ff81dc119641dd20c2804707a050ad7500f0c477a910401424521bc91bce8dea46ab0356c0d600d7a03610357c09108912446d82378a7b4f4c1753418c118bc8c8e0291230bd08dc1bf915ed06304355235691aac0d5b06fb83838e4cc47c838943d350627862e82452286cf094489939e0df5a347018c23b7218ba0a1c062e53cb0c5e830a0144062f428680a4c098f08228d089e914c2850c3826e44fe910451a1e94ad94b705f404eee0c064603a2f9c17d4f05e16d48c5f4619830d818de860a16ff053a43182140513f68c2b137c89ee862fa16d12a202d9e202e8e0b4707235581ab60d9206f3a7db87ff8f938200a24391224847c1e7ca35581acc0daa147408728200a1aa81b4c0826441b0baed1b568dae435601ac01c0c0dda062da16202be4359979cef0561af4aecf46ab01bc971cc10010d288d2b434b2196819740cbe0331033680cbc39931167130818ff056a54ab0ad21d3fbcab8200a2dad796404d444d3a571c798c8d5603550363c589427d904132266d107c0bbe15670d7a06eb0377c122491f244b3812c80d84a96c46ad8374cc4b411c0796427db4355235691aac0d5b06bd01b09e56436491b2c8d5606af01b001afc11f212253ca947653c7f9e538f091e5241d9915ae056c78fd05521c978e5807918075a474d23a9d196405e802b63c8186f3a5b18c8d436490d948d9646ab0356c1abc06f20705837e80e0811ed0ed506009e3d215b078fcf1fe0d028d06432d032e80d24f08a3c380aaf454d3a848b70877a9e02477a9dc1c25ac72c00eb65d6d3b9c9cb001d9816d48ece03bd2f11c0a223c5c1357af1881f2ebb8f5dbc01f196e9cb752465d01a410cb40684055b82a5c690a8bae2f83291e434a270ac695c4ffc6e3c37246b6705e014862dd880de48de746f521f191aac0d5b0358035e80d840d5f08f9076c838948b2b07c5a4ffc6e3cd8fe148ea38216be0a6f0539032c8202e8bfe0705a38391aac0d5b06c90373c1ab40de7056d276c01f2e8a5643b301de9699498310a56a9f6c58940f0b53ec83cb91e36851a03d0a291c52ca8a5f5404291e8b70bbb88537a7428569b83f862fa315d18ac8c1638c5056a3ae505a2060b05cf02d9418305bfc15a977ac18c10bf49d6a1acc8d6a46ab035780de40704244d0e9b4759330a85f5826fd1b3c8d9f46ab01ab00d5406f206c998319dfda38d81ce4076407a903d9c0f683bdd1de607789dfaa2b5c77e83b8343b903e19df1cefcd0c08ee0e77e287727707040145b5aef950a7c07bc07c30a0b84da4bbde043f83c2917d69be20aa43b83472b03a4877983bfe0b688b46124f3b1708013bcd07aba1001505c26d243d5222cd10fe089b044f0204d3844044102da23c1d0b4283ba776e75be77543bb11de0229bc76f4bbc21de18eee11eceed8e1d8ced8e1dac0fbb77713bba1dd923b581f76ee0e1f368b3255730ec607b3bb839d5bbadb8331219910cb40cbb06931ffb9dd43bb083e0b95485b52ee890b7c3b631dc6883e875942da90b78e9f616d4bba545bdbada9caa3ada828d0291d6db4100116d4bb83425b025bc77363b6376ef3b3303b321d7115ae28071078237dd1bf48d5606ad81bc80d949bbe1f2eb2ad1f170b6a462faee0d1816060607e72bc680faca88845a9114282002a0b84da488b3444d822781026ac3642203645828901445a2042cb98094100116d484b604b783b88100e0b760773ae4bc0a2405e81db50e9799568ecf9417011697666201443492bc681974d1f208008a5645b5218a0195627270b708e9fc763a84b604b7812e01dc408071c9783a5d0a22076654170116910fe3b3444d702fac76880ebe425f028ec767484e0547f290c8489a116940288691465b819840cf00886503d824f827c412f81476244c46ab01aa80d80957e0eb88913541709b49116684420f6ea244d18be8cd7466dad35d0cb40cbe04a7819d00d200d4e02da22d5818de9888064304d882002eadc75b6bb1507892eb781166af0c08b50b6a462faec1875f285e0139421561198e8cba03510ec2118140c0b18a70b6a53620b7f85b52144414340a1e107d03a7d1d3c8eb2148f02dfd5214a728490d86a285b52317d75b68c0a060581818181c3ade0459a1169113604004409a20b80880082b020b0eb884d5684fa4315219e1196e1a860aeca89a068b27181cd14331d197406a23df33a9b16d50ca70537832c8202ea7270b708382d1c1c8d5606ad836481ab40de714860e9fc758698314ed90d10141f40eb2074b8a479357c2da9755e8b7305bb0eadc68809db21625013514fb614ad53ecba9585b5217844e508aaf4663a1768197406a218ad0b6a5d54276c86880a0fa075903a5dd4dc100116d4ac4a026a29f6c295a8977026309f6437623a955d462202816fea91e139421561198e8b9e4dc10a5643d323ced1dce0f1347932291c0a342db65dc30a565d4221d711d768760475f2291c0a34e5da08008b6a4409a2dfd523ca0ee0d289de81a570b6a462fa3ffc16ee0b7a05e9817a817ac0bd702f6039381d14076e03d801ef81f6607e043f1016d816e4392f1cb003ab91df685111cdf0e951202e8e0b4707235581ab60d9206ad0379c3b64290c0c188b1281e1eb9690f2104004489ae7a87410866246632331d0cc8865a065b832e819760cb3066b8343819d40d060351034981026882703e42757914ac893a1cea03c3d735486280655816d116ce8b4602d401f39745285e0148622abd601c8b2b03ea2160062b493ad13de348503ea22cac5e42b00e0ed9221980d548d5746ad2a5b952d88d5603560356c096408f606b5836cc0db806e606eb037dc1bfc0d6f06c58372c1c1c04ae42ae0bd344554244d14ac8fff0459a116973e88916022001108127e1c22161b2805116c6865a065581a040d300bc602b20aaf8489a7b7514ac8cd7466d219681974065c1cc9232ad414c100114ac84021cf0a32ac3a048cc7465d02a68be0c9c9c2dc239cf0787ae7410cb40cd706870e74d198c8cb706750e6b930e4295a1226845a5cbd972583311d0284d70e72119ae865a033101a404028116a3a0486624663219910cb40cb7065d8343819fe0d2673630a4605330e62c734086624663a19910cb40cba065d8335c19f60d26735b05b45cd722d1944a47578489c2959734c8cab07e3a5f050bd02f1a505f0913452b216d151800913506189278489a29591166845a5cca2335d0cb406901cc9232ac0b68893f5053040054219d03820023ffc0d02069805e301561502279be14ac8fff0659a19713bd4865a065d032ac0cc40681034801a6019b408b3422d22f1941c410011166845a422601104409c295914bea801467ba33ed0cfc865a065d832f819ae0664069385fdc5b3c295950a62ee14331233190cb40cb71384a33a8c3943ffc13b6395a43f02279c77dc279c75bce53113ce09e2027901df01ddee54208008b6a453b814f145f43ad81dd48eeb54172db887ff83b7c1ec40f7f07db03bf909e009e303c8a1e2150a62ee1598501989198c8664432d032dc19760cd7068f834980b688b674f7a8a545c98c5b60ed945c8d785c2cb978f43ffc11fc389a07e5839481d1c0edf03b803d881ec60f7f03e003ed81f6e07e003f08e0340fccaa555c8d2279877f43ffc1dfc8b6b47ff8144871a285e005e702f2869d00b9347cfa1bc91bcc8de7437a237a91aac06ac06ad835780d6006b806d501b701bac0702070901ac81b6e06c2070701b501abe1e41147e877f46a0404014245218c11ffe376207d5a2ca871a80f37430a0316d188e062004f7031fd147c292b429d213f910762cb4029522678104c8f9344ab8256810aca7e850b3a2c38157474023cc229891c202803852b23ffc71748ca7147ea382d1c1cb4ca46ab0356c1b240d5a06f3877f4134eac4a13ec89d442fc4079147a523cdd61601e2214ac8fff1a740d2d01f3e8fab459505b603bfa38ac079bae2b50a5ca61a3cc2e29a3af42ed343822d3411abc2751538b34bf54c482d9d2f32383f432d019a019fc28034483adb3008d0a2727036381f1c468e2407124388a47bd81f09c09c2f4c0fc4e04e144e0f5f07b3380983b203b781dcce02654aab885476303b6c1dc6df5216d686305c068e08570d2381345c78303c0c10063c063d0395c1d260fcf4659017a00a240c5a43812381d1aac0d5b035501b001ae41dfd07cb215b13f442dad0c608b8e05ed02f6c1c9e0e8b03f2232c80bd005120300237dd1bf48d5606ad81aa80d940e070efe81351134e897702630e0f469d034b407cf23ea916540c5e431721850188e0f3643d22a6183cc2298913c5219a10cb40cd703521c26852b214b814ae0a5a0f308d3a069680f9e47d522ca818bc862e4609818500c300c47079b21e914f148668466921968196e0cd70679819e00a0c9d4113ef078003bf3813876b81eb81f640fba6fa909e7027a01df070288f4e07bd05ddda3b43bbda4d4e025144e07a803d701ec008aca95614ac8cab1b888d3a1bb44100516d6b7d444b5825c812e60976076383b2c1dae076c03b70d3a014ac87685bf32329c1956052c029705fc1618429861a7fa1dd10d488ed3475fa17801d6e865a0595028780cd026f052e3350642f00dc441d6e877442890134919640d9246cb235581abc0e0b03820df5861a23b4e0c608b2a23cd0913462fadde9166c059c059d02cec0e48074203b501ee81eee07d8048d8a0cd0d2086914349234990cb40cb7065d032ec19660d0e068d01a500cc20cd30683019906efa377f07cd27a690bc0291e03be23ef90a240cb21bc583e996ef60b2a0907883782db02ab9491321c091c0c8e0746ab01ab01ab606d107058384c0dd00400452b23e395748982f444f8241d112e0f1e44158c28008b489df0f0d040145b5ac28468e2b10407a32d061104e272044c9813280b94400e305e88d2120f0a5642971d2e9a358f9a9b9aa39281d0c0ed607ad83dd80f780fb3152aadd5c69d00f9b5a810dd0c6ec40fa75bb40dd9477d42da918bea94d4d870fbf4659017a1a34c100116d4b7371ba721561155e8cba054d815380cb80d2b507505e01b8883efd196434e86e9705b445b3a1688168ca39e19b4069206a5a86787cda3be90a243742186883e9d16542ab942b60f8f852b214b82fe0b0c214c301a911f4e865a0595019a04de0a5ee0d02aef91a0d040045b52dcad14ee053c07a703de8155c86815a400d068200adc3508220730039c03a286e38a9560d288d2b432d032e80d200d4b5651065c4819a8719a740d2d00e7c8e7f5a83a17806e220e96465901cc90a24dc3a14ac8cab1371a91e9a5c8e7a8489a295918beb58f428a028a814560516038d01d881e9e0f5e048d012380c6406341b192329c1956052e07b523bbd0bd005121b4983d596dc00b6a4f5b232cd0cb406600331019a00ce80cfe03408a1fc08b4890742ac2151140f68b9f05cd84d885b52db291966865e432d032f80cd00cef067f01a040d2c0907543f8a3696d980aae42ec02dfd172e0b9a13e50b6a42e61e1e820022da91ea6b64e1b5c82ab90b9836bc0409a151119fe8cb706630334943cc1001105c082f5101040045b52d9200bb0081344138a1fd0cb4069405bfa2e5c17340b961b5023349196e0cea033c09bf513e40beb03ca28b58097c0a3b43f309064483a5f2108d00cc643ca232dc19d426fd425f028ec17d622d643f336774659a19790cb40cbe0330019880cd00cde033a01a041a6c06960483a234811a60fff022d281ed6cfa055842a1363385b5281ed6c7085d805bfa2e693fcc100116d49eb65b270d96d0cd08cd24669a1968196e0cba068981a500cc20d170663822cd08b4b65c055721760108e0b7f4409a2e5c50ea8a9741d70a86305f040044832241d2f9088d203312331d1026865a065d01a101a1c0ab76c890d064683a32e819760cc703351d2e82002211c084863820cb4a0a608008b6a42120211869ea5f060800b5b342ac21a51150c065a1408881387ff82ab950b605420443225ed45cc100114ac8b6a47a9ad83119668cb6432f21968196e0cbe0334033dc0d020d1e03480333819c6067a069f81a58120c89074c3fa16d116ce85a4457301561155ca91e02ec010900b0208f2461d8141113bc263a6ba009064483a239c1ddeb5ab1afc07a690d048d065aff232dc197408d2502706824683232dc19740d1f034926c582f0029593a7689de04ef83c591e0c8beb1af203da9523c8694432d019800cc40d1e0348016d10b4888d2305f0cb21aef83d596b2685026b53040053fc0234811a607ac4409a1e5111d60a3b025f01e794b8a852604c78311d42e42da90cd08cd24669a19a90cb40cb7065d032ec1a26069403308345c1a3e0cc703490341c0b688b6742d22d6cd305e8b52046902a180adc0aae42bb217614b94100116d485584557a2a180a840813454f0b7f850d02879ac8c1e790800840144832241d4f1408eb046581e5110268a3b025f0209c3bdc8d56035503698104c89ee0264027ed4de2134a0f3c898f6831079e53c507949ab32329c14cc0a6b0537829cc196410174f1f038390e108d5b0358035681b0c3578472701ef841f487c842b609fa13bfa3bee3cc226e31ab721c401d9420fa43b3215b04fd09dfd1d6d3505548f03e281cb4344047cba1e050ad8a3fe14acb4fa1aa68d57d1dce8cab022b20fa852b2d5591c9c07be07e3a32ac41f48efb559507c89a83a769c4dc6291e07c5039680f02b44055950f97852b22da918be85e01aa20d4e90e200e4e1a9f0e5a852b22da918be8eca03df03e2919561e6114a68d3a1361429596a5235344773a32ac6a1483ea6a0e8a5647e3a1e69195634bf4eb08798453120b674bcc9e86852b22da918be89ef1a1f2d43116f405b6063183f1d19561e610f4da334919a6866a466b232dc19740cbb065f01a780d240d0706a3816d10ab08c5742b90c1f9a85350782b6350183b3215b06a023ada6a041e610f4daa00d6900334e6a00295a5210a4320a580a56432a032a814b6052e691506281a5d0115869e8a95609942e4e175c422214ac8b6a47ff82de80b6c0b7203e7283e90a5c1ebb0f5ea9fb45e34d379a7344b705b3c762c6976090749ff816d111a40ae651392952080306684669a1968197406a4034905fc0ffdc335d19b6865a065f01a401a9c17f016cf07024382235581abc06aa06cb20fd8705a38391aac0d5b06c90356907ec18c114a404e8063fa17c8300416d13cc2a6261b24980b0d951d9614ad05706971056c51370456152aa2da90b6ccbca6184d1060802848a4318218504fb6a92f063fa1880693c34a2447182388104c849c44278109816b42c5e0a0289fe53a88cdc44f7429a80a60bbb2147604be09bd0a565a24214b907d415f81654120f14baa3179180e870242fa035580c608ddb07058713063fc317d18de9b4b035221969401c2a5ca1cc382c1c2c0e1306ddacc5832d032e819ae06a45e010ed2454b97c1842f8216c409c244d0922ae5608008b6a453b814f01e9c5e4e08008b6a4409aa2190a9c0baf2f8305e802892f1982892ef486c909a7862fa31bd16ac9c0a14a405fa68990c1a060ba96a8637a32689dd410010e80076a03dd0a0cd0d20885f042d9a8982180e1b82180e5b821807508200a2dad083404c204d3a2e4d3860364a3c94943a0c010528045384ea877f83bec0ef80ef20731a9c486f3aa344d7fcbbed871c1d280eb49da741f50401424522dad0c608d924365235581ab60d6e0368836bc0de40dbb06fd02e4d17e6060058592276917d409b7063fa14e9189404aa050b210a022a418c112fe0be7198da30a809a48c7f4365217e81ab6bbce08028b6b43140cab4678633fd5939a382d0e0c8e0e46ab01ab01ab60d9206fb81c080db006fa06ad0369c1bce09a742692106861aa0826427b32b58489a295916d48c5f59e78c82c6504326f59b8a17286636059c059d039180e80076a03dd01f600fb8283343c321a410d248d2644ef8196819740cbb0659834680d280d06033202dfd5dc208b3588203c79112e0fa64293078cd41bc0b2a194d8355983ac244d18be9a0942c602ca866e2859c059d02cec0fb80c6718800fa699dda382d1c1c8d5606ad836481ab41dfd134f0b6b59058c9bd0b8033b419930bc659d0425fc17ce04d246c921b291b2c8d5606ad835780d5406c006f9837e80e081dfd0f208180118b4903003108bf683182ce1d1aac06aa06bb81bc81be61dfd04d3a1b291b2c8d5b06af037e80e080c5a587a8188418fe98d24293078cd38cc8452045308fb85b5a36481bee070204d3a134918b49dfd45d3018841aae8d5a43002301d0d580d5b045b01b480df40d9b05fb226ad8b7c10011226b337420402048117e0460023083a1c1d1e0806072da12050cd08cd24669a19a90cb40cb7065d032ec0d2806a4033c033fc0d240d070bf802d9d0b68b33f462fa382d1c1c9a0946ab0356c16540d9203810379c1cfc84d245a9825dc61aa0c6f4735219100c8427da16d4b20b1937a172816fe85440557217602ac4100116d4b2cc19058c9bd0b94331b19930cca114ee053c071b83de80f82179a0ea532e715cab3208597875402f9227c6456b8ab89566ccbf51aac32f2075703a5d988c25fc17ce04d246c9a1b290d580d5b037b01ba01bf4b92214ac8e9b44ef8cc2866080eaa45952c7f852b219501954052c052d8bbb53e9c77a861502ee10459a1d39112e05263c67040145b5a3648134e84d2420d01304174c0baa04bf8c5619564100114ac8b6a47ff883e90a5c17774f5d82de816e432db3d7b0400452b22da91ffe05be072982dcc1d64a0fa429707af53d760bc6434c234c91a66869a432d032dc19740cbb066b8332c198e066a106e080cc409c100516d68e0b4383238394e940d5603560356c1acc0d9206fb81c080db006fa06d38379c134e84d2586a813d8083404384213014290a108c4603108149817268ba631330b325e45063045af8ca74134e86ca46cb2356c1abc06e806fd01c1018b48621063fa17c8cb14c84c6512ca2208028b2a0e212311c2db007024382235581abc0da606d78365809a4841a02608209909ec04260a150b325d91073c0753a1f28572a20fa43e4177782c60bc8818bc870446af03658134e9d50059302c6c1d5c0eb2070d8396c1d56b20663c2858c179102c983a842dad64cc09a746c9236591aac0d5e037901c118694754064c68d5664750401424522dad0c6086aa0360036981b5e06f206f7077f417268c461491a38190e0886ac06af01ad80d880e1306cb0134908340826442781098177e9e8b428522fc80a6005320527013d913f40c7f568881271097c05a630e7040145b5a18c10d8c0d9206e7837dc0e040e1202692316908340c46031082e4d18fe8de646f3a1bd11bd486ac06ad835780d6006d2036c01be80d840d9b036a0357c3bfa082642130c65d097c292f04d58c831907c100116d4853c03dd17b685af82b6817ec301a0a4c76da08028630430a01844184c0c7f43108293c3c628d5606b301b181b2406dc03810269d09a4862e4ea8010681664098b58f6820990870904a54b72117047aa89ba0a75040145b5a213c084c0a16436c236c90d580d5e06f3037bc380445fe08008913462fa18c10a280a2b0719039b80ec40f4e18dda304c0c28061103ca231fd0c420a4f0f18a35581b2407020269218b912ee0b2a059901eb10ea0a8875883a11a019de8678432d032dc19660cd23007048a45b5a18c1633009a746c92364d0d948d9646ab01ab01ab60d5e036001bc81be60e1306dd837e80e0830f5062d231180c420b93463fa17c831a485260e332a45409389c0744ab01480f19cc4898c7c122909ec098b428422fa80a400a4e0e1d8c9385b5a18c162ee04d246c92364d0d948d9646ab01ab01ab60d5e035501bc80dec06e806fd01c103bfa0b93462d2188418fe85f25c91040145b5a106862828ba6026082ea812fec5ba0a4c13aa08028630422b03d4d62b08d560355036981b5e0df30413213d8084c050a4284218840a600526063fa63415a229ca10df9063046b5835d80dcc0dd603810384818b48c5e43108311c16640c7f45a50b4450a42047204490a4b939c28adf46e5a356c6e9c100516d6863045c9a1bc91bcc86f446f5235580d580d5e035801b181bee0702070901b600df406d406af83169104c86210213031fd621004f604c5a142117d405263133040143182311852468702470321c111aac06ac06af01aa81b4c0daf06f70384c1b2c04d2420d02099109e042605dfa142917e404f6463faa4bc7a9c304c0c2809f20f290b6a454d82abd175e160a16d48ad3054b8a0cd0d20865a0687034681a7c0acb5415058285b5a18c118bcb0d5062d213490c420c4606c9a31fd172686ac051f017c80dec0e1305d5a2bc8c41410013cc21e9804832241d616c8476066ba204d0cb4082f034802ab90b022d9e16d686140260862e062d42da916a40a9705b3a1a410d24865a065d0344c1a340d060be0a2b6c51108baf155f0a5642960296c0a5c17f04da581a911a9c865a065f019a019b60906577f8907820a08138e16a78584c7814984eb414694aa432cd0cb8865a065d01a4019b40d4b5ded066243322196819760cd7035203499433c23b8483418c16132309505b5a180113b48be738f706304298029485dde72665e48bbbe0afc20de091321c111abc0d9618462c22cdef4c22910aebad609a889a753ed8b1284fb21bed020022959164c0e9e474fa3a6d1d2e0752170821d3910b4085e028d0291cedd42c983aa42dad1b240702026a231790c5c85d4235d1bde062f218b90c4406201832860c524a2922c1b2506304379237991bce8d5603560356c1b240df7037d0383820160c7f46459899847f02c7c16360592180e0bf8d60288a56579103ebd608a1c7a0b64072045e422c4a0789a13b87934295910dc1db24433021ac0d548d5746ad2357d13be09de06ab01ab01ab606b00789a3c991ad60d7a06c3836cc0db806e606e7837581bee0dfe070901b081b960e0e06f50a5b923e4301d579702fac397a855c02982f4d85af8ada86590405d1f5e87d24707263a91ab60d5a3b6507cc43e92bb205d9e2ec045352ed686f525b210d600d5f3b650b6b45198bf9110dc1db24355235690d5c8d5f46ab0356c1abc06b006bd036a81b9e06f8036101b501bd411f217f4a11c0121c88fa04f7027ed13fc84be0260830ac172685f647ab0a5645af83ced0a342f231e272fd414ad2fdf579103b9c0f88bf760f98ac010fa52f2207cbaaca85f2e8a33052b23ebd1f2eafcd0b640720438f42f2113ed83c4d0a343cee14ac8b6b4ed92219810d606aa46aba35690d5c8d5f5403a35580d580d5b06af01ac01ad60d7a06c3836cc0db806e606eb037dc1bfc0e12036c036dc0dc006ee037d01b081b960e0e036a037a80ab811f21797014e91e7684f617b2014681e268beb0300272f44db212f005fb214a952280bb739490a5657a1a215c3b64aec80433021ac0d548d5746ad21ab91abe8faf47cba35580d580d5b06af01ac0500e8d6b06bd0361c1b6606dc0373037581bee0dfe070901b600df406c206e5838380da80dea08f9015705e5c04f617aca199119760cfb17b201e9914be8a4605238bd34793423e8121c846e14b6229380a74af4d0509a73141896062631330a56422d222cd1136089e044f8b0d91e4c865a067b8bd35148c297e16d68630429d273140c0085fa05f9831fd17268a8f399b0400452b25b2035a40faf4e40884fd38f42f2116250269d1e268f2653ec81e99148e2eed0da58bb8510bc085a102706305497811c039f48c7f42980294c4db2a96c455f129382901c4b856d296e97642ab58b64071e8390260c65d9ebb023b6491fb1c1d0b32556b0b2e58030b2a155ca5b616014244d0cc486645776a196819760cd706930249d09502d9a0882740e1226866243322bbb50cb40cbb066b83498124e84a816cf056c51830692384d04004489a9d4c4e8a249e0cd08cd3432d032e819aea1a62fe0a19e505c9b861654aae61bf41802191c31fe31bc489a165c712a16be2c8f15b52dbe14ad0b6b431822d7c147c2cb2463fa17f017e40b93456d21304cb0c100108b488b34220a80583108a1283812381d1aac0d5b0360036eceeec14c823e49de331490b6b462f218b9184e46ba1af48d7f46ab01ac00de40e0b070512518ed921aa91ab48d5f46ab0356c0d600df73b13187a0244211f02476124f24a30401441981068121c89fb447d09ee8200a1229163e0b26058d8b8c110f4087b021f01c90125c0720438721c895c8cba7e188e08fa14270c47047d0284d121c84fc09ed0a56462fa38990bd018de091326b49509415e10381238191c0e886e06ab01ab01ab606d106d3036bc1b6c0e0b06d581bd81c2606e8172a038ad5cce2e71038c227b8148e2e73071729b850cc4adb6432d01468146c06a4038a231bd0c94b8e2311c8a335b970c47047d0284d50c284f642670185008e005014535090e8523014c00c60ae6245279963831822d7c0e30852a44f701944311c06004603238b95af20a56438a214696e5c18c15ca085300529196385b5a13b109d49c0205f984184099c0b9345d5a2a3cd7bc29591c4c85e80c6f048990e048d5604ef827780da207144715a720d71c45d705b5c18c10e048e0646ab01ab01c160d9f0c738c7f970823aad1f348fa643be217a031bc16d80c522b978c6f04899509418a40381238191c0e91f206ab01ab01ab60d6e036601b441b940e0b070b036381b9c06f60709836ec0dd0b32a16d6ac8116bf22f2c178e0b934379237991bce86f446f5235580d580d5b06af01ac01af40d870363036781b5406dc06eb01c081c2406c8036901bb81c2e06c206cd838380da806ea06af83bd95bd43a6a0d2c2dfe0914863048f905b2156402da9026b0b7291466053016e9a70250a400a3f063fa12711dee862005ad023d818b6890e42bc058a852b23bad1dee9cfa027b0b6081ddc8a4716db26e1852b214e9148c2db516d9070241d6c0eeb477521dd90a342db84331219910cb40cbb0352033ecca4c22cd089c600236a0295a0c280470146e8c5b8200aaadc104c898a021301379121c8beb02371af38245218c15b3e053a4529014a018fe849c42d3011b96c0c100509148630429807380104c8833041b024395b180adf02be22bd90c5806460dfc831fd093885fa3c6d048a43182b31411ec08fa04d5812711334052113a20c7f847d28cf8200a73a84a542d3946c4b5ed1dec98de1def2c8916bc0ef785f58ada8c5203a6923e4284a16720b3cc24a2870247032381d1c14987a46ab01ab01ab606b00ed801b301b4c0dca06ed837cc1c2c06b60362036381b3e0dab036d037381bae06f60709836ec0dd00d7f026b015705a8eac8e1ded048a4318214c00a3c0a3e16592127118fe88f62611048a45b5a18c116be0ef6555ca2b695a1e2d1c42980b4a40c009c0216958658418fe8bf645a5014840c4405dc0eda81271112408f602b122c5915de243a0802841a130f0b6b43182a61d0c900abb05f302ae808dc0c7f45c9a243915ec85863041048a4318214e95a220c7f43288294c0c00849c455d82af94b342d280c229cd216d6863045f5818015a08053a426f2aadc0ca2098a42e00bf6824522dad0c608520051f831fd09388620032802fc832c288f605c9a13701754058a4e67090e8705a1c191aac06ac06bd01c080df41c4a462f218b93b6027cf431101880236a626659be8e0b46ab01c08244c3bda24a2870247032381d30f48d5603560356c3b600d6e036601b441b940e1606c7037380dec0e1306dd81ba01dec8b5f155cab31415b489ab595b048a43182b2ed0a600a520294031fd0938861105f518758245218c10a748a3f0290012713ab031fe091485303a1b048a4318214e90a3c0a3e3c5b040145b5a18c1593885fc0e010b23d17e605fa05c9a31fd151e0a3e05a502ead39c2841c130f0b6b43182180117cc05f405c9a31fd0c440a5206532791135dc0b5a08a91cb416d706140e7d211c05170053038ad06aa46ad25b601aac0d5b03e621c081c1c49460bd02bee4200a18c116be2c0103aa23a5c0ea42ab94b6c0aad031bc12264c5201c091c0c8e074382235580d580d5b06af035b80d9806d106d3037281c160e1606d581b681b9c06f60709836ec0dd00d9602ae0b00815b4ac32444f81d395894ac44455f01578106406004f5182099380405fa0e701a1d8200a2dad134e84d444c901320bf941005587a06004eb482fac3a4a9dc5104d063042fe017e83d460c7f4e6b82d28e70c100112268cb3066ba7d482002244d09148c5f43182afa910fe2c0e0459a19890cb40cb3066b81a101a1c06a4055b8ae910b500b5705ab0249d18de893a0220011080c80049c4409a3a6d18fe842005f58294c32c2982020950a5643182277c13bc0e9b43a722fac30629ea30e6b81801563e158a5654ac7a16d6abf455f2225a810dc187a0e3d0269d09a8991a062f218b90bbc60d64fae18a41425047c8180c940e57a707cc475525b603b646b4a57c80754474b81161579c930b0cc52bdb46f3a37a91ab606b003610357c23e41db2323518a41425047c857a686aa4a0703558236a18023b641c4a4c3d035e92458a1121226848a45b522dad18be8630555a05b6031bc18a4091321c091aac0e0b070b011610cc4865a06598335c0d080d0e034a02adc574885a805ab82d58124e8c6f449d0190009388c7f45298618530400bee05c9a2b390b94054c16ff04004200a2dad159e856645f702a581534060048eba204d17cc08272fbd1db208f91acf82002244d101c080f0439810e810ec043c024901c701c96048c0389217a056f8858c058f82c9816360e3f470da1c852db018de0ed9189495a601c7908b086624663219910cb40cb7065d834380d2806a406750347c1a4c17f002da2aca016d48b6b462fa18c11c7e85a4432001910190c27490713a2fac5648072145950483c31bc0600491322fb80e048ace46ab015301c160b7f463fa172817e42e4e2fe0aca214ac852e052b218c10e3c845844ef827780cc48cc643322389d1c54865a065b832ec17d606a4068f834980b68ab24159401c851c7e85a445950483c0c8011e30913218010e0485fa47ad056c14842964862fa16d116ce85a2276d0b52054b82d9d20d6159a3b605b221694712e3bfa2b100200a478c315419ac430021c0953968d560705870dd09841be1104d040145b5a18c155ee2abc46ab01bc833588e06438221ab01abc0d8e06eb837c81b2c04d453ed82e980bec898b43088323c1076083e15f7063045af86f7817d4062e4cd621bc91bce8d5606ad836480db80dcf03610383809a88c7f44dd0327c0a749e4115b5040145b5aaaf11aac06f20c35066b11c0c87044356035781bae0df206cb013512b8e0ba60413217d910760a8e2425040148f1861a8315419ac4300238190e08a9cb4356035780a8c0c26037b03658175695c72fe3070215392184462f4a67408acaaca080288323c7108fe35a50df754c80dfa8200a122914ac86305536a2cd80b3c05a0072381d041eb60f7607d983eec092c0c73063b03be912c62a90442b8a6c453822a830603a301954e48d56037901c00086029cb4dcc0a9d03ab4aa2553629db203ab22c9815ac1777441f0a5647872277c1f1eaa83456b2a6f8200aa704180e8c0645f30a72d0de48d5606c901b980e0404d44df5210700a901582104c88df35d10b6b46c901be0dc8476c853881d5a547c88571520276c82c502a6215320a981144e9e4a1cde280c0e790e331406071e952e0a96d0f60280c0f910f674ec52a5443d401eb80ea28ad6059305ddd07d49ff84fae280c13a68301d180c9bf64381235581c16106102b506fb4548a0f8e5483040045b5214f014f447d653883a9e0ef0280c0ef52a1f13ff09f5c4e9a0c07460326fd90e048e064382262dc1aac06ac06af058a01c160d8e06cb015a854400efb07790398c1dde077c077f81c481d349c09021829c493eda98c8200229590c608a270719839bc1d8c07a803d701ec01ece0c7703bc2258c53768ad614d883c1d0a3409df14e08301d180c8bde05f70a7b510bc085a0409a32cd0cb8865a065d019d019ce29f546c9236591aac0d5e037901c109064269d09a884c604bb8136909b08442138b09aa8200a2dad0f548be614e201d45539686f246f3235580d580d7a06c901c080d9009a7426a218b937d48bba04bb820ec081408270e532283c133684e10e960116911668442044f0226c81d42dad24188b93438222ee81abc0d96134f08fe05930708d385437dd1bf48d5606ad81bc80e00a69e536c0f2a430a09f6d3868317a0de4a7d746ab03ca90e0463ba37bc0c5e43172a67d0de48d5606fb86f7c603420f810762bda16d686ca07038269d0c5c92260c6681778627c9f3d304260c60d548d5f46ab01ac01bee070206f518c483552357d1aac06b00381037a8913435581ab606f20703922685b5a70dd2a2c6c020d20a9580d2514f00c610a5642960296c2fe09b4b0352235390cb40cbe03340336cf10412290c60859e059f83ccd0c28a182180c920f07b9a74d85cb8b7f830a03179311427fe1ab49d973bf7040148ff048a85b52317d0d2806a45241046e1295291b14ad27e10efe8a5711aac06b806fb89fa1393a5fe60d800e0b13f429b50bfcc196819740cd706699e20852b213b9496c1068262429590a380a3702d2270b862faa4a53c4e05e1062b2315d527a0c32060b831bd0d488d4b432d032e80cd0065c3c410b6a462fa335d19b48cdb432d032e8197c06a006958353818ac8c57460ba92182fa28e385a528c2852b2291d488428f80c2427fa16d4a8cc0f138a47816fe8c1a18af0cb202f40c5a860d031bd18642dfe16d485e202f08b7f85238a3f151e806a249f7832e8c2c46fe4e26c12290c60865204ad852a852fa6d2c19f498744f150b6b42f2290982f128fc82f30b9383792379d1bd48d5606ad81ac00d7006c206af877f53f448a943794a37c31842da918be8c57462b23068182e061a061ba74185b52335d19b4865a065d01a801a560c57462b23068186e2dfe0c2413fa0834140612268c5f45a9816a8b33428f90b3c19001274148a0a34297e195e065618ff053a44ff228384f7433280cd07406089026ee4e70a138111b4a15a169c324e23e4242e1ab60d9b135706c8036c078dc28441a511a568696432d032e8197c0668066d01978f10418382ba42a3c57d4a01d40f4128052fc756c31742ab90d02865a035205fc0b70c17c026c4100509148b32030a011c02db00c5e4381238191c148d56035601ac00d800dd206d58375c1afe11f20487211e811f408f7024e22b7c104c851e0e2e857c901d8aae8595280c8348a3499196e0cbb068b8199143d4151015342aba244c8d5b1c0f0913433001988305e88b3432e22278197476de152ea1da4fa0241e08008cb3068d0204d08ec054e160f1d7308b504004331019a008b4882b120f287508b508b344230906865b8cb685a90582820022a18105615da0a842dfe1966865c432d032e80d200d4b02da2a0f45b3c1a900d2405b445b3a244d18be8b5302d517798b4b9e8b862f22bdd1c0c86ac1baf0d563d170400433101a0408b4882e155d0b6b45d5054a8e0208b38489a32cd0cb8865a065d0198819b4045a4b9308b386fba37e91aac0d5b07058381c165c49461226845a4459a1100f6ec1a042ac432e8e1c4244d27e6317e150e156216fe8a87102709134557a1590113c16cb16c70913462fa2cdc0b382d8e152e1f520cc49c0f4629089b054d0ace85d9861e8200219800cc406810348060bd1166845a45b3a20b80ac82aba12d41db01398077f82ff286f246f3a35581ab606b8036127e883308331cc17c10010cc406810459a211c557c9d344fae0c0653fd17f98d5c869486afa41193f0c2268409c78705bfc19a00d027a6a14ac8a5f4e7e05b493eb89d34180c90564e081bf685cb04d882002241d120c88d2300508ee14150df746fd235581ab606f2036527e9834c21a690cb40cbb4e4717d04fb704014245279042fea045e445da9cc824e41aa91ab48d5606ad837dc1c1c5fe6295aa75109a904014c7d8b6b93e2063082fa119582b527d3906e8813822d211040884753a3aa827ce16d68c064603a2edceba41005295a84d44260010a8413418c14f7086f246f3a35581ab60df7038103838180c8c07462f218b91916465616d6a7a146ab0382c4f5a8e0743822356c1abc0dfa06e39440862f218b923da27a84d778c0685b5a2ad94f34156a16d68630462f29e6031742dad0dc20702055b2156918bc862e45d382eec5c9c309c0c24485216d6863043108311890f49d34180c9bf64381235580de40e0b0bfc8f5382002241d120c84683c6b065a19d70400421627758200a36480dc209a7455b21569085460160d548d5f46ab01ac01bd453be1bee9cee4eb3042e1027063045af89d34180c8c074dfb21c091c0c8d56035601bc81c160dd7037805fe438040af746478b4f93a68301937ec870246ab01bc81c1617f90f951da018ff0df746fd235581ab606f206e32752847509068c0384018200a2dad098004c12fbd11d60c5525058f4942cbcd04c10011226843a043b89b38233180282fd09d685ab064e9398101785bfa31bd1a568cba1a970913452b21a411a4e865a065f0335c0cfc1881124f05f419270d4618af0444022888268705a38391aac0d5b06bd035683b6010bb213d0ad64d5d0ad63bd5048a4360041b0f45c335c0cd476064dc01a4a12268b6a462fa2cdc0b3807d803ee016c916fe9e280d210913452b232d90cb88cb7065d019d819b4092742270292c4e5477c82d945b8506c4244d14ac8cd706758249d1496044e09c90c5f435201aa00c9c31be1974197212268c5f428b013607834293c63fc100516d68a7f07c389b4139de9c2f0dcd1b841b5708cb120f17d0306304481295048a4318214a014a4049c463fa236c08900b4e1295180419e706944f2f8d2b844f88b3865d01a8862bc244d18be8926048d018c9366418c11b7406fc029d2194430041bf90d601aea0ad4231408b5040145b5a14f814fe158630fe867c433f232dc197c0d1f0693816902da42e7862bc79843d368cd24669a19a919ac8cb7065d032ec197c069e03490341c1a8e05b442ac2315d0c840b9e183f0448394f23140b7082abd3dda156216d6863052a90969d14d60a73032c032b84d0a8b8e05ed017b80e4c0e4f03a203a2c1ebe0f7b07d903cd90b2404be026f236791b3e8d56035601aa81b2606fc026a2780910ae1db20efe82b482c5020fa1d5f25c145f589a040b24999a1c760e7707a901ef01f0e07b843cb2405d097c0e0b47072383d1aac0d5b06af036481b3c0daa12e2a369c0d9c04d2426f211c009ac89fb44c789ee932e83cbd1f360f57039001f440e7c04be12fe10178200a12290c60a63f428c028c81c6c0e7203da03ca9097c04de46cf2367d0da08d5603560356c0d5406f206b38364c0dac18314269227ed3b641dfd04270238c21c498a84c5684be079581c581cd40f3a073583ccc0f280f32080ba382d1c1c8d5606ad836481ab40de711db98319310a6168200a122910f4043e049b0395c137e901749160d9e8200a1229118c0464049983a4c1cd6901744fda382d1aac36aa08028b6b4318297f04bfc8c0f060903ce909fc8daa46d5a1b5942060d5603560356c0d540d6706c981b4009a484d44270276c92b9497d41e66405e1c168e0e46ab0356c1b2425c546ad24d08200a978108e021660ed9013511b248d9346cb235580d580d5e06d30367c1b560d7e0270227ed1216888f0c6289ee852b297151aac06aa07058405d20640e4703a083d6c1eec075644b108728441e04d446c9a1b29423e86ac06ad8367c1bf404e04300a223c17e687c208028d6606c9036792bb418c10e3c0f8e039e01ea81edc0f96071f03e3c1cf40f2e43db03d4c18fe84be02c90382d1c1c8d5606ad836481ab404d44ed9077f42c508e2216d6863052d022f6817d6059212cd0f8b92ca816484b32259a07c5a3d5d2c6c95251c3c2dad171407b852a4a2bf85b5a18c117b605ee079b21801147604be44d1224b02c9094041e5e8720039f012f80802a50107ab03dbc1f340e7b071f83cbd1f360a3b12b8235581acc0d9206cf0913009a484d44f2781381109c088f08710a56435501b004abe075444b1095a0441e13521b2686ca43560356c1b3e0dfa0f278301d15a4872223e41db20d9fa13511b2686ca508fa1ab01ab60d9f06dd81379139e14ea08028b6b44b9025cc09740ece475fa134917d68ad609148630529d228b814640e36073903d480f680f2a43d5212f817d604de516b22a78200a93a849dc8beb1280a29d80e380e3b073b83ddc0f7807be040d020780f2c8a3b025f094651bee86fc46fd235580d580d5b036001b301b3e06b40365094553c9e04d448f90438852b2301d15a409634a1106fc46fd237ed0d580d5b06af0367c0d9406de026f213490a7489cb09ad060045f702a5c16a4143945b3a777055bc100509148b6b527aa231808c804980499839ad147604be116b225b8245293ad126c0e2e425f08b58430088361edc0e3e073d0907d27443e5917d6892e16d6a4cf45f382fac1726871e07c701cf00ecc07c803e503e3c1e5c87b607a981bc91bd48a3b025f035580d60213e46c90357c3b641352498c8f3347c7a8789147604be10fe891311aac87c214ac8b6b5256892e112fe04be05c9a3cac0e2c0e6a079721e501e6422261d3d2221038f03e380e78076603e401f281e5c87b607a9828ed09f42dad493a0f2e451d812f808e021661226276c81aac04d443790364d172686ac030b18eb8245218c148842180038b039a80f34079c03ca03cc848b885300290028fc48ec9db2443301aa91aae8d5a4357271c51aac06ac06ad835781b2406c8036c01b081c1c06d402692127118fe84f6064f0660508f4284e14ac86304d9fa13511b248d934365235580d580d5b03660382c1b3e0dfa063fa301d0bf40ad203c521358137c889f04b18277810fe231411650b6b5226235580d5406f20705876c81726983146c9a1b29423e86ac06ad8384c1bf472ae1b240d9e06fb8135109bc9efc0ed9213591ab48d5b1b37040145b5a18c112fe104a45c9a21980de48de646f3a1bd1367e8d5603560356c1abc0d7a06c901b701b1606d806db81be80d8406d40a56a402c23e4085204298242d17ec90cc4328819402574295916d685c411e6a25f8097c0f2b038b039a80f340f3303ce03cb90f280f3205f588c1547c0852005a508fed1aac0d9206fb81801180e8bf305dd02b480f1489a7442b8258c13bc089f118a08b38200a12290d5406c0036601bc8104c9db208f9060c5367e8d9346cb22fcc0d580d5e026b0367c1c260d7e0c73a324d2a12844805798127111e6242e0802863051ea820993b6409960d9fa52b517e40d9249160c7f831821aa91ab48d5606ad837dc1c1c104f0c01063051da08b5845888f2b038b039a81e660f2e43ca03cc80d580d570360836681b3e070611722148018fe8bf20d9fa76c82c50220f1d3d0a56431822fac17d4071e07c701cf01f1e0f2e43db03d4c1476236c04b188e2108e0239146ab01aa80d800da60705876c823e40c7f426a2364d0d9486ac06ad836ac1b7609fb429d2293c4f7436481b5404d2426a227ed09941db244f727718357483f0753c295916d6a2bf42e202e2817162339038f03e380e7807c643d5038f81f1e0e7a079721ed81ea60a3b025f08b590b240bea11a383a9d12c420fc508188da11aac0df746ab048a431821aa80d800da60705877f43c820c7f426a21b291ab60dbb029d2293c14a609ee024e223884fdc2dad1b240d9e02692135113240bba0efea30191ab488b706ad826ed1b36135a16560470109fa76c90d5486ae46ab035781b240daa036a0134913f684ca13dd0beb116b03cac0e2c0e6a03cd038b81cd60f33079501e700f30879407990164845f0897e1182a2cac46468df74907230d852b22dad0c008c0745f982ee815a4078a44ef0227c12c623140459a215c38f452b60cc48664432d032ec19ae0d260bee0b6786fba37e91aac0d5b035501b000d7c1db230770401452b23a7912c421ca0603a77ec1bf4882651078356c132c06ca295b048a431828b110d580d570360836681b3e07061172214c00a400a3f063fa127117e40b5a030026081310637de0802848a427021379111e0448026b2209909388bf304c90229c0a501e340c0104014245218c1147604be116221ab01b340d9f02702137910f40a32026b22fcc132406004c1084d285b5a364c0df804d245dd06008200a2dad42c48beb1159a25c812e604ba075fa1349147622671b27048a431828a91145c0a32071b039c81ea407b40795212f809bca1fd10f8235586cf4892c454007960735a2358200a295916d68a3b025f0898d14ec053e053f029fc0a80071c071d81ce81cee0f4f07bb81ef01034081e07b9a164844fc0ea644b108728180e9cef46fd211181ab606b40365010e026a411c0165622661139a35581b3c0dd606fb8138115ec855e180f0630436001b301bb60e0b08f9031fd38981ce70300213580df8983209bd0b4a0615873b4c414100509148b6b511aa231808c804980499827ed1b548dab436b235580d580d5b036601bc81c1606fc036801c28172684de4e5584d685b5a18c1181e0c12072b83ce9147604be027f236a91b5686d646ab01ab01ab606cc06c981bf00da004d2426f2726c26b4295916d6a1c710f10888512fe04be05c9a3cac0e2c0e6a074f21e501e641d0803792258843940d5606fb8c07852b288341e560716073503a791c5c079407990742012c421ca0603a77ec1bf4a20f06ad81b2826a4215c3bfa83ee0802848a451d887f443f2887a040d813811b3e86ac06b38364c0df804d44603a15b021c42dad111e08e310bb04e08200a87c11aac0d6606c90367809a484d44f279efd8200a2dad0d5406f2041322e4d151e061605d5a1bd90d580d9302692213826a4122914ac8b6b431822cd80b3c05a0072381d041eb60f7603ab22588164e21ca0603a37dd0df88d56035601bc81b9c0b9345478abf8569015b0086083ea09148b6b4318286bd0b3c0b3f072503e9d1e668b2b051d812f808e021660ed9013511b248d9346ab01ab00de40dd705c9a2a3c57b42dad434a897f025f02e4d1c5c0798482522cac10cc5b2216d6863050c0038b80f308b2b109fa76c910cc06aa46aba35690d5c8d5f4e38a35580d580d5b06af01ac01b2406dc06f581b200db006c2070701b501bd404d248f902e4d151e0bab4615031fd31d066060802848a45b5a28ec08e01e6c10b7a21e8087c09bf46cf21b411aac0d5b037901b583bd82e4e42cc1db2026a2364d423e86ac107ca384c1694620a0d548d5a46ab0356d0a141c781f1c073c03b301f200f8c87ca03d503db81f2c0e3e07c783b381cf40f2e43db03d4c147604be02c9084f916560470109fa76c90d548d5a4efda71c51aac0d5b02fe036783bdc0d9b42331c7a09a90a5645b5a3a9d12c420fc508188424172685ca05f3818580a0288cb1091813511b248d9343652847d1aac06ac06ad81b001b3e0dfa0f208726c8184215c3bfaa11845691dfb86c92364d1aac06ac03660367c09ac137a16d489074334219a919ac865a065d832f80d280d0706a382dfd0bc20aaf42ed0c568379237a91aac06b006c90357d07ec36a91b568d56035601aa81b261dfd09a90430056b0797106c42dad0c609dee46ab01bc81c160b93463fa2f9ce4bc2fac15ae301e15ae0a8a05f59c1685b52317d0c0c15ba16d68be705f583db80f8c8f9747c5a2e4d19640512059518de8220092782002241d417a082b08b10b6a42a907bcd0bc02038055721760415ca0b80eb0883304184116208008913441581100120e89274669a32e80d240b5716cf20bd4669a32e80d24056416cf09134483a241908cc04a6124f0400466ba19680cc40668034802d9d120e882b02b204589055a335d40bc700e40f205b4434821a450d248d26432d032dc19740cbb0333033cc0d480661069b8353c19a60d3303320100112268a5645b52317d1ffe203b4483a241912dc04b8076d03b88101405b80bb422f1914ae0a5a04ef82f8840f60458425302a5c11e48504462901868ef5c244d1276221a12269d610f30879354094865a076d03b880d482052103381161127e08864330a32dc19a406913c2f0913503121278120e977d3ca10913500e8249d129e2d9e19ae865a0330019880cd0069005b3a244d14ac8907424f01590c15c244d14ac89df0bfb822cd08b48b67449fa01d8200229591026a045442397fa82002244d4076881346692211c196e04584330824fc443410013cc21e78120d0b6a42a081730154c1d61405b04004489a241d120c9e2004231d0f852b27f7c401889df0459a11690884201d02da22d9d2dac8cd7432d019a019fc1ede0a890913434821a490cb40cba066b8334c124e84a6120d091342da22d9d127e16d644432335d0cb4198208009e610ffba196819ae1ff60409a3b681dc41ff946692334d196e0cba067f81a480a8885b44f7a8b678483a7b20483419a0f714100112269fed0483a241908e808460493a24ec22c4244d19a48cd3465b832e80cc20cff0349015110b688b460493a221808981162080089134245229591ffe040204038209c105e082e05430106008b4845844ed8295c14b409df04ef0225c120e866846692334d0cd48cd6432d032dc19740cbb065f0335c19c40cee067981a500d480678069b81a480d340d4702da22d9d0b4205a804a78249d12740b4705ab02d48158e0aca05f185ee83cfe1e8205e3226383df2177d45e9839381d14076e03d803ecc0fc08efb43e421e411e1e87d443e722fac1fac9f1903cd213e113ee89eb4609831480a0c88e70fb8229b814de0a62053387de43efe8d56036003628ea8c2dad0c608deb06fb8384817567dca16d6863044bf87ced1aac0df7070901801192673d216d69f3044bf87ced1aac0d7606c90375808e4100b457da1fa115f484ce058582c281fb48fd243f623f4d1fb68ffe03f721ff81fbc8ffb07efa1ff00fe08ff607f123fcc1fc687f803f923fb81fce8feb07f521fd00fec8fe607f7a1fa91fe4855c43fd2372d1fee8d5b07fd0379c20ae3f5e09148b6b435501b000da206f2024e25f881726852805f989da8200a12290c609f0146ab01aa80d800d8a03688382c104c849c480b813200a5004ae42692276914d40d9342fd01ab0310031fe0802848a431822878147604be0f80a35580d5406c003688382c104c849c480b813200a5004d244ed2364d0bf406ac063fa384cc41410051acc0d920f37100b8427043886c9036783936134a16d48c5f46050302c31542d180b4477ca155e85584f74875843cc21e773d3704004ef5022cd3d54116a08008b6a476d03b88100e05b80f6a1edc867f01a400a8885b445730907844f09278eb08241d120c9ecd452b2277c3cb09c602ed106684669a196819740cd7035201a48e12c241d120c9e58432d0335c3d8a8cb703489e4b8489a198419fe054444678249d110c04a608b10ad60f5b232cd0cb8865a065d03368be1c10013d528cd34335232e819760cc70683822cd08b48aaf42ac2211cf37c241d120c97c84663a32e81a0c7a6a091486304298014a014a4049c463fa2d2c913c7a60155e9e7c0ab1068146832196819740cd703491e4b83792379d1aac0d5b06fb83838202e180a1b4c0daf050b2285d0a1813da3cc20aaf42ac279dcf3e42da90f7c0f8616ff0b6a430201f885bfc1001120e8906441781090409c334d1974069205b3a10010ac80a9a022c220b8409c10e1109c134a16d68df7437e235580d580da60379036ac17268986030b1d0b8659a19710cb40cba066d1e4d868325e301974069216cf0668067f01a040d20090742ac216d115cc787a38242d9e088c0beb09c1066803480785c2da410050d5406cc03688209913566bba0d9806d104d584ec824522598096812720d708d7346ab035781c1606de3c53041a13771e1a080304ac194d08eb10271da813b506cc03689c3c86d3036bc09ec284a0a4c284a09388c7f431002d686534405c29d4196834a41a811a8e865a065f032cc19ae0cd60483a750448341001105e151215a6054c155f084e0999051e047105018bc10b67862b2315d18640c1618df04884c64906c86bd01b081c1c090b480b831fd08f40a4f024e21478ef1c1bc91bd48d56035818ed85b5a18c117b40bdb0c0310b021550401443518f88355235691abe8d5606ad81ac01bee0e0e06f510568489a317d19ae06a427e30daa0ee821858280c3228637c32cd0cb8865a065d019880d200cda2db506f246f3a35581ab606dc0361047c829d41a410cb41a1216d4869043492196819740694035102dfd0bc20c3718ad0b6b46c9036a809a489fb44c90263c172689ee437a2357836a4100516d6841a0419813491324098f05c9a27b8866c2c980b241d6a3696204e3ab436be3aa4295a19b4249e39a0100608028833041b0afb8200a21ace64c100508620434104d0d5606e78ada85130c5e8318228988c7c71846fbc29591956052e03ad23da81f9c0fc738470b6b4705a38391aac0d5b06fb8379c20ae301a1ab49bee202f052c052d814b82fe09b4b0352235390cb40cbe03340336cec0c1a413b0c1a4a0e040e0e06f51d7b832d032e819660cd70669810011226890744832233c11a474f60a245f360de48de746ab0356c0e040e0e38b505d11727178d120f05b445b3a2d5cc0dc22cd113c089b0e11016d130362d9e0802863044270212c386689d74529072604d5c1991381a0cbb37430927444f02d5cc384376d1aac1c0a3aa627ca16b405fa30b50694432d06988669232dc33c4146826c412b824e414482f925f4208008913462fa31bd369606a446a72204d0cb40cbe03310336c38c622ce0800891342340233810268474124f0e6e07a701d4130fe8cf7467d233ed0cb40cba065d832cc19a606640483a5f2048341989198c865a065b8339819d409aa09b1048a45b5a26ac3a2e04ec44eb211510954099204cf812501726853a42f9052285b5a18c114a40528063fa11500be41c7b13af0458449d846c8293014a0e83414010a02850c13dd0e9e45938f3b824e227b811c427fa1136204e113622ce08d8241e0c608c8f0645857a852fa349d197c19fa09148a1f0238014e9121c851e26ff05fa05f9831fd172698f91c1d1c150ac30d560d55070a457da356c376420c8121c8426104d05fa0529018010a748dfb46af06de82ae05628200a18c1109c084b0e19a13a90bf409ab42900c7f8200a2dad106c0a8f041322e4d17e670ce109c084b09d50aee0ac50b4a0615014840a40732210cc209a15f68562446f8892831822fac17cc0648055d01489185c6ffa0d601c2216d686aa46ad235581ab60df70709038380c009cab20af0524124f0cb6432e232dc19740d0f068582adc565c18c117cc060042fd187885a5894a8487a29b8243423d858bc1444e2ac11f0589c1ab0709c10052d9015c73905070843580d8683002139826f4180117d431fe0bf41802122484884237137f85b5a52b509a88992306d06304379237991bce8d5603560356c1b3c06d207070639c18fe85fa34a508264355235691aac0d5b06bd01b08c1e426485c9c36491b2c97ec46ab0357812ce06aa0360035f8e2542dad0d548d5a46afa35581ab606b006fb838381bd4101731950da606d7813d828441130493c1868637c3558368c196866bc3b9d164e3a5e0802841e041f05018318231790c5c8612238309ee13fd06e146e3a35581abc06aa0360035f823e4712a0a42324e387418c20bf431fe0802848a42442244911ec047c024e22368413418c118bc862e430811c1838124838c3d426ac2754169824e432780ca02c4a1a965fc20a2404d448f6a62406cb410051096084e13b50d560de5122c202f08134659a19710cb40cba0348033681a9617f00e0885b4844308b28bb897f082002244d0d208d26432d032ec19660cd703320204d124e844008b50ac64603a37390d581bf230e81a4a2efa2d9e24581c0a0cb406a42fe106644c2b832ec1a4c2d9e14ac89df1dd5048a44a98255c29d44354675c44402da42dad0c608c2603089050824526fe415f689470250853a824521288094814ea0c608c5e4317248310c220c9e06f3a31fd1ab6383a14ac89df04ef0782862f248310c280c260379235580d8c0d9204c584d4822b06f2d37b087024382235581abc06aa03791b9a85b5a18c10c5c920c464f02edc0de48de646ab01ab01b2406fa08058bf68de121bc91aac06c606c901c0809a88c5e430a1b2185b5a2d7c24188e0743822356c1abc06e806fd036581b8e04d44a56a571c17740b9345d31962852b22da918be8c0a0605830380f248f4b43ce23c49148e051a0282227c919e6865a19df0d260b69120c438121c111aac0d5e035503658c18c6e0c3d542dad371c8e06438221ab01abc0df206cb017d9174c135218bc862e4c6684898184c0c4f42fb226581be494ad43560d938200a295916d68ad60d9f83c1d366c851a02050209c11be05480da101801180c8be6055d86d90172686f2437a235581abc0d7a06eb01c080dd4090f457b218b90b102b7e16d69b5d46ab036480e0414ad42ef062e8200229591b5e1aeb078ba227c36880f3e452386d2c1026885a0459a199132b08cbb0655033ec52fc29591966865c432d032e819ee0d4b329304ca06230a1286fba37e9322e6b7217d6060046fba37e91aac0d5b035501bc80d9460c608029b0646ab01aa81ac60d6e0368837480de408264d7706c810df88dfa43560356c1b1c06ca07038135118bc8c2613170b6b43002301917cc0aba055d82e4d115609960a56a364d0d948d9643560356c1abc0dd706dd81c100a74862e491302eec15be085642420af685b5a1b181b240df7026a21801174c262e08028de646f521ab00d6006d206af86bb841342d7c180e8bab42a30ada86b581b181b3c0893329b18011bf504014276221484eb435b80da2045409d90b6b461302a4c17cc0ba605f3831791c0c86ac06b101ad8112c20fe1bee8dfa46ab0356c1aee06f2035f0381c244c047e121f19e80d67a395cc79c2dad0c609ab845ed02f6c1c9e0b87031d062dc0c5c9ac203002279c3bf437dd1bf48d5606ad81b000e0006be0c1e06430627c196867bc1005091486304c89a21e810f6043e043f020581036092b0497068f8349a186a0af0862a8091089124238069442434870247032381d0e088d5603560356c1abc0d7706c78376c1b1c0d9f06e70375c1ae40dbb03740365808fc9a6d431c0184435061a871c4d0813432d0cb383182279c0c00864833450b6b431822d7c1c4c89e7026a252b5117418e705dd0266d13169061027402ea8180e853a4649015880af48ada45878ab38318231fd0c401a674cc0852b471342dad0c608b5f07132279c09a894ad445d01801180c8ba605c9a262d177c0beb04dd014e90ca40b12456d22bbc559c29482764382d31868d5603811226831821bc91bcc8de746ab01ab01ab60d7a038101af01c1c0488462f218b923c811fa0c609a090d1a21bc91aac0702062f218b90c22062118ff15e10c66a12211224870247032381d11f4047006ab01ab01ab60d8f06d3036bc1bc40e1606cf81b681b7604f60d0e2279c7134324c63fc38f916d6863045af8680c18fe8a4f0310816b80a748a12465321489177410bf02fd02e4d0998897f137d0e0b4707235581ab6070206f398cd85b5a18440be80b4a062f2478c0e048e064af0862a81aac06ac0489218011b4c0daf06e70384c08e005624649a13d8151e053005c9a2ee8176e284a0802848a45b5a14c814d405380ca4221e810f6043e07278395c102c081b0713265f0315419ac4381238190e088d560356035781b1e0da606d7837481c160d8e06eb8384c1b2c04d44a56a66ed09940b93461302ea8098204f60cb30284d0c42664216d689ee0c47066c93302060045d30262d17d638fa0c6099a2063fa184419268b4a1c7d0b6b462f218b924348c260705a2e4d1aac05de06c914ad831821c091c0c870446ab01ab01abc0da60705836381b3e0d9604f7031fd09a8988e0c73817c84c5c2dad0c6098cd438121c111aac0d5e06f98382c1b2c0c7f4a56a263c099418d0172705fa05f9099b85b3a31bd26161a4216d686304379237991bce8d5603560356c1b240702036401b481c1c14ad462f218b90bbc0611063fa1884193c04ec133708fa024202b7c2be4656c63fc2b68603c2dad0c008bf205c9a3098151e2eae0c220e3e42fa1876852b2317d0cc48664432d032ec0d480cfb0bf8031bd1494297e16d689bb44dfa2e984c545fc052fc2dad0c6098f30c5b847c90d8086c246c3235581ab606b006fb8379c0e10121a45ed02f6c30043ffc1f960e5207b181f84316e192e0c89a647c8f9410050c608a73032b032bc18fe8e0b470721c211aac0d5b0358035e81ab40d8630d706c246c32356c0d600de7313d06f24a7623558a59435581ab606f2070398cd8a82986487ff83e7d0bd03bda1ffe073242f40e8e824521221122488f7023d011b82d2a127208028b6b46bd235f91aac0d5e035503658295a84d444c981328bf94356c6f3c10c8413412290c608a2e028c188f85b5a18c1181e0eb34c5b8c5e830a0c5e86c90357cbeac36ac280c29cc23f4405e11f4639617d40520137f0c4b05278284d0a748a3b09ed09064bc688b3831821bc91bce91e346ab0356c0e040e0e0317231790c40463611f4285a16d685c00318218e00be4626616d6862e4c5c8c5e888586008200a2449091088da047b882689060c0685b5a382d0e0c8d56035601c080d78062e462f211f9184c0c46172704014381238291aac06b0035501b001afe11f230d70401424522318118e243e1bee8dfa46ab0356c1c160e07243506c046c3235580d600702038412518384121a85b5a2ad90ab4854630510bf60c010d56023e11f6846f85570487c6191244c91f24b46070286af070487952185008e00c5e44ff238190d5836ae12268a56462fa28dc0a38599a1aac385a1856324e146e297e1c26324e12268a56462fa14501454297e1c14922b24890c7f461502d28649c1698649c32e8669c11284a5428dc088426ce16d48c5f45eb02f5c567c2b5cbf9c5424b4741b851b8e8d5606af0382c0e08486a2da615e10c2c8401862fa18c10b500b560637a190018fe8620194d15e92d1d0cfa14bf06624663a196819740cd7066997828489a317d0b440b460c218249d30688cd7464b819680cd006a00483a2b9c3154244d18be894e02d60241918de930b0cd111f20a84920585b5a609cc0d4382c1bf4415a12fe2e4e0ba82e4e1226980e18bf06ac1b3f14ad4bf104d48200229591026889b022c222cd13be221a153e2e4e1b8c86e446ad81ac01bf40d97299517fb1bf5062405f90ca6820022da914f615ba0b44605a0b280ab64200a1650c034244d18be8b460493a336d16ac0cbe06a70c6f82d102d18b33432f866dc35581ab60e0b06fd17f9855b25438151c209a0cb419a2120c847610270d5b1b8d08b3422d2226808840441209d0d5b0d9509df11670c07485f8c06852b2277cb6b412d01116117a15142ada172684c2104d0a56462fa1950195431be09148d9246cb235581abc06c006bf047c8093888f60911040145b5a25fc12fc0b9344cb08268331219910cb40cbb0352034982efa16d2080294ad426a2264c0980209a0802843604338826831823179281c118e0c010b2f2db10400422d222cd10560846102706620334176a85b523ffc1a0c0d330557a2ab90b982f1a16d48c5f45b902dcc637c100114ac8b6a47ff829d814ee0a7a053d82df81c6e0e3a0739839d81d9607a807bb03de81ef60f7f43e081f080808080b05b7816e82ec6075244b105ddcbc9c1a051a0e865a065d8335c0cd45e0a2f1c0b674349232e81a0c2aba2f182aba2436334e0d028d064683a196819740cbb066b81a480cd405b44489a241d120c849e04a709278489a317d16ae0b560493a2d1c637c295918be86540655014b818de86a446a721968197c066203340336c120e89064489a22cd08b484a6049d8927852b2317d11fc16280a0285b342eb45d4217960bc71727040145b5a5b88104c8d5f477921ac00bc805e606f50b938200a5cd42dc408264355235691aac0d5b06fb83838202e173b2c830913462fa335c0d4809274637a2d18182c4b7e25ba15d2155c93ff07b7a5cd116560b521ee505111de505700200a5b88104c86aa46aba35691aac06ac06ad835e81b1606c208f91717822701108493c2d5c493c295918be96d645a3819890cc8865a065d81a9019f60c6f464d8a5f8489a122914ac8aae4340a1a091a0c865a065b832e819ae0ce20677033cc1a3406a406658337c0cf00cc70349016d116ce85a80b6b2277813be0a57052d01e31131c097a0b768243908dc049c44a5814a0124e84ae449f8225c22c4317d11ce1087079fa281d0a0c89ea464b831bd168e06422abb086b1de5068146832196819740cd7066381a480b6896d616cf0d5f482316d38489a22cd2d98116a0d548d5a46ab0356c0e040e0e243508661de5094f049f89278aaaa5b111bce950546ad81b088f94576c2c4e1628022b05a2d2d2a12710200a244d0914962f46bd235ed0d7c8d7e4af0835580d580d5b06af01aa81b940e0b06e70375c1bfe06e806fd03658104c855c0b20a237c16ae0b5207b9223d80938893a0493a335d0cb4069002da21684b31435580e0418ba080286c04361235581ab60d7a06ad0244911be209a1aac1b020802848846bd235ed0d7c8d7e4af0835580d580d5b06af01aa81adc06c006c5037281c160dce06eb837fc0dd00dfa06cb0209911be055c0b20a2d5c16a40b5607b9259550cb4069002da2168424e2598a124e8c6f466da32f86a74100516be0552056d23bc90a9004d4457da1300083804c202b1247bc6174244d09148c5f431823ffc19ae0d0e034e01a90124e8c6f449d0190009388c7f4914a225c11548ace427085f8831823ffc16ce8690432d034380d380acb42b322fb8113e078c42fc227880c94060048f78c7f849d137f82442481411ce0f7245a902d9d22822c1a12c6295a14ac89630489a295916d68fff07792279c29648d560360054250d7c8d7e46ad835781bf40d960a56a1351098c04c804c98265812ee078c479fa2e4d13bc0a4705d30130412fe06004795a1e1117dc051a052fa33dd0cf88cfa433f21968196e0cba065f0335c19d60cea069b834181a4e09ca4557216d116ce894f04570249d09b48b470be115e102442542511e606c048cf835580e04486a1af48d7f46ab01ac01c160e0a2435040144af014e023e486c04361236191aac0d5b0358035e81b240df70381035680e10121a03e2256342b82209a08028b6b4a56a10a8132c121c156704014489a295916d68ef24a56a1351098c085302640264c132c09770487a1e311e7e8b934465811c013bc0a4704bf82e981e56878443002146817dc0a5f467ba19f119f4867e432d032dc19740cbe0333033ac19e6067806830349c139489f742ab22d9d129e0c1706290461008f0141a12268a5645b5a237c121e88e70779252b509a884c604bb825f8098004c203c223cad172689df028d02648177404ca03c6218011e7e8a4705ef0297d19ee867c467d219f90cb40cb7065d032f819e60ccb0675019e01a0c0d270283213690aac85b4449f8314811ae27de15ae0a8e0559a555d161e2b7e0c608b5f2411154c429c047c90d8086c246ab0356c1bce14ef1de5040142452295918be89630a82853842a448d5606bd01c080910891249028239c08dc08df07b9220991ab48d5b0361038380938921a023d01f111e7e861c0583a34691a36865a065b81a400d400d4a02da22d9d0c548b5303210c6f8200a1aa8104c88df048921af91afc8d5b06af037e81b2c0ef245b5a279c295a84d4460321308a62c1908192e31be16d6855a455b2154090e419082d24122909108912447991988200a12290de48de746f5235581ab606b006bd01b081abe04884489211b811be049c4479882682b804ffc155c8857294306480a450b6b46c9037dca65410050de48dea46ab01ac01af40d9206af8244909a8883b104d14d943792379d1aac0d5b0361047c829643bca16d694ac07792279c22fc14b246ab01b00298886be46bf2356c1abc0dfa06cb0301d180c94ad426a22e9817742e4e0802848a42442244911e60853046581271295a91250365236590f888d5b06af037e80e0811ed180d040146bd036480910885304f389a785b5a14e023e486c046ab03bc91b240df7026a2269d279a301e08028b6b4a3003dc927d6895e04b3814e023e486c04360a1b091b0c8d5603560356c0d600ef246bb035e81b2407020377035681ba60de7038401351134e8ade092881f1128f4082648a582658121e8b93426088e68200a295916d6883b04bf013080980090f43c222e4d1e5688fa04ef82648177c05de028d03cfd0f188b1245238227c0b500a5f42b3241a867bc295912c60913452b2317d1ffe0b520a1ca2d9d0d208d27432d032f80ccc0cd70687034680d3806a4033f01599160c858242530325811de89274637a17e1148e0a3a02710a5f82ad22ad9180c8c0742ee017485c9c35586fbc2d48281e906b16cf0a56462fa195019540cab0637a1f110d488d4a432d032dc0d020d16068d850711c1486b006bf8508910ae2aba0910891244738232c160c8b6215d50c5e43172304c0c30057445b1058286fba37e91aac0d5b03790382c1c0e47b616a42b2e0d548d5a46afa35581ab606b00381038381bd447b60ca80caa0637a1a910cb40681155d0913462fa1a051a0c865a065d0335c0d48069209f7816d116ce8b4602d10249d0b5831be12268a5644af812c0493c295916d693b5423e012211af486be46bf235fd1aac0d5b06af01ac01ba40ddb03790382c1bf40d96070502b7824a207c4465584f2c24e49271077921351134e8ba604cb0b93831822fb826100c7f4320049c408028a5649dd219680d200ef244b18269d16ce842a02d40b13862fa34380d480acb45ab0c6f852b248ec2488124f092881f111956133b49b884dcd17dc118709d384680603c100509148a5643182278817f6078c43db2258c26fc0c7f49c7820990d548d5a46ab0356c1af406c202442244911ec08cb0892849c8245241a415160ab64370a1b891b8e8d560356035780d800dce06bf02b1909108b4e047b049c862fa1928113e0ace46872343d0cb40cb7034803528222216d226ba13680f6d04014245237dd1bf48d5606ad81aa80d8006be24610401456b82ffd1bee8dfa46ab0356c0d540dc6041322a2c55b42dad0c60934544f10279c0bfc07b642fa02f9818fe8b93431202a7c0ab486e146e3a35581abc0d8f06f7035f8177e8488447d099785b5a1ed915ae0be6060322e4d1bf48a9f06ad837182ad4100516d686304938235e91af686be46bf235580d580d5b06af01aa81adc06c0036601b441b4c0daf06db036fc1ba40ddb06f1037cc0e000e160362036ac1c260dbb0374037e81b2c0826456f04bb82612130a063fa49c41de484d444d3a13081726862405df0b16832d06a488f792728982a18c1193c06500b150630463fa49c416d692f64298028f825e004f6058b22edc189c8bf642842263c7794122916be053a497802c4d12b62d7a16d685dc0aa3048a4318223e811ec0f3f44f701271127408da0957831fd0a4212c8496584ac896dc15d10b688d17465b86918489a295913fc0c934795a168418360574468b2345d0cb40cb7066b81a44124e895f0b690bfa0830814a829d44acc13fc0f2b460d847bc14ac86004649a276c13c404f202d081e310f08857445238146812c60d17452fa32dc33e418c10c8c094a444707b685b5a4aa024f212a205c9a2fc824e2301a16d68630431203278172690d124e50b6b493c82e4d17e4127109392295916be045604b184a48194c8530056d222381576252a12268a56431822d7c0b50065205b3a115015b4853a43482349d17d60a33032d032f80f0889ab066b819f813be04ec0493a297d14961e3216d6863042e00434424e4865002a88b1283002279c7794295909108912447d023d811960f3f492f83cad18360576492da345d0b440cb703488258c2da41005091488de046d91fe862fa15d91a2c8d17432d032dc0d4806a10637a186831542dad244418c20802848a4705a38390e108d5606ad81ac01af40d5a06c312308200a12290e048e0a46ab01ac00d5406c006bf92308200a12290de48de746f5235581ab606b006bd01b081abe048844892209911ec47ba1aac382e0d60047c20c50a5305ad04ae83088c9385b5a31790c5c8c26235d0c5e4317218800c440c7f43080b9382a30b93865d0cc785b5a18c118bc862e430883098231031fe241818020c60861106478afb88f6063086ab01b008f942dad18bc862e46131190857b215f10c8c2d3e0802848a42442244911ec046e046f81271104c86c246ad8d5a8705a467d1aac08f606bd048885f70418421b61e32091484b204b3849c82fa07b6846d049c88cb863086fba37e91aac0d5b07058381c18bc862e430891c1831821bc91bce8d5606ad837dc0e040e0e0300231790c5c8611232b11ce180d063046fba37e91aac0d5b03790382c1c0e463e0c608b5f08e021bc91bce8d5606ad8373c0e040e0e056d218b90be8062018ff0b6b4318246b4236a8d5606f70382c18fe85f205c9a18885dfc2dad16be0dcf038102b690c5c8be603110b9385b5a2d7c0c40118c43812381d1aac0d5b06f701ba0177e0ada45f30b93856b87b682452382d0e108d560358035e81b0c461a08dc12720c5c9194064f0c7f85b5a31790c5c861005db8b93862f24630191631fe16d68c5e431721744187e2e4e217e1eda0938846e12250c5f468d01a900b048b5318df0bbf17270e0b4383238391c1e870846ab01ab01ab60d5e0358035e81b2406dc06fb8362c0da406d806db8378c0df40da706f381b381b0c11540603a1805194e0cae06590299817dc07c442b5010050914914b02442242d221e058c04659139887d83019194e0cae0659029980f88856a08a02239c11ee047c079fa3dc90c380b5202c702c1d16ce91101a3504014245212211216858c0465844940938894b089a012b910a4433a12268b5f02d402d6d16ce8b2b034821a451ede865a065b8335c1a2e092745a30aea8489a317d127408db023703cad1ede8c1b02bb234591a2e865a065b8335c0d4806910493a2d9d0b6885ac02d10c6f832d069082442242d0b1808cb22150be717270913449d0236c08dc0f2b47b7a306c0aec8d16432d0335c1a1c092745672253c565c2dad17dc0bf708680242d0ad410d444a5843ac0f18905b0453814a0135604ea42640ef28489a295913bc089f0567234391a1e865a065b819880cd808b24493a11080f088beb0f6d0a56444f8277811668ace48350662832d0662886622fcc17268be60f6d040144298269c779417444ffc122916d68630424e2251c11b6053a427b0194417ec852a45db82ee828542dad0c608be602fa10508200a12291c16870846ab01ac00d700d86045da11790850422e080286fe483da1ac0085006ba117704014245237dd1bf486fe46ab0356c0d6006aa036001af80d74424a0802848a4705a38390e108d5606ad81ac00d700d7a06ad036181176845e4413220dc110e090b44ab049c82288242d128c127215a62b3a1226848a4473811e811f4049c47b9224e8160c85aa124f0c0748308c068245237dd1bf486fe46ab0356c0d6006c0035f01ae8121688bb422f2251808a2127208f412720d20865a1a1d0401441b820e812248ab646bf235786e3c35fc24442dad0c608bf302fd02e4d0be431fe16d68c07460322f9c17e62e4e16d686304603a301917ce0bea05c9a2fc863fc100112268ef203be10368200a2dad12fc097f200706b01bd504014705a38391aac0d5b06c90356809a889a744bf0264c41341001122687a803d70204d124e865c465d0cda859b03ec880bc12290c608d9246c9a1b291aac06ac06ad81b000da20e0b06cf835c81b761014080b814e90a500a52024e231fd11140bea045d227384dfc18c1195c065818ff048a4318228fc0a400530024e231fd114c05fa13b5040145b5a1351134e897e04bf8132013240b934413237a90d60357e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18116 22211 == neg 8 ||| pos 20 ||| pos 28 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 20 ||| pos 28 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18116 22211 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 40, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 3 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 10 (by decide))⟩⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 21 (by decide)), ⟨(sz.scStep1C 3 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩, ⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 8 1 (by decide)), ⟨(sz.scPropC 9 1 (by decide)), (sz.scIncC 10 2 (by decide))⟩⟩, ⟨(sz.scPropC 11 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scPropC 12 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 12 3 (by decide)), ⟨(sz.scPropC 13 2 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩, ⟨(sz.scPropC 14 2 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 15 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scPropC 16 2 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩, ⟨(sz.scPropC 17 2 (by decide)), ⟨(sz.scPropC 17 3 (by decide)), (sz.scIncC 18 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 18 4 (by decide)), ⟨(sz.scIncC 19 4 (by decide)), (sz.scPropC 19 4 (by decide))⟩⟩, ⟨(sz.scPropC 20 4 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 20 ||| pos 28 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b20 : f 20 = false) (b28 : f 28 = false) (b36 : f 36 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b48 : f 48 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 40, 56, 73, 76, 79, 97, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 20 ||| pos 28 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b28 b36 b38 b39 b48 b96 b103
