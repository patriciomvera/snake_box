import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 13087334531))) (.fork (leaf 9866141827) (.fork (leaf 13087367299) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81922811273347)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719709601923) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)))))) (.fork (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869320014209030) (.fork (leaf 79791760605869320014209028) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 118482109776547054372307076)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740957888517) (leaf 42333143932933)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 113810124955783))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)))))) (.fork (.fork (.fork (.fork (leaf 120295719821861886777966726) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 99516339626117) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011298504530632850) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 30238650327047)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671579275)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))))) (.fork (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811))) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 125132013540254747425161358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677893785) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))))) (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628003266567)))) (.fork (.fork (leaf 56628540137479) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217)))))) (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 97318121824421) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59927477723179))) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996532878)))))) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834773)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 31339638464533)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 134702322573461) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))) (.fork (.fork (.fork (leaf 65424767508503) (leaf 34638307680279)) (.fork (leaf 65424633258007) (.fork (leaf 65425170161687) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 100617327796375)))))) (.fork (.fork (.fork (.fork (leaf 135801968418983) (leaf 135801968418967)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 106115288719513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 64) (leaf 192)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 12953460897)))))) (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (leaf 46734412128261) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (leaf 56630151012359)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023109831) (.fork (leaf 127008023044231) (leaf 1646665))) (.fork (leaf 57730333745223) (.fork (leaf 57730333745221) (leaf 57730333745161)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 128106595147973) (.fork (leaf 128106595147913) (leaf 119310502109321))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 50033081294923) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59929625469003))) (.fork (leaf 59928551710733) (.fork (leaf 59929625468997) (leaf 100344827939109294114947140))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 121509793849541)))) (.fork (.fork (leaf 112713566560397) (leaf 130306155323589)) (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 130305886822541))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 61028197556239))) (.fork (leaf 61029271330887) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))))) (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 122609439695047) (leaf 131405532717255)))) (.fork (.fork (leaf 131406606491791) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803828366) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 114912858317001) (leaf 140244250521373594172883088)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 64327672078421))) (.fork (leaf 51133264076821) (.fork (leaf 64327403610181) (leaf 48933972254741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64327403610133) (leaf 64327672045637)) (.fork (leaf 51132995510293) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 122610110881943) (leaf 135804653068487)) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 53332287332425)))))) (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 136903761928345) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 53332555767885))) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 1826911)))) (.fork (.fork (leaf 69825498701903) (leaf 53332689936415)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599))))) (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538517150) (leaf 1843297)))) (.fork (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 53332555800609))) (.fork (leaf 53332555735073) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15369789603) (.fork (leaf 15504007363) (leaf 15504007331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 134706081079523) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643239)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))))) (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 140203773452463))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230478))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149311710749391465442033838) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856913489)))) (.fork (.fork (leaf 62129722695761) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))))) (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389300))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 69826975162423)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 66528440295513))) (.fork (leaf 66528306077785) (.fork (leaf 66528305946681) (leaf 66527500640313)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16846315707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 154147487882384119948886206)) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127)))))) (.fork (.fork (.fork (.fork (leaf 4292895) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4243755) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227385))))) (.fork (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (.fork (leaf 4292927) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4243787)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4309327)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047)))))) (.fork (.fork (.fork (.fork (leaf 4227433) (leaf 4260201)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4292991) (leaf 4325759)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4456839)))) (.fork (.fork (leaf 4505991) (.fork (leaf 4424073) (leaf 4424077))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4440499)))))) (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4522423)) (.fork (leaf 4555191) (.fork (leaf 4424129) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4440531) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4538839) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4407775) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4506087)))))) (.fork (.fork (.fork (.fork (leaf 4424169) (leaf 4424173)) (.fork (leaf 4407791) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 9663807499))) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11543863340) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))) (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 15771762704)))) (.fork (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))))) (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1990819) (leaf 16643981347)))))) (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 14698250284) (leaf 16308863020)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 14698266670) (.fork (leaf 16308879406) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 15772057652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 113261912113206) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13691740236) (leaf 13825957966))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))))) (.fork (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 14698512460) (leaf 136353133035596))) (.fork (leaf 14698528846) (.fork (leaf 16309141582) (leaf 136353267253326))))) (.fork (.fork (.fork (leaf 1925211) (leaf 1925339)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3b283afc0e7c0ece03b615c90adfc0fff6b94a16681d7c0e7b03b501d9014fc8eba1a9e15cec9f348856076b03b6dae8a851603b301d7916cf5ba21db687662b7815d01133d5cf61d760eda2b958ecf8767b58d476dc29f9192e0766076d03aec0ebc8ed60767b5cbcae56899e028e56df853fa14580a4856e251510ed725428760aa9803af80ed407642a9d875e847303aecae0a4f9a6b7f03af80ecc0edb43b503ffdae1e859a1caa24e5c4ac28764075d039ec1dac56f02b71d6e283b203ae81cf60ed62b781344daa160adb021c15b88d84429fd192e0525076d15bf81d7c0ed6adfb076aade9076603b5039ecadf056f20ec15557476b82db85bcf556e14fc8a8fab490ed703b25515853f2325c14740a3b27cd35ba515b72a6a4ac3534e9e2c4c6611ef219d9230b3c36173d3802ac6a0edb6b3183b5c1d9c0eda075d9500110ac54ba07ffa1d79aa7e859802cc955500b624f014677033f81a2c068e034c834fc1aac0d5a06af01b240dac06d8037081b940dd0287c053f22e9d0cb0d1e71c5182699134e897a2b3695aa81d8e897b026014ac4177485486b4f22f3c16fc05301802a47f02e8423e914fc8ed72b4594ac40a90d69e448d8296c1d8cae5c165420af823e229f9174e8658424435a4512be052e05dd2197917d405f602e3066e85d3a19610a62d3e2033313dc5802c100108f888fa45d3a19611ffe8ed728d6012f812fc0ec645dd2b97059500bcf0258076401234b00542062246c186c04e90673a12210cbc86741c3221a14093011da14fc8ba747ffb482c095c528c05dd2152117d404de189d0a7f47ffa1494148c0520076703b681d760ec743af23b19aa7e85992b1b22158aaa80400453f2e3d45a868694434aa1a591a5c86740675833b819de0ce7069781a941b7e0d3706af0343c728e392c68ba8233c0a908474445b813e40818897f142f0ed7aabd0a7f47ffa325c9ece8c06042b0bc310b30059903b421da51d9c0eda075d9586c0ebcd60c451f814881d8e8ec656a1a1a5919dc06d802d84ec8820022d9c9e02cf1627b213b2019dc08ee423b22699134e86e1020c010909e1010320ebca77b421a021b80dd48dd746ed21bb91bbe8dd603760376c1bbc06f0037d01c300e1c0714037f038580e22072c0ea00920cabd085b027b213b20134c89a744ad0256c095c0ec6489195724763c3b5c0ec2d5d6426e216c098b855cb2633131549ec84ec804d3225e814fecef40763a29dc11be144a0b604c66262a931709ec84ec804d32269d12f404ac2ae3227b913de8acf046f8b9ec23cc29fd0ba88ed72adc0b5a1111e053404e3247219de8054a030a03b1d570a289a08f884960244229fdab4c0ec76ad681d8913ce0a7b044f04ee853f225ec0a6c09a642a421a510a60b48214fe853c6f2d0a7e47ffa13c009e409e602a2015181d7e0ebb03b203af80ecc073e073d9557510ac4e0743b0a3b381db40eba2ac48e5509a260ecf6a93aa2a1fad43ffd1dae0adb13c029df5086a2fa503752375d1bb486ee46efa37580dd80ddb06ef01bc00e0c070c038901c381c2c0711039615594aa7454c742cc016640c4a076943b430de51dae2710226e8ec6853fa14900a4228a857e983b1916cf35520b6352c21db40eceaab10ed7056d9515aa035554a703ce5501d9eae44aa4d05b128f3115883b283b5c9f348c972a2b03ffd1d9e859a2a98b55150f5207e8139cd51783b203b5c1d7c4a93474d15452a9bd4f0d154c07a502d8d53782d8d538876b915013c0439eea8e43b5c0e9c0ef7077d01fa41fb752f215b7549e14fc8946054781d000f240f17078f81e540f19542eaa4954820ecc0ebea99107a903f409ce4aa2c1e560ec8551b03b303afa54843aeaa63c2d981e2e0791078fca9585afd4bf85b354bfa542ca95aa8783f799f3485b2021c07e5864b82d7c0fca8438a8ad0a7e44a302a380ecc54ed44cf03b580eca0fff475d046110d128d16433a033b80d280dae033b0366822b039780314acf8d10ac231c039f13e691d76075e52273453875d01d941dac54c92a69a9584a9ca073e9f350a7f464b814941db40ebb039f1536115f4397845fd12a551dae5053a80d0ed72a6aa2dba5494d14da8ad2a5614fe8741076f01e601e5c0f1a479329df8a02c85249f350b5fa8e354be1fff0ebf03b283b380e7c0ebb076b03b5c1db552f215b7010615b60c078083547903b354b7853fa149416dc74bea8e24e072a59a325dcef43b6da9540ecf453fb50190a2c0a46029281482a1f42158a93407b66a518dc18675a2de71e350a7f45fd1527962b2851661eb0a7f478d2931c0a4a9dfe14fe8fff5785a4561a7a40bfe030082fe81b2e8d9a529ca19d019dc0d3606ad8363c1a2c0699037082e99489c397a1a2a29e750a2c0a460292814806494078e478f28edc728e580e133c54672a3801d98a8e24cd0256eaa2a218e42b6e548429fd192e05242a3421828a8ac9d6542da148583b34a95853f229fd1ffe84f00279015100a8c5440464b81490a8aa545603b303b3d7ef0afb11fad075e856dd08f83b3011f10cb08fff6a2122b6c7ef085fe1009a365d1b34a539433a033b81b1e0d16037082e997576e0761d9eafa586f3076626920edb83af211f114fc865847ffb50bca84c85b802dc81d501e0c07e803fd01ee113cd424a14fc8fff43a501de00fb007e107b322798a6a266fe0ed80e7b270383ae851508fff43b314f490b30059928f30e28c602811582780a3b191d8e8cee16a1ae3d419fc0681034701a400d320d3f06ab035780dc239471c96346b1c96c1da80ec08a7e47ffa27980ed80a7e69ac14f781d7c53ed44a314fe1a77c3c7ea7dc53f569de874083b314fc1a7d6118459f0397883af23ae9a29c2db83af41d901d754faaa77a1dba1cf6076629e181d7916dc53bb053fae829bd3429f90cb0865a029d1d03875f029f9a6e653c1447302518a7a2874a03bc01f60337e915d6795386e6e0d040069e2a2058a7984309782306854687219d019dc0d9706df81b608cdc39ec0ecc370642d8b86e83b214ee50f228b6e119b0e13453fc29fd17f4e1362344537529be14e30a762876e525f14e169c554ea8489c53ac43a034e1474744610a6bd091214fc8a5a04ad14e402308244e053f3091122b08d9746cd2366d0ce80cee06778356c0d3206e1035101521728e04f61c11a84e99ee805a0174d0400423e210e810ee26fa1a6cd37a1a6f0400423e229f908a408a7741b26f954c5040c10e528e5646eb0376c0df406fe4e0f0d4646a3a19d019d60d9706df836bc8cdc345967be460214fc8a8e028e028bc0a34535b29b194d9ca6be8f9f478fad8d43e4493140e80874854ca8e8e83b723bad1ddca4be532b535d45fd521883af22dba12241e450f94b6350fa30fff4597816600b320e7b28f181d929a5c356d1abc867406770365c22b13c0614fcd292075f01da50ed08eba03b301d85a66084a004a302a382308875e690c2345916dc0cee2971236680e30915806eb142a40dd40dfa17c80ec7853f219611ffed2df03af3486116dc26f9028d14b890e308719438d238d91c6e8dd603760376c1bbc06f00375037e80e140e6f037c01c040e080e1a073b838bc1bee07360ea00428811ecb98957c8032b908cc34860763a31e8a5e80762429b025ec0a1c86a54353235390ce80ceb06770356c0d3006e0069f8152109b4052e294f0a7f44f394bbd0a92393b69e30401447d229fd0cb28552429a014d424a6891a4e99019851034089e7279057942bc21582475429f90a3852a3023e229f90cb0876943b421d980b6238a3180c1479822b04f01467701a041a2c069006ab035681abc06e1037294ac40a90d26e143e02b3c4e0c8ec6438c214b814b60dd6032f212210e42072402e31452116740466046782d6d191e3b1e08f88a7e45d3a19610a8050f84537029bc0910865e445b0e46079b02882134d076943b421d980b6251e608ac13c0519dc0cfe068b01a380d320d3f06ab035780dc251aca4df0a7e690b148dca4da851c075d5280853f216c460304f014677034581ab40d8e037093dd0a1f0cf9b9f2f076943b423af80ecc05b1180a0c060a3cc11582780a33b81a2c069906ad035780dc2517307632a1f1423429f914fe8eba03b4a1da11d7c076603b121d79a4308b6e137c8146814b4095a292803b1d14ee210015ac84288a4809d4046fd237580e30073402bc244de475429f9a498054848ae393f853f23ffd14de524245ff0180422b0a28c46cba812a0a2ce2389f2748e6420008f64237101590ad00c8e04cd4058853f342d432c429f90944094602a282a381d740ebe020023ffd23088689468b2345d0ce80cee0677833ec0d280d3606a3019d80d42069a04db1486112b41c0a44df21890110e84047105075e57bc0ec6853f23af8a4120eba03b314839128c48e00ebd520b03af22db9ae0429f90a38e35a1ffe8bfe0300947bc14fc8ba7432c21d791d74076605b709be417748ec646cba36690a340a5a033a033b81ab60dc7068b01b84828a11848a6b0a7e45d3a2398128c051c28f201d98177485b103672e1a53b650c2527042fe8181e10304394a1ca91cac8e5746eb01bb01bb60dde0717038e81c9c0731039a01c501c7c0725073d01bf80e7207110723842881d7c509303b301d901d74075e453f225180a38516f427c027b80b624f014677033f80d020d16034701a400d32069c069f835581ab40d5e036481b84a312b8d60200211f114fc8658426d146600a908538029c812210cbc845a02e093dc1124c8d0f4222233bc10b6082e71ed047c453f219610a5c0a5b032f212212a4085c604970e28c117438e967acae3a890dc11f114fc8a7f432c345cca2ec054842970296c0cbc848842e30e28ca2908466046781d891d8e8a77228750f8453f229b9c96429f914b43947287c0548853f219610cb28ec643b4a1da10b624f014677033f80d020d16034701a400d320d3f06ab035681abc06c9036c01b8471460b3a287901d89a25489ba28a38152114be50c0032f23b1d0cd40661431c8a1f0191ead4ea16c24de08f888fa453f219610cb28fff431082e5c9ee850f84537029bc0ba08488432f22e1c123608b61c07a19881234887f0330a2e180c2c089e061f02c590ae82cba0800847c453f229fd0ec2853204f3944341d8ed11742a013dd014dc0488445b0e460124c89a744170444847d229f914fe854868872246ca1fe091a453d8552a8820659853f229fd0cb28a0f053b81549a1f00548687f814c50cc40661543e02b3dd07c23e91236091a424e024ec50f80acf0b59047c432c33dd00ba08cdb049b0a768200211f114fcb8d6026d143681d8ed0e142a0014e09ee80488445b024990888885b041709a7853f229fd0cb285486868b431514f4e91608f88a7e5c34214d812f650c55c32227590934e26214fc8658432ca3ffd0a90d0c543310199870c88661462722e1dca8411f10cb0865e4298a23ee533c11f114fc8658452f829780cbc848842e30233c71dab62e71d30a6f2856a19d01a5e0dbf032f2e51d8605051619ee069406a313e156a1c29f9150c054502e7046110d12868a468b219d019d60cee067b81a501a8c06b106c301a980cec06c106cd0b50d9f053dea16dca3da9f2e85d048a71158853fa26780a48060a076b1414d15f4076a283f1421109e141361cf6501303b201db01d7c076686390a7e432ca3ffd165e059803b6039eca0a884f00278813c80ed2876243b0b3ea5843c1c5245b701c191c1c8dd6037601cb81cde06f2037c03868a0b88cbe030a910910ac015e7430f3696832ca1985886c8c3e030a0579d190e0568953107649f4b0fff6824213c00ed4504d42cc876883b603af80ecc0e7b03b2431c823e229f90cb0d00445979404c0b68076c280ba2518a05285b802dd13ec4207686c84364a33ac19dc0d87033e034380b6204004a4289a5c0f9888ba27aca1691509223ba1cf6076402d8852144d2e5022075f431c820022e9d154e055607e721f2916f61d6a445d01b213afe16929f4c074003ca83c7e7cfc29f91ffe84f1027901d890ec29c52438321c211bac0dde073781cd82144287c70850764053f23ffd9f64076a27db01db09f724fe84278813c80a840546073d81d981d740768475f01da50ec4c21e27f693e743af4175116dc4a6d42bc217ea7d1d3f5c9f76cfbe47ffa9dc90c200e7b218e33f789f4c1e4608008ba7618e215500aaa0ef71f9dcf6b820022e9d0cb08fff440b81d081dbe0baf02ed01ea11e9ea88353b92363d0d9286ca4308019d019dc0cef06df81b480db2065e43022deb87e701d441dff0a5e1f9e0ea686390fff42cc016643fa429f9151e0e7b03b64fa5a7d34fac853f21460146c07d557bb87cc82da02b3c81b215e20ec4cfa3610f396985b742a783b303afa542c1d850ec4c0e02187857983c883c5e542c48ed0b63352614de8c921dac4e0303b54f84853f225189e0291460ba10d9746cd2366d0d9c86740677033bc0cf20694069b035180d3206a2033c3882a7c104d183b213db476dc1001174e899f02100130008608bba4413c09a9c4a21345416a09f6027d13d98aaec11f114fcb9770cb10bea0c39040044932e4b847741db00ecd3da20cb08dbf0a91b85e875f039ee7b2d0d405d3c3aea7abc2e9d0db08cee034b036ec134e89a64653219490bd205f6444f0a7e44a308eb853f338109dfa8b67051d93d1014fc8fff654d01ed945f009e62780b31989e2c0cee036c01b849e10c01a0800847c47ffa2b6c9c0e39de662a9317095484c6602cc016649e2c4f00278f223ec9e4a4bcd045b023b911d6883f046ba341d0d0886740675836b80db806cc03704a5fa780a33b81b1c06d8037093c299e10486e08f8848843b033c0519dc06d8037093c20eb641a151a1c8688433a033b80cf20d9706df81b627814339d0ce80dae9e11047c447da7908673a19e10ce80679036e01b3a52fc36fa52fc19d97d3c3ffd180c4b8d9bf90fff42d813be10b324cc9780d4ec267038e7794906e55208f88a7e432c3384c0a90cece436e236e90ce80ceb06738341c0d4006a506cb836fc1b9c06aa06cf1383d0cb4063e11918100108f88ba747ffa1221242a21b503372e19408188c4605dd274940c640abe17ad0ca64329218c80c60063e063f228c834a234b90ce80cef06cb836fe54dc29f99d7c39de42a24d2487ffa2cbc0b30059a03b0229f91ffe89e60603028e898aa4c5c263303b5c1d760ece053fa3b3d0ed08eda03af21da59d3084a40ea0237e91bf686fe46eb01bb01bb607180392839189d348561473d0b3a1b83ce0ea71d82b3c9cc84e8a446f023d90df48df746eb037780e420724071b02cea7074100508f88a7e4208a1ba93a8e0dd60763a1be80e304e13047b2973c0aec8548423303b198d828a5b02970319c17be0488465332d190db8863e02e3019d019fe0d1e035283738729c850e50da819b909d4226a0800847c453f229fd174e8fff451f814881d8e8ec667098319c0a908ca6452d814b80db88dba436f212210ce80ceb06778339c0d4a0d9706df83738242a0d9e06971383d5a86b865031f019b91774a1b506230257c741010320802881a02b0811f114fe85d4432ca2b3c473cb817038c21c651c6c8dd60376037780e420e6f037901c041bee0b3a1d182246c088c04600244220ed11ee854c051f81488092ab7b602e101d850cc2ae80425d019202f0c29f914de0a6e264d4c4ba700865882ea22b3c473c8b5b5383217b00bf0431214fc8fff44f3076082d84e0084cf03aee6fdd326832f429f9151c0a8f26331184a6024c2f8200a29f914fe8fff6688a13c009e204f20547815100a8c4d4c4597816600b32059a031283b381db68ebe03b303b5c0ed40764075d03b680ed8076143b123b3d1cf6076843b4a16c09b1a075e45238f0303a804db04832a1ca50e54872c46eb01bb00de006f106f38377c9b22847c447d21048096a05610447020ed08b00462023003b1912348c67024b032990db88dba433a033ac0d12067e068d812210888471211f485d44e29303800e0c8e0e46eb01bb00dd40de6038101ca40de40e1a071d8393c9b2484b502b08223810768aee42bca23bc08c00568048d21785952e8b2645e904014208a1320089c05695c430401453fb35501d8c8521025a014c89ae41c52607001c191bac06ea06f301c788d84856102b0010452bce84c80227015a40854861e0597216a9b01410050cb290654304830380e528e56472ba1cb11bac0ddb06ef01bc00e0c070c0389039981c2c071106ef81355932004c80806a27bc0822841c138b227390cd031de11740c67237c043bd194c88eb632aa142a480c1db05c404d2c1db70d8f436421b250ce80ceb067701a241a3c06c006c3819f01a1c047c45bd8c2c10b38289b02442171498164d3202d22157a391c100108f8883f041f023ad126e8f720ecc4d2843d4933c881dc39ec1d740ebe03b2011f11ffebbfc45fd82ffc20808d9746cd294e50ce80cee1d5d8363c1a2c228c45d32171893b43af895343b3e96ac8adb03b603b6d0ed44cf4267f134001cf60400453f229fd0ec84cee440b01e2099f92a160e840edf99dd0e9b03be4cee828b0291c0a42076e4775a251816ce46f878230eaf03c34cee86c7a19d01b2e1040780d0400453f22e9d0ec84cd1425102518151c11844344a19d00d040d86266b22e780b9c4cd745538155808080b4742d22319c45fc3afa63341d981d7c4c6647671333d6a2d3296663d332e654c29fd148e2d69076bc31c9bafa1d982080914e85e905b02655ae5ed16f60d8f4364219d019d60d97033f035dc1b0e4cb8075f04101bafc100108f88ba747ffa2a9c0aaa05560202067190b48858043090123844341d981d7c047c432c2efb9826241021ffe8b2f02cc016640ecc0ed7263583af814fecc314523875e853f216f80c6005d06646214c00a90cc90065332d5c36e43ffd0c4810405025c3298200211f114fc8fff4244224d80a90852e263c219d00d620d86036e0329917fe104046cda33bc0d84059c485f040043600365c0b3810400653236e919d60d0606c382d1d0b4a8419117f0a7e45b3828ec1d7c4aa498b30689468b21a310ce80cee033c836b80db80d9a06e34a5f86ada357998a4357e979a4c0426179310a6194363d0d9286ca433a033b819de0d9706df836ec0db3297e08f88658432f21b811b8c8ceb033c81b180d1927ce08008c67237c022e84e208ca64475a1b711b74883f033a033ac086286a006a3810517f85301c1d9c0eda9499047c453f23ffd188e0bfb05ff8410145188d974366236691b36a76c433a033ac19dc0cef0358836181a3e0dcf068b01b08981a4c140244214ea60942df8116c43b20b8c066e6605819300b38169a08008415157f0400422e0239c6e1210c614fe8521051f0f8f832c23ffd0cb405be031810f7087be8cee034c834fc1abc0d8e036481b580db004da02e832fa517f6104046cba1b310ce80ceb036e036dc190ccd360800847c453f22e9d0cb08fff4653312b10db88dba433a033ac0d8006b206c381670171ca32405a3a12680a908415033302afd08628c4e42ea81081d52410010cb0cb8d25d7a19680b7c063021efa329989588cee036e236e91b1c06c9033a033ac0ba086c006c381670171ca32405a3a1695119e0415045d0e259084010c60800847c453f219618fca4938191aa1b711b748dbe433a033ac0cf20ce7034481a800d4a06c006df8361c0d1009eb032f28f7995588a6f02ce010803ad2043161d781221082a0b7e0b490a7e432c23ffd0c480bfb08202365d0d988d9a46cda9db10ce80ceb0677033bc0d0a0d4606c301b701b8e06800693834f80d4c0699037081a880d844b5d04f592d940cbcc7e5053791f753ad2489c1e0f0131509b5299e14fc85be031810ca50a80059c1e0f101b42d2c319c117406514475a1428333d1f967dbe8c920ed84ad4256b12b680ec84b4e07af83f7a54ac3ffd0b604b4a43010ecfa5a101e980fca3954780d0658432f28a3177fe36fe08008a7e45d3a3ffd0b344afa440b81298129c094f03d20201c101c05da1e74818a50c508c1b258fa1288128c05450547046110d128674067b833ec1a6c06b5036e0217c49ce0ae742ad3411832c32c509636866695c34ae42554ae0cc959eb244199f8ea8c2e9429f90a2c0a87051d81464146e4ae1078ba3cfd0f3cbaac453fa2be872f6902d255f0ccfc27340f375d17a3ce909680532043f8263c24aa273a08008ba7432c23ffd95348aa702aa01010101e32154a8881ad51adc86740677036fc0d9206d805d3217490c52866576310fff457d12afa56943ffd49104aa94308907b87ffa3f9d0b352ace0f5207e803f832a683fe4100108152ade0800840895754ace25678923831452ac432c411f114fc865847ffacd18667e0ba642e92170045fc35c70244219790c5085380a7abaa887ffa2c5c67984aa80c510409074fb2a6875bc1001102c077e654d078a87ef12a407f3d2ab50cd80cd608a585d28a7c0658853f229bc0c7c43e26d9e3cde1ffe87a8430d0c2d1008c33dd0cf88cfa433a033b819de0d9706df81b600dbd297e1ffe859a80df04c90bf90a7f453da3a09caa03b3d16bf2a4216bc260047ffb01050bfc06001009a365d1b34867406770363c1a2d014214fc8fff456d90c71165e059802cc83ae894988946054704611173c0689468b21a310ce80cee033c836b80db80d9a06e31297e530c3b6d0ec48761430502db82dde714a08008fff461b05481648c8846089926001ae0075e85d3a19611ffeb0a448200329994a6065e463d83358177485e6189d0ba7432c23ffd18be0cc605dd22f9c627429f992728bfa030501824181c106557d281ca50e548e56472ba1cb11bac06ec06ed837780de006fa038301c300e240e6606f381c380e2806fe070b01ce40e220ddf03b421da51db6c97c25112146414760a370763a1d79931c3b1a14fe8ba7432c23ffd93060ec664cd924ed93de065e46dfa1b810dc28dc6433a033ac19dc067906ad8363c1b5c06dc069f01b1887be868c0329218c818f447e51eb088a311d8e8c4e42fb1264993ee07626182029dc131e2e5e1cb104d5823e229f993e485381192451c853f215211376275e14fc8a7f45d3a19651ffe866a0330a299c937a89cf029c830d809b849c164e5218f818f649d1433a0356c1b5c054846272307c13760bba4366233ac1a4e0d3e731f0ba746cb836d81774b95a431911f7836c429f980c6065242a421b7114bc067406e70485433745d1c0ec284b4030a89c7853f21d89860849b103b0b264809680ec7426aa18f814de097a8fbb0a7f44dd026dc934e0ec7453b8263c09dc84d542273962853f218f814de40630329215210db88a5e033a03738242a3865862d0a7e432c23ffd0cb4066224c583b1d932486118727174703b0a100580fa29fe3a8028b857c0c5b08507827bc92768c7702df018c04e2c43dc0ec3065847ffb25ed92aa9747432d018461ca42d9e49dc29f90cb0c955432d014b80c620ca6436e236e91b7686740675833b80d4006c506df81a481a8e06e406af01b240a90c96245370496a209c29f9174e8ec7427b0421d095804d544c781d890a702fef492d02f3c667c100114fc8658649db1be092700c67045d112b1194cc3df632aa23ad107e06dc46770150014b64723433a01b840dd01215020a8197970cb1fe20ebca48377e944d2926d08ba23f2c90183b421da58ae0465323e803b1d91c80ec66496216c2481524850cb08fff64812319c18fc063e032f28a311b7e8bff75fb047c453f219611ffec90260318319c0ca286dc433a01a241a3c0d260352836fc1b9c065e45378e0640a90974703b0a296c81c00488490a89c190cdcb8651241a30d8bc7d238476dc100108f88a7e463391be00ca2c3df4475a23b90db88dba4677020fc119e06740675834588e46848843500351c08280a5b82d905d442b4015a40bc2c6c108a08729827c1237d192e4371543e35c0876da2b3c90908bdf02d8029f91ffec84b245d237580e0c07182428a2bb90af084b402ac8920d0ec2c8c703293227117fe0a6f45190400436e236f98ff08674033c811a00d4006a50344011d913d6042014370401453f22e9d0cb08fff4375038780e5209ef2434a25b80968041143b0a10789110301a6182214d8913886dc46dda19d019dc0d9706df81b60177490401ca9065e823e229f91ffe8652585222ffc188e0d97436623669451886740675833b81ab60dcf068b015210cdc8a5e5f570a7e47ffa1c2587a286f002ac838dc0af0a48363fc0194961488bff06238365d0d988d9b53b628a310ce80ceb0677829bc19ee0d8606e781b080862866e42ce011723fcc100514fec851470721c250dd806f0037c038981c6e0aee42bc215640ac2248342da81045083c47f80328a31780a088506453308c7853f21365135ec30444bd014da3eec19611ffe863e908105b0032c23ffd9056483c641a218f818fc065e5146236fd17feeffe8d820aee438c238dd1bac06f0038281c248aac10050ba8881a23f4826bd0e0cc3d146eb015809e5429f914fe85d447ffa25bc72c485e1420f01ca51cae8dd606ef01c180e240718038882bb90af089ef02ac8920d8fca47e9026c22a688608853623eea26188ff030a44329219451b2e86cc46cda2ffc188e0c5e033a033ac19de228c4282a36181b9e06c2022c019b90b380b9a0b49040045d3a1b711b74867406758339c0d800d9706c3810310b380bba422e018c82d3429f912f404c81ba947dd832c218f818fc065e514621b850c640cee87bf47d3433a01b70614886cc46cda33ac19de06a6035147d1835001a9413d61432141e472763bd91ea1099446c11cb111b28080288fa453fabe3915340acf057721c610e328dd6037601ba81bf4072103920389808228b3a23d92e59508e008c6123547ae573e8b379171e16ba11f48504450721440118c23a10b5d0a7f42ea219658f0c896f1cb131df00bc285690394a1ca91cac8dd603760376c0e000706038c039d81bce0714037f01ce409b08aee454f815400a940a9a028aa14490c94050122bc866182ea226bd0e0c870946eb01bc00e520e3702f0a1582361411c5cb14100514fe85d445dd815a0132c4766057721c611c6e8dd6037801ba81c4e0709026c226bd0a94096e0208a11c62e2c10050ac2475846eb01ba81bcc0721039201045167404710215232588e50665a08028a7f438001c180e3018cc026c226bd0af08a9f02a502a68192c473a4238811c00b50041156b42375d0dd80dee038a038f8113e0a2642caa1400160e0584092b0401464b014550e288715438b21bb01bbc06f006eb81c880de80e5f0393010451674042a42fe216502d743b198d7e075e638ec37682002103119ce8674067b81a14ff64175116ce46f82387a2eec132c33ba238691a711bac0e1e0713827b8192c14526774470c42b0c6ee82ea31c110ac046c142f0a13280e528dd68d390a7f61e891b1d0ad204ca0577213610e30854a06eb038781c4f19ea0d0a8688433a019e41b2e0dbf06df041006c88bc240ca546c4053fa38781c4e07290737827b88d9446e244cb013610a94144a14fc8a7f42ea219650bc284b8026ca15282e8e8a27452d031e8159e064a0577219850e328c2703760396c17bc8c5e19a6a22ea32ac1c250de00e378d8504014208a1ba91bac071805678aee8200b16842ea429fd11cc46ba454f8be68ea05197c1db6b960453fa11608d66854a5fef05d4634522eec0ad00996235302bb90e308dd60375038781c4e46778cf5040142b08319c0b60469c46eb01ba81c4e041142374696853fa381c0e0c04d844d7a27a825e429f90a24851544f7231e81c3c865146eb119550e0c0a5a0ba384d88200a17513a8e467942b081580082285e14265011b80e548e574376037780e28071104f70512a33b8b9c2337c100511f488ef046d011b80af284115a3507188c40029f91c3c09ee0513a144918f4097a04c781d8918ce05b0232f2194514b42d200db90b6e841f0c6702d80be991bac0e1e04f70289d18f40651436e2a2046dd429f98afa075e632403b19146e0a2e076da3b1d16dc266d841f0a7e632183b1d0a322f781db70a7f42ea21965172e45c417c7316dc153e055002a502a6813d4460143752375d1bb48ddf46eb01bb01bb606f006f581be80e000712038c038e81c9c0e5a073b01c501cbc0e7a039c81cb08c1e05e142b0025bc15dc89af45072141117bc856902880118808c20c2710872112086ea19860cb2856804cb10ea815dc857844d7a19850ac24603023c315cdbc8c23bc0a00144a0802c5d546eb01be80e24071822f4a15a0132c0aee42bc226bd0ac204114237011e10a000512438a21c550dd80dde06fd81bd17c0c17518bc845b0023c242a5cadc10050ba884620230810456f220569026502bb9135e85600280017850a24aba50e55040142ea2389c0e5245cb02f0a25bc135eb96642651acc8200a2658135e896e0208a11b8192c14560e0c8e0e43842d8251bac06ec06ef01ba81bcc0dfa0379037dc3a8111e614feaf8e454f827a88b4c09af450339608394a39590e588dd606ed81bc00de206fa037f0377e23c410050ba8899602651167d0ac20560211f040142ea22e5c8b1c05e1463b02f6872cc84620230810450dd48dd606f5838e81c9c044878f907294395239590e588dd603760376c0de006f1037d01c601bce06fe06ef8be200af2af8108f10a7e4473091bd14770dc611f485000288810a91136091a42e101255161e19a614fc85d4432ca215808701d654437810d4272686ea46eba37690ddc8ddf46eb01bb01bb60dde0378037bc0e0c070c0389039680e68070e072f038580e7207110396115008a948a36028c028ec1d8cc5071d8f4534618225d1d8a88a76c227c4379853f23b198a7c8a5a8a7b0b5e05b3948f845d08ee853f219610d0a8d0e433a033b81b7e0d5e188f065e823e229f90cb0c4e403b0a16c45166276c228d83b1914b408ba047721a151a1c8674067701a241b7e0d5e032f2152119b6053a093b05d0847d22e9d8a1809ef21bca410089588c5e031902ee917be39620282214190928231e0ba88659603601d8989f00edb48510990515d644ff02f0b0ea8191cc3520cb2863a04b78195117bc86450613866185d3a17510cb0865947ffa410089588c5e03190463417748bdf02f0ae5880ac00bde460d8309c189cc3060cc309ba02d890de5192e44dd07632bf4d388429fd87240532025a027bc0a08a3f3462f011608958c29811dd065847ffa19680cc44412460d81890198c0611030701998188c06650ba381da10ed28761624ea21583aca843509c9a1ba91bae8dda46efa37580dd80ddb037801c180e18070e070b01cb0894405b121bcad91187be86dc46df233b80ce80679068b0339c0d108f7a14fc8a36028c03b1987243b1e2b3840e0223bb124414fc84d9426c212d0096c0ec66188828b8763c1c191c1c870846eb01bb01bbc06ea06f301bc81cce0df7039b112080ebcc43648df0a7e4ea0111301db68519051b83b1d1d8ca8b857c08be2023c411f114fc8ba742ea22e5c8874075e621d9111d0e0c8e0e4384237580dd80dde0394838ec1c9e0e67039b111301db68ca6436e236ed0ce80cee03448365c1abc06c905dd215210ba08bdf049b0178509108560048d90f45170c088e162d0b6e1499a9be40af285600c790a7e426ca136138a404b604bd01d8986220ec7429b01521298a356e16bd08ee11cc443745af2706a20d437682ea219650e0c8e0e46eb01bb00e520e6f037901be01c3406616212215840ac005e1461d0321db01429fd15dcc3d142b4012d4111c27c104e7220ed0a68119214fcc3df4677035781b1c06c902a428c902e8429f986de88e621c3a325c16ce0a3b21e401da587e40768453f218c0872843df4ba381d8519dc40e0037290ca50a5c0ec6425a013651c1ca7b1456781bb015dc8e6702b00c77853f218c0872843df4ba3833b80dca4329429701da11d8c876157c722b3c81c007064577237580ac10f621b340dbb0820364499eb8e8056c889a301b8f05d4432ca1ca40e5c0e6f02f0b0ea8330c10050e0c870946eb01bc00dd40e370208a15a4577421583aca886f021a81ba91bae8dda43772377d0ed0876946eb01bb01bb60dde0378037bc0e0c070c0389039980e1c0e16038881cb21d34100108f88ce703448e1c8206415a018740996032485fc847d229fd0b7c4380076330e502e8e076161c9012d00a6409ef138b28fcd18ee88c7430a0249c4e7429f914bf0d3a14fe85d44ba381d8580d804b402990137009ac89c744cb239fa1bc221581db685b102df10e00516a3b1a14fc852e045d028d80c6c08ee61b80ccf943e148f83b421da586e23b6e170c05ca02c422c9c338ca1f2109c826837244e4c869e075e4200229f9174e85be03b421da51db68b6e137c899b473128ec6422c014b80c6c0ccf46e3a1b950ce80cee035001b000d480d6603620557582d8841a02f50abf9241c3488318016f88652b3d706e3a68c065341da18660867406cb836d82080076942d8018c00b7c433b0ba3908f03b0c29f9174e8fff452f8cf5c352c065046532313917ce051975570a7e46c30371c0ebc876961942297c0c60463a2e8e07614ace103803a8005795cc4b08ec0ab204580318016f85a7d020c818442a96180a2d788610b73608f88689068f034980d4ada5e09940996298505d44e292579d0e0c870845edb3de82d8876e821c10a9d710436b90cd48d2214fe84f40ec512db1a753552615d90bb816f60ba646c7a19d01b2e1040130001d79087042a71db70fff482022ffc17f60d9a4807397a91e582dec3ad4923106c7a1b210ce80ceb0344834780d7006c006cb836fc1b9c067e06bb8361c0dc842d8422e015788764100108f88a7e45d3a19610818c2c5032f2c97860020488429d0233882da093745dd21124178c05e47eb70a7e45d3a3ffd0c2027b705dd2f3610bc80530052f9f848200211f108a408a6040301018854442ad4eb521b2519dc067c0687010c447541db98554396a85510b6e854b0eba852f078a5336908dc53fc1e296aa005b50edd08560dc730a740f1485b44f0b0a7e451d82d9c11dcb9ff4d180685a1090dc1884968b172126a2d78851c843813c1ad45a12205d1c84ee0f27478dab515290a427f438321c211bac0dde073781cd82144e10a0ba884d9426c271486e0284b60aed22fd9402509cd3a80a66d181b424e847d229fd5ffe211e21272567081c042544375237691bac0ddb037d01c180e180e16047b2136538a408db046f0424d09b8091a42b5014d024c205784577a65950b0a1396080288fa5b80a1c211bbc0df7422742180f813c6f59e637a0a12024e4c8488b3ad5dfea33dd575419f214fe875e5bc92246dd04cf1bd16bc4221421c423ba0704234853fa16c0845ea66d17ffa84780aa0e16e0af2857842b0015a00ad2530a14fe87c047f5a3fbd13d4159c1383275000e308e37508f037580de006ea6e052d4542d809e0e10b41c611c6e8dd6037801ba80e53085e0b60efbe0e1276321e4e879443ccb0495383504c911cc043884070a7f5b048843056b208f64851011b8840c854a80bb2f9a026c226597cdd05c183fa41fe4820216c1251c5d1dfad411f114fc865847ffb05cc4dee8a5a20d5106b8836e05d142e922df81676059e20e3219d01a8c0dae20ee012211a2c868c5c1f033b80cf206a106e3013d80cbc89fb430d015053e5c1001174ec12c437021b850dc48ceb0677033bc1afc06760350836680d74416c457b012c80962176f4206217c0089249e608f8865843448359c0d700dbf06e7054e509108af6032f212640892385e5276056685d3a3ffd1b1e9d2a433a01888178c06b8057b135b82df105150ba2b34f0dc90fff42e209800832e85be031b105150c220dc7437326a584f6e0c4f433a033bc2ede8c370697834ea0b74100114fe8ba7432c3036d0cbc845e06dfa1b810dc286e2433a033ac19dc0cef068d036181b5c0d7e033b01b041b3406ba1c07b046017748af60220017c008189279422503b6d0ec4a66d027a28dc82d8048b87582e08a82d08b5e6e9b09b649d5416914fd0a7e44ff2d7dc4ffc14e927650598494704e208f8c14746dfa1b851b8c86740677019e41ab60d8f06cd01a300ba48ba6482009800170e0b7e137ba1221126c3819209b299b468be8df75086037781f4e87d4471b2706a0a2248ba09bc16fa093411f10cb085d245d322df80b7c065e42e3012211a2c8cee06cd041004c00d7021fd68fef47d7a237ddfcd04583af436694946a5394677048b9d46429f90cb08fff432f218680a749f2e0c6ce80614fe85d4432ca1c611c6cc0d946eb037780aa00729073781cd84b6232be16fc045e8223246d02d89039481cc410b821d0ba742f202f1caaecc0040ed0c1061db710404a3e2928d0b7c122e6771047c453f2325c0b68148514239031481b226970763222e84e0c07694913a363d0d9286740677033fc0d1206b8035f0365c1a1c0488457b023ad4a7e092f1890015210a5c7ade70b829fe1ab686b0433a019e41b2c48da0e308e3746eb01bc00dd4dc0e08f892210cb105d4438c238d91c6e8dd606ef01bc00df20721039201ca41cde0736038482ce821440caf426ca13614d62997614fc8a36028c30e3823e229f9094004a1025102518151c1393204ca3ae8091086894345234590d1886740675833b80cf20dae06e38373c1b340dc6082001d794c000a7f432c23ffd813684f40ba3a1d89495e24bc4627a18442a46d7025ffe3b6e18dc27fe1d74047c47ffa122129a48689468b21a31230006740677019e42e8e0dae06cd037180c52ae6f1e0601d79731636361db70bfa03050be9480e8407856a2bc06825a014c809aa898f0265361b853f21e650f1409466e0d08e6203889801dfa4efd116bcf01a1ffe85b280c9045c08630a7f44c7829dc09ac84b41cb1226dc0c3c277a0c0501061ab68d5e433a033b81b2e0dbb61490b36202b215a0191c099602bc24500eb44100522302f9b4208a37e90ac2450608f88a7e60252128409440e7b80850ba642e922df80b7c228c42e3039ec08f88eba09110a7e5fbc214580a8c0a8e02a082a1c1cf60eba1fe581da87ffa885603b20100114fc8ba7432c23ffd6e0c40045c3b0492023b20ba642e928f2c0c5286285e8b8464c0cca066c11dba17d017d43c46032f215c11b7e86e04370a10540ce80ceb0677010311a9e06a60350820fc769035f84517100241d9d00227c861e321db40760476da94f03af4f1bd4786b4ea06d7253d10ba486747f0d3ff81a7b211f1174ebff40cb1047c45d3a19617fa68906032e0ff911b5c86d8436ca19d019dc0cef03628365c1adc06ca05dd22b99785e174a174e8fff43142ff600ba48d8f4364a19d019dc0d9706b708ff45dd4be8c174e8fff43628365c8b7419611ffe91d905d328f2c0c52866514932f17823e22e9d0cb08fff42ea8fec0522e103b05d3217497f628c1f1fbaa18a50a520dae46d7a1b610ce80ceb06770c7f40cfc0d3706b70fe50573c1d91a7b43ffd7f208c1f0314a36b91b5e86d8436ca19d019d60cee067781a241ace067e069b835b80d94103b05d3217490ec8047c45d3ade5c63fa28ba02b8217a8157404e2424888879fc2a36b90db28674067781b2820760ba642e921d9063faf1be1ffe86294a808fe000ec8f1be08f8865842dc016e8207686c846758361d2104f0a00ed407647edb0ba747ffa307c0c52907b436c217a819dc9f0a14fc8ba747ffaf86909e004f1027902798151e054202a20fce50baa076503b02fd3d7d100ebf7eb50af715ff0ebb039f03b381dac0edb476b83b680ec285b61b0687421b2143ae81cf6075e5f63afcf00ce80d8f06d702e997e8414ff19072c8cd456c19610cb43c1a5f7421b554190a2b67d8e867406c7923b832c2fa2d0cb406621f62039ec7de0bf171f8fafa207e5a87797e573f2a07730cf31f9043aec0e7c0ece076b03b6d1d7e0ed7076d01d856c1ad90a7582ebf20ebc8400423e219611ffebf145f87848c5456c21580eca3f030ec10400423e219611ffebf074229022987822a4e04ffb234390c30066577e30ba747ffaf0817de2c83a1d76073e076703b581db68ebf076b83b681d7428a819e60fbd90b6c7422174e8fff43af2c27578408618474f3edb442b01d811d76073e03b283ae87dbcfae20800847c5f6f2229809023c115144a2e390d0a86740d8b3c205f63ac0c1075c1d810e7c0ebb03b283b381dac0edb475f83b5c1db40eba03b0aa2a07d9836427d97360d03af2fb1d0ce80d8f2a490ce703448a2b5e1042e9d16fe14d945d32363d0d92867406770365c1adc0bba42fa3234847d229fd0cb28ece076b03b6d1d7e0ed7076d03ae80ec28762545401d790ed2a0c71b06863290dd48dd746ed237580dd80ddb0717038180e1c0e7a039c842880cc2853e061f015490a68362b448d2337c0c8a0496044f024fd1d8e84661460b50c9f43a39ec1d74e9124d0c29fe0cb0be2e1f3ca36b90db28674067781a241b7e06ca032f22e990ba485c6449b040045d3a19611ffebe42114621979474c0dbf437021b851b8c8626433a033ac19dc067902fa033dc0d0a069106a301ad41b1e06a6033b01a840d180e7b02b822b995ff40ba642e922158082a05a202d0827fc0800be4444730d84010be8ece076da3afc1db40eba03b0220fc13d60a1a4a793c117c5f3b761e6d3e3d433a0363c1b4c3c150ba50ba747ffa1a241b2e0dce05dd230bc0cdcbc1542e30369d19d606c811268ba6980d875e832c23ffd7ac23e23031323099474c8da7466b833ac0d90174a0cb08dae436ca19d019de0dbf03650197919ae174a0800847c453f229fd174e865847ffaf3ed18f43dbb443b010f01cfc0e86074b03a6c0eaa0eaf03ad0101409040eb75eea0f7a4788c3d611e59018a11d4c8dae436ca19d019de0d9706df81b281774865e45f58335c18fe0ae642e921d2110ac04a004a3014807ac61d02174e865847ffa19687bc0062845f382ee97b801b32174e8dae436ca19d019de06be03628365c0d940bba5d0a816f9e2e42e9d1ffe85d51ee3a18380c528daf436ca33ac19de06e403650f0cde6c419611ffebdbf0314233580cbc86e04675a014836ca33bc0d940ab779ad0400423e229f914fe86585e902114408a408a60453811501cfe077003bc81df01e0e078603c402018080c047e03c52f4fd094009460543015140edc85251eac8f5e97b26b4ea0a80a36b90ce80dbf032f2335c16f62e7e7b2086d848453d89832c23ffd0c528628460f833584690d582174e8daf436c233ac19dc067e069b8361c0cf80887055b816990bcc3d5002db356c85d3a19611ffebc461eb0818a11b5cbd5f033a01ae01b2e0dbf057b02ee90cbc8beb063f8335c15ccb85e0777221580f0285b6046fa8f585d3af09c32c42e9d1b5c867406cb82ee917d6c8d20cb0865a1ea4a36b90ce806a506cb836d87874f536174e84e242573c2985d3a2ee90bec0a170c850ba747ffa18a50c508610030702f9c17748d97433a3c5b85d3a19611ffebd2a0314a18a147860cd605f38f4c50c1c061105dd24221b32419611ffe865e5146236fd183e06746ac1065846d721b650ce80cef06df81b28174c85d2466b93109e860f45d1b5c86d94a7a219d019de23f1120b114285d3a3ffd0c52862851e182f9c78de91d9060f818446e1e174a14fc8ba7432c23ffd094211844a69234590d188cd605f3833b80cf2152806cd03718242e18a6174e8fff475d0f3190baa0ab7073d8f21079c0bce90314a1838183e3cec1e73bc6f9a2f062202308e0d21b5cbc7e479711844344a1a290ce80ceb035a81ad190b48f6415ce86b5433a01a241b2e0dbf08c23a1287ffa16f893ac19611ffe8dae436c219d019dc0d6706b7015c1159c9eb7432d016f87866063403071a968200211f1174e8fff5e3e8f11879668b7b1a750c8d10ab43c8445cfa10e80878370f42c0217d06f1e35de1cf6f2ae174e8fff4f5ba5f7c0ce80bba46d72977823e22e9d1ffebc8348ec846005758124808c20f094174c85d25b830a43d47960b7e03142464c0910af1751e722fa8126c0498042b01b8119d606a602870f2290f188f365bd2bb76876703b6d1db4075e43b02dc7929e4e5e1d05c3ffd740e23400314a8179a40c81748c2416f9e3dc2e1858b4f1e11cfc0e8678bf0fff4a7a092200c5286111e37219d00d1211841b8336c8853f2363c6cc88b9f4250846110d148d164346233ac19dc06790363036681b8cd58e14fcbc4c4250bc5785c70b9f87ffa36b86ad686110c530e7b08c2253d00d12868a468b21a310ce80ceb0677019e5e1742e99741611d9073d8dc186da0db46174e865847ffa1ad51adc867406770365c1b7e06d805dd2b89832f43ffd0b7c06340307016950c5290771b0f0a7e432c21514199c2e9a158e2e3a1b1e06c606cd037186ac62e7e0bd4efea192ef01a19ac0be74519231c51e70ba7432c218c418ccc35a6084305f641d04004234011d90840285e0cb08fff432d019940c38189a0cb08fff432d019b0833c100108f884520453023ac3b7437e90dfcb03606eb0376c605a1ef20ed40a7e5dfe22a3c1cf60764075d3a1f833a018c917744b3420041d901d74efbe10be2b9e08700b3602da82b3c666cb7104832a4278ea0433b80db0189a1cf60a7e45d3a1961763c3b0b11e58ed2077aab9685cbda15080a8c0d8f4364ac2f40ce80cee129c836fc1b9c0dbb032f2329970ca063217750a7e5de52363d0d9086c957a6219d019d60cee02a30365dd96429f91ffe8ba642e922de816fc0b871d8c248550dc286740677036980db80d9a1d94818a10c52b60b1cef2decd185c0c1b1af5a14580a3209ba08c98bd3d77500ecf421c0edd87748ee3e080288fa443d021ed731423e914fe8659452b014b01f6c07e007e303ee91f7687d047c3216d4166c0acf027a0263c62b489de4832a8b7c38743b3814fe85b51dc20eda51e1c078903c021e091dd4bb7d1ddf0a7f43fc83fdc1fd487f643e321f59166c0acf027a029dc131e315a505310658200a29fd0ba884a902550255c0f408f3b446f813d014ee05124aee04d5853fa16d41dae3b5d454f813d01f1c07c443e2a1f05166c371072fb0762453fa17510cb2bb4f462d0316c1fdc87ce47d72b9b114ee098f126b1d408763a29fd14ee098f1b048829820ca633214fc8ba747ffae910766a85460314218a55e9834db523f2d2050ce80c1f035a81b70476e8be702fa3a749d39017494a720d8f436421b250ce80ceb0677036fc1b4e0dbb749b0a7e45d3a3ffd09e4054606532c2910c640bba461302f9c313429f90c6005be1a6da2e990a8ce89a14fc865847ffa197919ae066c0314215180ca4b0bd036e22e990ce8e0fe14fc8ba7432c2e8947582361842a301949194c86300319019790b880c7b5fbb067445dd0400453f22e9d0cb08fff5d56a151075ac05d2529c8363d0d9086c9433a033ac19dc0ce7035c01af80d800d8706b702bd80b383ad71d5d82ee90cbcb85e455b818680ac80ae74313210310bcc08270b4d2e571fff0400432c23ffd0b8805c5032f2a36445bc05be1d5da2e990c300ac706c7a2b990ae0867402ae01ae00d7c377b08190dbf46e3219d00cf20d8f0346383485d3a16f8174c8d8f4364219d019d606c006cb8361c0dc8059c05dd2908093a4de81b1a43af9d4b419610cb4063048ff0d3e036301b54485809d60c390658585e81979174ca3114370219d019d606b5036e01ad0194c8ace605f047c432c2e9857514a01346cba36690ce80cee06c7834580dc2e07e1db68a7e45d3a19611ffea3cb1d39215186c68b4db4314218a50b7c066c060f88a3148fc8be702fa019d00d6a06dc02b8216843284e9b8174c86c95cd2b0bd85d3a19610b7c0b7e090aa19d00d6a06dc0653219490c6405a1066bba47853f217494a720d8f436421b250d94a013033a033ac19dc0cef06df8369c1b7606d91d2721518749a3b6e22eed8d20cb0b0a44653218c00c64323d0cbd228c45f5857083310661820022dec0ab40ba646c7a1b210d9286740675833b819ce06c006c3835b80b3805a442b822b9d104e042108190dfa7437397b45bd815681b1e86c8433a033ac0d700d77508722ff0d9306dc46dda19d019dc06890364b834853f2128409440a8e731708fa51d0823e91bf407241bc6891a87ffa1860158e164216be348151e5917785c7819105abc3bad14b4e08e16bed54a0948e0360948dfca082a2f5a1ffe8c2655a728e991b4e8c2f6f1f0a7e59e68fff85d3a19611ffeb9e705d32174945fc39ed433a036b80db80629431421949194c8cc605f381799487c19611b2e0dbf032f2331c22be926e0cb08d8f43652a0940ce80cef06cb836fc0db2a03a14fc8ba747ffae6887396903b43dc21b250d948a3a0677033bc1b7606d90329232990c508be703192ff48200211f114fc865847ffad548737c8452022a012041dccb559051d39b5823e229f90cb08fff43b0228e869bc84821cd382e990ba485be117f019791b7e86e0433a033ac1b5c23094363018a16f409e7e0d92af4c4677018c01b76329a08f88fff46030585517fe0bfb03a281ee01dcc0d9746cd294e50ce80cee06c783458174c8b7e02df2fac82002275d13b48846098d047c517504888200a23dd247e86fa46fba15841bac0dde0375038d8082285690af108df0567b33682d8109485d32bebc2e94e5cc8c2416f816fc065e429d04888344a34590d1886740677019e41b5c0d9a06e338d985bd949882b4057887ffa1665bafce5803b4c29fd5f1c8a9a72b70401484b85d49241823dd159e371011ef8df79b1009af85d3a3ffd0baa0c1f0643230d862743ffd0b343b3e186c0c1f189d064506170671823e229f90a908a5b029701221242a24de14fc865844ad0e1cc703289b605378c90032f429f914b4388e70330c3e45a10401447d229fd0cb28a7b029f024690cc285c2030a819a5092a863868af08260889362e7211047c453f2122108b40a5b1c8c0e40912bc095f08918269921d68694434aa29bc0ce80ceb092d019f81a36ad3e14fc8658490da216c19ce8676433a033b819f60d1a06ad81b840888092642a421705c1ac29f90cb08a6e1c76a15210b8cdc1214fc89a7434aa1a591a5c8ceb0677033bc1a8e0d5e068789f5027e434b84d3c1a251a2c8674067701a500cec17c6490dad42853f229b8119e24de2998339e08008a7e432c22699134e84764342a19d019ce0d1e06df819790a740548449ba749506743ffd0b32386f29a505b118068e28c716c04005c660486c2f8c89a644ada0cf853f22e9d0cb08fff4673a19d90cf086740677019e41ab60dc7037081b380a908539032f216f80c220c4e4667a1864bff429f9174e865847ffa297c713804d14be3225f80cec86784677019e40dc206ce032f22ee9186c0c1f600b06944697219d019de0ce703448343d80343ffd095c04de08c68c4e84d32e0604eb41a800d4ac0a6080089a6505a8285d4638083f6ef50d5b4357235790ce80ceb06770339c1a5e06a0069b8351c0d2c040044ad01345413209a742062209c104c382344df213d912f626da1ffe859a0924302e9c388a7e822c8488829b025ec8b54d448314c29f922b0851c186921b392238486e14fc897b029b10eb970a0fff853f219611abc06c902a4233382e8419613a503ffe09e8cd2e0ba886595a2fab7190df486fc4e08215a81bac06f002f0a39bc1cdc06382b3d384442a8875011bf48dff46eb01bc00e68073a6ebd05d452de0659832ca5bbd6eba5e2a16fc485614fc86584344a1a310ce8067906ad8371870328a6f0cbd382608f9047c432c23ffd4796062943142e0700c22061a032f236fd0ce80d8f05d32174916fc456612b413f2174c85d242df1d3485d3216f816fc48461ffe8629430898888e918a7e99a704008200a1ca50e588dd6037801c601bbe11970aed0a7e452f11c4875f83b381d9e8ed7076d01d856e3c05d45bfa01da16c68888f02d803b6d5b8ca11e1ba6215a8206005601a2fa70416e2e85ee0230101b9b828dd7dae0411f123b2118002442dbf41d7e37bc076703b3d1dae0eda053f2def86faa076843b4ad7016e988acf059b0decd1474051902d80dc6c0ec08ec751e58c569bab411f1174e865847ffade8138d085c506d7216f80ce8153946b381ae00d7c0dbf06e70126415ec065e430d019b9163c8beb4f550a7e5bd70fff853fa14580a4a0522051f8decdbd9429f91d8eb7af1d8d05b06a850a7e47cf23ebd14b470466e0a06120816a2dec6aa48dae46d7ade0c2e8c3afdbca429fd148e0525079b2d3783d843ffd0c528c1f07ffa18a50c508611030d018611464de5423e423682894de30a9141cf81d760ed66f1d046e046d2d68883b862883b2b777846d85ac85d3a3ffd174cb3cc02e0818a50c5097df060f906c833a033ac242a86b806bb81b9014be0af731ef0af637af040042062420c218429fd1d9c0ecf476b83b686ea68551054f075011bf486fe46ffa37581bb606f0038301cd01bb40e56039d0dd546ebc0edb5bae216c1aa94a39032cc5c3c657cd3780b6007605b1128f2c3b1811930ec51065081837199b9eb751829b07629ba62dc146aa4b71e02d835c087ffadc78423c28ab45ef815a85b8c0edb42d80d36d6c44a3cb02df018a5183ea43e14fcb71b1b8f0dca01db6b4de02d801d816aa436225b0c0cf694796076843b4a146423260acf059b03b1d62b41d8a5b8cb45f4a4288380382086fa431c037583fd685a956fd0a7f452381495b8ccdc40181e07605a6f0edb8200a1be91bee8dd606ef01ba81c6c576e6e1029fe174e865847ffa2ee94518a9011b2f083e126f0a4751c108de67b705b16df70afa5ce3052e0cbd07290384810050ba884d8544f84d986ada475c6afcd5486a8036d448ec82e990ba48b8709240db541dae36d644cf03aec1d7e073e07670db781d9ea8a803b283b581db40edb43050cc84641e8674120aa21599e3c29fd0a9c04f4075d83b3d0eca0edb4305334b9b6387609456a71783b0a3afc1d76db426c683c6e1d9c073e053fadb1913d40760475f0db1c6c681d7a2462cd56174e8fff5b2183af86cc285d502f101d796a8023cb0907018a50c50b537060d81838185c0ed71b328cd59133c36ad43b28d9ac1dacda860cb085d251e7219b00dc08dc64675819e40daa068c030e2cd619d74363d667e0674036a018710cd432111b3ba3b686d2c3b3e2f1e122208028a7f432ca1da50ed08edb545401d89166c15e7524e213240ad00706470721c251bac06ec037801ba80e3c072e0737839dc1c6e05fc48510198515dc8ca7029aa4c39ab62d9c00ed28768545401d89166c99ca0ba88659462d03ff951505bb610ac2f6d076b0d5b161e428a84eff345e244f0d8f06d70d9805d34d96db20c19611ffe8629431421995b1dc2e9d0cb08fff46c7a1b250d94a340433a033b819de0ce703600365c1adc06d905dd218a50c5085f4033281d796bdea8ad15cd2f2d14fd0ebe6c6920c76c6d0fff45d328f2c0b7c0629431428e990cb0865a033608d002e9416d9a68c2db94cacd8891ffea3cb0314a18a16bd6d8b20800883e113505b61db708fa453fa19650a920534029a824690cc285ca0ce30ebb039f361f850f8a0783b283b581d9c0ebf6bed0411426e022384e3419611ffeb45e19e605555174c8629433297df853fa14940a443e7a3a80a0c70ec30a7e451bb3da838321c211bac0dde0375037e81beea62e080285d4437501ca40e5c041142f0a419415ae09970bf909eb33e10a2e09ed0fff5aa1a2b6c4796062943142d7adaf6c16706b76d61e1dae35d66bb906585aa12d36d0b7c2f4c123f21749479c8674033601b810db823a64675836ddad04d7606bb235af6b0f35af6b7705be05bf35d4853fa149476dc11f16b928dbf46e3219d00cf20d8f034601749091085c56b8106585ae1865e86d721b650ce80cef47890fff43142186814fe8edb476d01da53a5ebffa1ffe8ba64a7a0363d0d908629433a033ac1b7e0d871acf0908119ecd68850c40fff45d32174916fc121542ce219d00d828dae067709274314416f850c42e9a14fc851949050400432c23ffd0b7c0ba64a7a0363d0d9086c94314a18a10ce80ceb067701838198c0d9703590361c1adc243a45a3a209c55fc19611ffeb56b433a036fc6af485be05d3253d00d90862946758331900acd5d90db294f44677a3c585d3a3ffd0c52862851e721b2146808ceb05e7017994bc43ae9aa1c19611ffe8d8606d70d5810c5285be066305a587ffa18a124d09e7e174e8fff46c3036981b5c06295aaa0c2683642bd3119d605be0318201582f302f382d342dec69d42e9a14fc8a3b0475a1a151a1c8688433a033b80cf20d9706df81b601b7c47c26a6cd4fa69b68b7b67b50a7e451db3da853f2d4ed128c1d7a0ebc8ecf45b304838515ad3da14fc8a7f47ffa239869f484a005470461129a48689468b21a310ce80cee033c81ad41b5c06dc06cd037180c5291f0093403b6d0a4a35121a29a5d1c6a2c0eda076b8d44c3b0c2158272e8b5f2095350f1d9f0ba7432c28ec47ffc2d7c69fe34d268a708fa453fa196514f6049e049f0154913be853504bd019850a1c8c7a0ce3065847ffa2dec0c20116f29db34f3442b0bc304ac28b5f1a4208f65a40c1d8569903b3e14fe865944e3227390aa484dc430a958085d3a19611ffe8d8f4365219d019de0d9706df81b640c52a3b10c5105b01a6da2deda2b43ffd174c94f406c7a18a50c50867406cb836fd7954831c51be28de047b223dd080288fa446d82378290a843e08008a7e453fa2e9d1ffe8b5f1a410d21069028d8f436421b2947b286740675833bc1a4c06a506cb836fc1a8e06d90314a18a15cde2f2a03b02291c2e8e0eda03b123b5c1db6a0c70ea00a37c4df228de0e2923b1911ec88f7438321c212dde8466022c037581bbc0c7a0375039bc0e6c28b80851032bd1d8e8c5e05170d225267e842005f504c585d3a27fd179ec0ca111e088e08cb0b7b0a7a23c384cf346885d3a3ffd0ba48ba642df02df85e2e9215433a01ad41b4c0dae0314a18a1184ca3ce42ea82f380dc085704675816380d68a2ea1bac04603ad72f0b45af8c0b919ce86765919a19d019dc0d8f493b14854b5d0d8f4365219d019de0d9706df81b64934420e84bbc29f91474cf6a17f49dea14fc8fff425002a180a8a0a8e08c221a250d148d164346219d019d60cee033c833dc0d280d460358836181b4c0dae036e01a980cec06c106cd0371868208bfa0314218a56860885619f18760853fa2e9d1db40ed703b02cf8d46380ecf48f803b6d0a4a10304394a39590e588dd606ed81bc00df406fe06ef8a2e011eca5a00763a11981d8cb3ea05dd22f9c17d4143a681e1962681a1d8246128cc6194d0fff48ac018a10c52917719f1a215846380ed70200229fd174e865848f803b681db68525132883b1967d40bba461322f9c17d405be0663082d408608abf041f855750a1c04580763a843047bc1001174e85e605e78826413fe88be08190ba744d3a8e588db43459451445621bac0dde039b2933846dad6897892bdad47e251ea14fc865847ffa1b711b7486740675836fc0dc8065e452fa4e1836ca451caac4339c1b2e115866ab1d6a091d848d90ed08769433a02cd80d0a05b4145b82b3c1d8cb336445d01198475c3ffd16ce104045fd82ffc0ba48d9a5146233b81a2cc97a67583b3e16bcbdb60b620ba7432c23ffd0ba48b87192f019791b7e86e04370a1b890ce80ceb0677033bc0d0a06a906ad836181b5c0d3e035301b181b6e06c1034d018a10c5284da030c830dc231a8bce02f30cd59133c1747076b81cf80eca337d442b03aec1d7e2f0d545433218200211f114fc8b8e521608c900c800ed61800816701db4073e024c027590b4c897a022c011701174040c42988cd500a908516075d813611c1c86ec07130cd7866a23b6e11f4865942950295c1ef6a3f30f930ecf587901d812436bc2e14fc85180261050e98b6a16d13e4433ac364420f8226429f914761946666e174743b121d9848da464e0cb086894346219d00cf20dae06e33338832c2363d0d9486740677836fc0db232440cbd0766666905784b90071893aa0cc790d128d16433a033b81b1e0d9a05d32410014fc86584ba3a1d891d9eb32119622297c0ccacbc214fc8a36028c3309853f219611ffeb2f742a0828ec146c0518198385d1d0ec48ecf5984a363d0ce80dbf06e701979186c325e1276325a82e922e1d8b6c3ffd2e8e87624308854911b1e86c84365219d019d60cef06cb836fc0dc806d912578c4f853f23ffd2e8e87625953a184414be32d519758cb952a4891484f6f147c48202365d4a72867406adb24a853f23ffd2ede9524436421b291b2c8ceb0677819e41a6e06d90358093a9189e84e80a910a7e47ffa1a251a2c86740677034d81ab60d8f06d7036680a90a7a40627a9edc09d024ea2edf0a7e45d3a19611ffeb2a74344a1a291a2c868c433a033ac19dc067906ad8363c1b5c0d3e06cd037184f482013032f230d80a720c4f592d2152113760be6648d047c45d3a19611ffeb26c032f236fd0dc086e1433a033ac19dc0685069b0356c1b1e0dae069f01a980d8c0db7033b01a841b340ba642e92bc354f4828ad05c383b3d64ea325a4bb7a1888186e05e5193fa12440924138a08f88a7e4244219004648049802a42296813d6212062db047c45d3a3ffd17cc06191800812210934093613b70a7e45d3a3ffd186c053919072c94464b8325a42f88c9780ba4866e4bf00d8f823e21719472c804d223aa2b61ffe976f460f8313d1b5c86d9433a033bc60028f1208f88fff482022fec17fe2fe917d5a539823e229f90cb085c1475b0a7e429c89d7853f23ffd09e20c360c510a7e47ffa13c9265c29f90cb08fff432d033580c50862642790c2697970a7e82ad0570823e22e9d0cb08fff4673a33a90cec86740675833b80d6a0d8f06d3036b80d680d16037082e990ba486264332819790b8c05c4024421700184c85d505e70a2e82b841001174e8aa702aa0570876da1828767c8fc520b429f91ffeb127428b01518150e051c051d828d80a30315205d32174916f40b8718fe22fe98a9c2dfca6d43b5c63d00f67079b03dd80f6a0ee703dc83ddd0f62b19703db216d024761d6a07b7a3db94efe0acf059b2845875f8100511f4b1cc42070207810f4087e048b83ad80eb8874947ffa323c632e075042da091b424761d6a0627a3a9d0ea48c1b056782cd82926920f0b1308fa432cac6290918052a052b0295c1dec0fb607e301f910fa087c958cb82e9d0ba88fff43ee2323c0b68319f431d091b4247612364eb5018a1189e8fbb433a03ee9178c0acf036802cd80c08949345ef837580bc287180396215e10de00ddf3acb27b9432b21cd11bac06ea071381ca45186289a1ffea46d091b275a8236a0628433a033ec1a6c06b50b0bac1d049ce9d52080288fa453fac5b9103e0455022b022b8115e0916077d01e241e2c8eef43bb2c5581dfc85b406478b97016b485144513a1c91132c054906eb09f295cd4c5611d9c0eda076b03b6d1d8e8ec6453faa2d40b680c8f145baa0100aa025cb439a2375824761493456787698d85857882da277f83b303b3d1ffe8ebe13aa091b431442e9d1ffe8d8f4364a1b290ce80cee06778365c1b7e0d6e036901b640c508c4f45fd02f18627c85d9183a0604875f09d501d9e8ebf075d83b381dae0eda03b021cf80eca0ed618982a1f13bfc3ffd1db68ec6545ba5d1d0c240611143904855299cc094613a30bf0767a1d981d7c30b0623b040042113077829c854898690c4641d7e0765622d0ba7432c2c3847ffc29fd1ffeb0f94278015380c508c4f45fd03b581ffe8ece076b83b681db6876043b4a16d02e8e8acf1423818480ed08b361459815e161ce071847632375938243b381dac0ebb1879876085230c3a03d8cc3c50c143b6e1dae0eda145403b6d0e7c05b414238a2dc1d8ca8b3091b222e80ce8068511dd0ec657bb8ec798682363d0ce80d9706df8410061488626465321798198c0bba463d865e8330a18e432a4c28d615e94e6174c85d2584f01961618a2f0d4342a19d01b2e125a466bb0a4832c2345941d68cee066b8366985241b7140bac0f20cb08d8f4364a19d019dc0dbf06dd8197919ae194a0cb08fff4bf3a1841490ca2cc91dc29f91ffe89e61851a47741b2e8d9a433a033b80d0a0d165e1b10400ca50a7e47ffa267813cc11585e17307c08f90400583fa1a250d148d16433a033ac19dc0685035a8363c0d6806760477211d960e80ba6584309d5015ce8ae6420c8109420641001174e880e02ed048ec159c05a20ae33042183a03af983aca3a109300674023b28fe8687411f1125c225e60e0c18208008ba74553815502b8c29f9174e865847ffa9d5015ce86284313213c8179c28b305d32bc3515fc0665119c0686945985d285d3a9d5015ce8ae6582c217d00b1cc132174e86584573a2b990be8304c4336018710da8867403428363d786c1001174e85d2529c88a251b1e8bba4212819d0157444e21adc8d6f4677033bc0d920d0f60390dbb46df233b80cf206c90344301c837f256711bb60e5620cb069206a3b000833a28e882d08570918e30288383037681cac10653b1909eb142f0fff42cd0301d786436b90db086d9433a033b819de0689068701b285e1a174a515abc3609b0a8c309b30d8f5459a19d019ce486e1a6c8d37433a033ac19ce06890343300686d721b610ce80cee067381a241a1c121b47bd0fff4627236b95f541b62559611f2418227fe4cdaa372159e2dc642a88b5d4ea04100112cca0c1460704014ea38bf7087742e9d0fd0103b48a70bba827b04fe832c23ffd24b4065e4318893857d842e9d0cb08bba46cba36690ce80cee06c781b84174c85c11418065e929c8bba846f837dd1bbc0708026c213650994099617d084118200211f114fc8fff475d039ec0ed80ebe03b021da81d8c8766076da4101146e060206cba36690d9c9397433a033b80cf20685068b019e0128c0b67023b223b9116e045a02062233824442d993aa482fc200411f116fe05c0114621718244419d019dc0ce7090da8f0837d10ee8832a4234eb2c19d00d6aa5ea080285d4425c020e80bc2907208f111185f1f040142ea237e90dfc8dd606ed81c181bb40e56140384d985b70843145c4175109b284d848e6a25bc132c423a080288fa446d011b812348411422311d08200a23e908c408ef023081045123484ca044dabaf85b726f994c507594239aa7f0038325bbd1bac064506470b379499cbcb05e96bd9a0cb0af12432d0926d466253d21ffea9261226216f85e2e0b7b17a78980148da120e03142bd655ea2a2ce246ca3ce433a037190d0a0679034608f791d9e85b448df0a7e5789228ec3af4bc787ffc11f114fc8ba7432c23ffd0b7005ba081da1e551b1e86c84364a1b290ce80ceb0677033bc1b2e0d8706dd81b640c50862952100a9f5177485b405f381ff11476194a1476329a5e4685b554fb065847ffa926c48fc865e460f030bd487c16d4524c244c42df0bc5c767c363d0d948674067781b640c50a47e0c530ba747ffa8f640ba4a428242b06585204a48b84612a8254691271308f9099e023e229f90cb0aaac45af0bbc1121e0526074b81de80f420f4603ec81f781f7e07e2065b019705506a988428b028e80a340fc743e42a4a016be3ede14fc8a7f55758bb6d16de075603c203d581f7c07ea03fc03fd82076a93a554ba47750a4a051a03e62a4a016be1fc211f48a7f432cab4205d0e8b7702de019801d5c078507ab83f581fee05b103cb2bb250a4a05b01ff5047c453f2ba881f34851a168f847745a3a0488571f82d7c0b6007f147fd2bad00fac8a6e168a09f890b8c2e4346b70a7f446f8323c16b487244392a1c991bac06ec037801be81bae0e1f038b0471c13dc2923454b08f6827c0ba7c0b60ba2608f88a7e4517847745a7c2d1d0244229b85c7e2d14020022e9d1ffea0bc04d3a26990980097f11a3a2f3c09602bae0c530b5f02d8abce853f23afc5c988516051d014700a34b9560cb28e6f1456149383250325966f4471d08680dd74377284390dd80dde02e401c941c8e5506229ab8362a7643ba174e8658490c8fff846f82b3c16b687244392a37580dd806fa06eb8471d2e7c100511f4887e10de075082388133028ac389d0e288dd6037601cd164041860158e2c7a0ebc8ebb03b28b9110e7c0ece076da3b5c1db4a71a08f891dd169f0b47409108496169fab89416be3b3e0db0ae0c46770257d0b5429f9174e8658457d0b8345c6e2166432d2d66820022e9d1ffe85d511ce219d019ce06b8057b8b87d14fc8fff42e60b7a84fc4853a1706030bc31442b6c1d9c076517092e20846f042a82d80edb82e8a485555768610067708ebd0d2c09a744d3220b809821032185e0c7b0cdd2df1476b81cf81d760eda5c010b1733070ba747ffa36b90db0a227433a033b8185e0dce034b019b90bec269a14fc8a7f47ffa16c416f6075e42e8a14940b8c292813f123b190c20052e031b24cc876d03b5c5bca8ebb039f0b79d6e6c1868314429f90cb0add21fff0a7f42929d2f875d8b765159e05b1039f029fd5bba854e5bb92dcc0ebd0a7f454f8b7183af429fd5ba689e703b4a1d89112c56365b98b7360cb4066506670a3f0214a18a60b621d7a14fe852516ce0b6cd159e073e02ea284782060148512d721be91bee86fc4e08237581bbc06f00737838d81cdc10a20577a32b917b657f211f48a7f42ea21cf85ac0a11e0818052144b5c86fa437e237580de00dfa0737839b8123490a20657214d0111e064611cfa3ef8200a23e914fe85d447ffa1884172e055102520b5e40e7c091a46fd21bf91bfcad7546eb0376c1bbc0ad602b501c300e300e3a071f839381bb40e56038e010450bc2903002be0158845ea453e11f48acf16ba81cf848d417511bf486fe46eb0376c0e300734072b040c015de8caf45ed978482d80ffe8200a404847d414e80b8c221d05dd2891422d8365e14fc8fff43fa217140ba2a928108f016f8206027e25072014e80c34062846d721b610ce80cee0673834781ace06b8035f01a582fa817ea02b3131282d8016c43ccc269d134c895f04af112396982d31832c23ffd575811b144d3a19d0095c0dae11ce018a10c52902d0308ad2282d88f1b847301d850cb08fff55d6046c5134e86740257036b847380628481688e4445188cda42d3067447f1095a15d609a787ffa1a250d188674033c836b81b8c0628557f8629823e28e450b7c04c011ce21745134c8674034b21a2419dc2abb09110401423e229f90ba888fb048d8ad290a2c0a3a028e01468145e0b5f05bf0af3859c0841002550255c0e88077207a383d681ebc078c43d823cf90f408f4e5454a237c191e0dd6028a21be80e680714438b21bb00de0a83a1d762cd81db705d4432ca1ca41cde05e1463b06618200a23e914fe85d4565aa2abc0ab00e9e07db01fb00fdc0f9643e921e4911be0c8f05ada1c910e4a872646eb01bb00de006fa039a037ec0e700716048d275002144053c023ca19550a04289e11f4ac6103c801e601e5c074103c723c791e4c8c8f16540246908e0b27e1bf486fe46ffa37581bb606f0039a039580e74b1fa11f48659563ea18e80c722c0446eb01cd0590086ec03928b21d20608e56472ba376c1bbc06fe039c8391c12348661459d017245ad498054f94873942b50376c16b68e461675072a039c040c1300c23e952608734439aa37580dd80dfa039081c900e52194155bf2b0111cb6091a459d02d6d20600b8702e401988249285d143ca274a912ec0562060d8bde847d229fd0ba886595621a18b018b40c5b0317032fc1d6c07ce47d723f994fd8a92c046f8b11d0dd80dd706fd8471c1234a5a0429e0a49437d437d80e4a25cf45750b5b961788b610f920f9b074783e5d3a5e0c8f046f8b0e051e8839214fe8a960ea0237ed0dfc86ec06ed81c500e20835e11f48a7f432cab06114ac0a5703a601f800fa087dc5491a237c1c4e871446eb01bb00df4073406eb81ca8238e103015d808f695ff218e80c720ed7039f0a4a01f4cab9f06478237c56fc8dd606f501be80e602ba3453fa17511ffe8621574905d4439081c900e520b3a0afd8b5b8200a23e90ba8865945cb8af4d10f4087e03ac012240e92875046478237c52608734439aa37580dd80721039201ca00e521941471d8393c16740b5b45c3815a8159e05d142f0a3a9d172c91a208a6832f80e8c875245c3018500ac0162a1dae0a7f549403e99191eae6611f48a7f432ca2ddc0b780eae03c283d5c1fac07f907fb83fe90f2c8f9a43eb21fc5191e08df05ad21c910e4a8dd6037601be80e680dd703950471c4ae2903002a8a5cb82b4842a8206283346d741a510d2c867406770365c1b7e06d822ef06ec0e290551570908f6423ca8b4c0a04adf211f48a7f432ca14f014f47f620e2414165258189215c8a37580e680655454d8237d5b7c100511f48a7f4375037e81c4e28b8448d214f011b405155169ab5a864b05e18ea0297911bf68c174376017e4baf423e951fe19660ba8a923438a21c590dd806f0039101ca80e4c0439459d0178515b42d6e08028a7f4c490a4b011eca2d315aea37580e680655454b815402144a3f2039ca14551bb6084f4199040143750a2a5109e10460e72873a46ed81bc01bb40dff53170655432b24289483a40c20888249a174e8c2645dd242206d344774560888e60af6211f114fc8ba7432c23ffd0b982b21432d019b019b6062846d7236bd0db086d9433a033ac19dc0cef0360046c40d240d87036d01a581abe059c04d3a152114b6091e02d80ac8d0bd405e9169d20ca06378b4e85d3a3ffd4fc4a39151ce219d019ce068906ab81b141b7e2b0f031422fa8134c8696467703579579436bd0db086d94675833b819de0d1b034b0357c134eab03134d11b50ebd0a7e432c219790a608d72174e8658434a08e70134e8bcf157a2196819b4066c1122a350832c28dd432f4365c24d02aee13cf85d1823e229f94f42196208008ba747ffa1294094c094e025403a1c0ee207a203d201ea40f5407ac03d7013490d288695434b219d019d60cee0344836fc1a8e06c9036c018a10b600f5f5565016c478bc23ed452c11f114fe8525155c0122114fc8b5f03d32a4a00f3c851a155d817450b3c0b3b09fd047c490aa24d90bdc29f90cb08b5f05bf01e990ba2a928033601e790cbc851a022f198f820022e9d554684a604a701e840f5204d2549029c5853f2196155242a97154d232d80cb80fc7451d2988853f2aa4d14743b6e14fc903b43fe228e88eeca4254b4429fd526c2a8b428b0149452742a8352d10a7e475d8a9ed0b6c293a15418a5a10a38918614fc8658465b019701e3e851c5311103b51ec87f09528aa9d116de0f5607df01fa81feca7a60ec80a7e54b421468145e0ed60200a17511ffe86211529a10400954095707a383d681ebc05de05df83cf90f40aa3f06478237c0a288e27438a237580dd80730039a01ce0182e98061db4076553d50a7e549d0a90c548c2a4914f521f8854801e6214fc8f461520078c853f2149854801e4214fc87de03cb214714b4423e914fc8a7f432caa8a916de0b7702de03ab81eae07de03fc83fdc52d08a2f03eb2323c11be0b5a43922a7cc392c3b6808028a7e42ea2a8190954095703a203d181e8e0f5607ad0a5a10a340a2f079f21e81191e08df028a2389d0e28871646eb01bb00de006fa039a037ec0e4407380393075004c0288f645752129847d229f914fe865954f4a149814ac0a5703a603ef80fc02968451781f41191e08df1491a389d0e288dd6037601be80e680dd703950471c2060149411ed0ece053f23ffd52ec88e614e6a1d580ff0103b46c7a1b250d9491dd433a033b819de051a05178365c0d2c0d6e036c81f310faa862854ca81fc115cea9b315cd0a7e43b20a5a10a3429ba439f03b5c52503b1a0cb08fff434a21a590ce80cee036481b60174c85d253b9862994d6236b90db294f4433a033bc0d9448ce08008ba74831217d0084c0bba42f504d2832c23ffd0c50862954cfa365d1b34a539433a033b80cd80d8f0370930f832c2913116f6066514b001749242a8674035a84128767ca628238e26f9481821ca51cac8dd606ed81be80dfc1d4051710ddf4e96264185d3a3ffd337e8d5b46af2357d0ce80cee06778365c42e80696036c88e605dd4836850fa412a1b0e169a0c3018a214fca93a14b5a3c7d0a3819bf46ada35790ce80cee0673a8f0853f2a5a10a381d7a23ba0ba642e9219611ffea3f113f12a40490ac100114fc8ba7432c23ffd1b1e86c84364a1b2923ba91a2033a033ac19dc0cef028d028bc46808d260360036fc1a0c0d87034b01b640baa059c032f218a10c528c3602f302f3c179c04d242d322639080422fe14fc8795481da14708eec11f111fe0480524d07290737840c0855429fd0caa865646732051853fa15443a8094d40cab1d2f119b26f985bf244c86eb0389c191e08df144f23481b1f0fff434a21a590ce80cee06df81b240db027a80c510ba747ffa1b250d948cee0677835b80db29072174e8fff51db82ee90c5090f61b2f065847ffa4774174c85d242e0890594fc486740336104b86fd039bc4d64650614fc8fff42a008a1c0c50a2c60c531d40423d213611ed211e206109a744d328c80200410011a1c06960477211d9134e89a6420c209b823e21a141b1e474a514a1222195e8cae4322051c0bc248478832c8478e3b41be92116a34a423c1485146925ae823e2339d0cec867406770363c1a2c8bae0ba886fa46fba1bf138208dd606ef01bc01cde070807370428809b284d851e78cae8200a42e02ea411f10d4a86a6433a033ac1b1e068a45d7040042108ace9126040182da0990534bc18280b689b961b1e86c9433a033b819ce068947f910a808010b8f0cc305d4476b85e193f708fa853fa1d810a483b6e14fc8ba7432c2a1ed0a3027b3513b04b6025a90b694420a234236a923106c7a1b210d9286740675833b80d1206c006c3819f01a1c059c50a10400440382038236a86c94677019f01a1c04314eed0ebe4fab19831e9f04c017750674067581a801a8e9ea6213a9e7e0b683b6e14fc86585406a32dc0cb42842075f0a17d146c0ba742d882df8116c11b546c7a1b210ce80ceb03600361c0db4059c13b8a16910bd031be1b1e859c433a06c088daa363d0d9086c9433a033ac19dc0ce7034481b001b0e067c0687016702c24040042d882df8116c23de4ffb21691082a083f08630ebb291f0acf1382245002bc42bdc2c04100114fc8ba747ffa2d9c14762830425302538100e080e1418a301809a2a2fe034b245182e94a05c8dac11f114fc8658541281749174ca409466d812482080915b0a91065847ffa363d0d9286ca433a033b819de0d9706dd81b6420800652466b062886c7a1b250ce80cee0683819f01a1c08d702188476924d865e85d3a19614f660ba7432c23af9401c1361132c04ca280d170214ff05b105bf022d8236aa46d06c7a1b210ce80ceb03600365c1b7e0d8702ce019790b4a8634066309edc5dd41cd149a01cda1bf40e27415f08fa453fa17510cb2862c062d018b81d6c078913e90fae832c23ffd0cbc8dbf4370a19d019dc0dae06cd04560473806295166a28c8b0991b5823a214242a4419590e688dd606fd0389c1234853c299b254e189f05d4431d23db8200a1751095204aa03d02634c4d7c35b8573c17510e0c8e0e46eb01bb00e520e5b138505e182822631c32b42e9d1ffe8c4f42f8062983150315d3b8c1c191c1c8dd60376038781c4c09ef4e2d15e3080104f613f7065845d3217490b8247f216ce1040124da4098249047fc92d419610cd82e3a22b08d9746cd21b390ce80cee033c81a141a2c067813be229f90a389e1e08f88a7e432c23ffd11dc925d448f824780b309d8e1cf605b147bd0ee64a429d658a4287594238e3c6a36109dfa291e1d82272e3c6a3aca1d82290a11c70ebd0fff539989dd1180e3b3e116c05b111dd27704e8f0665242b0b1741310b7e3b09076c073d83af84ec43b3e1b2e8d9a4367219d019dc06790342834580cf08f7a4e6a17421ffe859a05b309ce41d740764020022e9d4ea88aa702aa015c50d6aa3fb1add201346cba36694a72867406770363c1a2c06e105d3211f10cb091b52405076047ffa4e5d0c04075e4200a29fd086c0867052383afc1db68ed703b2948683f401fc12076914e40270548466d8b8e853f2128409440946138f83af80ed80e7b075d09c911b348cee068b01da80ec846124e42939743b3201383db21ed1009c3ffd0c020bfe060381fc81d3e07a603bf23aa82df246b853fa14c80968141208ec925d024c04888633822e8194c88ee46df219e4344418e80972061417bd1d404b410b360567857882ea21ca41cde10a212e5a1cd91bbc0e3602bca15e10ac057ee14fea65c0ba90a7f534401e650f180798079701e480f2c0f26478d23b780f2007410793a1e390a48244e137229904eb2c100511f48a7f42ea21965290a269742a802a6809e825ff439a21cd50e6c8dd60376037780df20dfa070f01c840e4807290399039bc0de40e26072d81c201c6c0b3a1354026bd4d6205e142b0018e80af28aef428222f79085209ef450f82c38184e0411464782d6923a0176a0cc308fa42ea21918132e0bf704cb02d5d16b6893e08e5040142ea219651ffe8621026a025b812de041142f0a2b680c8c057845aba6659166c06700c410401453fa17514d1825ff4851233981cde95af06eb01c192ad410050ba8873452ba8736853fa9a110a4a0a471eef040142ea298fd095204aa07a383d5c1eb40f5e079b23d390f608f3e525c010e0135e8706530287088af3a92710ad00709491d0578853fa17510aa20a9f0ea0237e90dfc8dd606ed81c180e680e56026ca1361195ca3cf195f05ee0bc3265142a8875011bf486fe46ffa37581bb606f0039a039592c9c96b42144259a12d2017510df4073412d0232bd0dfc8dff431d018e41bb606f0072b20d086ed244692cd498004ac20eda1316097140eca073e076b029fd4abe8a9f12efa1d811dae0a7f52e121544153e25fd1d8d0401447d21751155c0aaf074f03bec1f6c07e647eb01fb01fbe881b05df01ed51f2ca4c90577a1c611c6c8e3746eb037780de00dfa0382839bc1bee0736038487500214408f6447ba32bd08c20a06048d223688aac37581bbc0e6f039b042892e549139238c32bd47b4972e080285d452c2897911ecea5f146eb01ba80e5225cb439b237792b9410050e0c0734026ca32bd4b96896e050301cb108f486f0046f0377c208c75012f088dfa431d03758b8d410050ba88f7747fd81d701ff407e407cf275011bf486fe46eb0376c0e0c0dda072b255a847b223dd11b608de421d257e0ba906594657232bd0c8806390cc308fa42450245927ac17510cb2a59212c883e5d0f92211e0a42896b90df486fc4e08237580de00e6f073704288195c864403231471907804018737a1ce50e748dd606ed81bc00df40dda06ffa5a086eb037e80e5225530200a23e911ec88f7423101184908417510dd48ddf46eb01bc00e68072c120c0caf87cd229fd0ba8a57b42a8096144ae286ea46efa37580de007340396257e82ea21be90df88dd6037801ca41cdc0cae4657a1919070c10050ba8a57012b8a1be91bee8dd606ef01ca40e10956a40a010060ba886ea46efa37580de006fa038301cd00e5808f7426ca25bc140c05e14323065689cb86c203db43b6849ea073e076da9560767c1365217013621dae0ec6508f052144aa286fc4378241a847b223dd08c28382174e865847ffa1844183e065e4bb7a17c849d88dcf4374a33ac19de06b906bf931287ffa30dc112c550a1dae07624e908ec786cba36690ce80cee06c783458a81411f114fc8ba7432c23ffd0ba48d8f436421b290ce80ceb067781a240d800dce033f0346c1a6e06b206c381b680db2059c127f0943849d40bba42f80313d0c22065e4637893b10a74048845bf083c9232c100114fc8ba7432c2150014be0a5e032f293b02ede8bc605e3817940bc804e0483f05a686c7a1b210ce80ceb0697836fc1b9c06e4125e09b6878701dd91e2c979c437d21bf11bac06f00394a41a85d3a17c096742e9d178c05e5137f040045d3a3ffd094c094f0403908183088ccf8200211f1174e840a040b01148114c0bba4475a53306cbc37ed1bfc86ec06ef01c381c2e82821bac0dde037501c208e6c6a58314c3ffd0c2271421fbe8b6e0f250f1a45b70f7783a022db875bc15840cd284114583811388ccc1db916dc1e2a14fc8ba7432c292d87ffc1e3116dc1ec2495e0c4f430882f180cbc8bba429c92ce853f22e9d0cb08fff4311017c0186c0bba432f22f1c0b7c0a5f199f0d9746cd219d019dc0d8f0b0ba1b851e745e44af3c2e9d0cb08fff4314a18a10cca060e066302e99177486c945f3833b9239436b90db294f4433a033bc0b808f120cb08fff432d018402a1018a60b6a1d7a174e85d502f30321832842e9d0cb08d9706df88f3922ee065e4364a8d0119ac0cee02f3036ec32843f9d0b6a1e6614fc8a3b1db70dae491c86d985d3a19611ffea3d902e92915c91b41001169e892644178abf85d3a19611ffea44c42df02df8489ca3d902e9248550ce806b506d702b9d15cc8628455b817d00cd88a320b6c05b41e4d0fff45d3253d01b1e86c84364a18a50c5086740675833b80d800d9706df81ac81b0e0d6e02ce01001174e865847ffa412848400bba4617819790c200cc605a3a169508322afe08f886584336012685c7419d00d6a0dae057322b9d0c5085f4055ba3b785d3a2f380bcc2d1e212a1ce615ce8bce0c5305d44e08218e40c7483421b7e8c6e08f8865847ffa1a141b5c04764314212600cd81231091d883ad1ef42e9d1ffea311433a036b80db806294314232990ca485e605f3a3b782fa0ae6868723de833a033b80d9248da14fc865846df852b50a72197a0968281e2a6029fe0cb0865a466305d4437d237d90df89c1046eb01bb00de007290737838681cdc10a204e7232b90bdc57f21bbc838a08f891e623f508b6091105e1431c95af87ffa363d0d9286ca433a033b819de0d9706b701b64826417b8bc2c1961174c91fd0ba50dae436ca53d10ce80cef02df02df80d9448ca174e865847ffa18a50c509501030808edd185e05f4032f2859d04fc2e9d0cb08bba51462365d0cd8532a183c061022e10fff4e2b0629824423338126c1522174e87e50819a48685dd419610cbc8c2646dfa19d06d34172048d4227849fc18502f0c2b3c166c15da174e8fff434a036b8134c8bea0c510ba748c2253490d128bea45ab0a7e432c23ffd0cb40cb611ba818a51b5c8daf436c219d019d60cee067381a241aae06c006cb836fc1a0c0d1b06c381a58230809a744d3286350a80899a14fc8ba7432c23ffd0c1c0666033282ee91b2e86cc46cd21b390ce80ceb0677019e41a34069406ad81ab01a2c067804d3a2699230822650a910ba7432c23ffd0c52862851a821754459a865c066d01869101c19611ffea0ae11a3a3099337e0c2f06d32859c32f42e9d1ffe8bba51138365d0c52867445c10fff4364282ac36543ffd174c94f40364218a519d60da7184d1030472b284791bb606fe3a81047c453f219611ffe86650667018a50db2952846778357c0d9421370a91224608f908fb052d827ad05942b9d15cc8426020d040c90658400823e229f90cb08fff432f248550cd80cdb024904294314436fc08f8865845d32174945fc065e5181125a85d3a3ffd1b4c0dae036e054a8314c1068573c24d8198e217b48a48ca6832c23ffd0cd80cd703142457832943ffd180e0c061fcf04ba053fa2e5c111c0614056308bb44e741b70653416290a6a563e236812220d128d164346219d019dc067906d701b701b340dc623e10da6184d06ec0e5506b546b7219d019dc125a03648ba6853f21468145e3e3e0ce80694134d0401447b220dc23cc1c141c36099b13bf0ba747ffa2f3c0c1c09a750ba219d034a41001174e8658433288af1094c0f5b04d3a197942ce1a520cb0a2b504d321a510ce80dbf03b6065e8200211f114fc8ba7432c22fa809d2229104d3a1a510d2a8674067581a241a4c0d2f035c01af80da80dbf069b8369c0c38865e42eb08a54206e8a6e049b01264131c8426451d047c42e0012444284309a174e8bcf03b6228c858fa2bec57b42e9d2310196219dc366a08ec9ff40ba5040045d3a36b91b5e86d8436ca19d019d60cee06778339c0d120d5706cb836fc1a36069603650269d134c903b02530894844b8047c45d3a19610ed8226642408197933222254444f13110200211f10ba289360244271800818841804170926823e22e9d0cb0875902410197933220bba45e7817a5123c29f90cb08cdb029d017451cf6892611ec90fd02370411875d049d823e416f8d4b424d85c74100108f88a7e45d3a129823ba0bba42e8a365d0d988d9a4367217000ce80ceb0677019e40d2806a906ad8347c1a2c067804d32152109109d25020622118084824de08008ba746d721b610ce80cee06cb81a58177484a6134f047c453f22e9d1ffe8c1e0314a36b91b5e86d8436ca19d019d60cee067781ae00d540d77034b0357c15ee09a742a4217a812be058142480531823e229f9174e876610d9a2ebc23ba21e546d7236bd0db086d9433a033ac19dc0cef0360046c40d540d87034b0357c134e854842f50257c0bd20531424902478aaec100108f88a7e45d3a19611ffe8629431422f3c183e05e605e7033580cd809a742e8a17490d288695434b219d019d60cee067381a240d4006a5033d019f81a8e0d5e02a4212480910a0bc42cf013f909eca1b502062111441b41d491d4e8b3602c4a2b3c1c7491de0b2d097f0234850e8200211f114fc8ba7432c23ffd42d2a12c4253025380950080e033a0269d19fe0d070344834780d4a0695434b233ac19dc0da706af01b600a90862943142309919ac066c061b029780a180488444d0235849bc29f9174e865847ffa2ee90c1c04b002f50257c0bd20629436ca33bc1abe05484667014c0117e557614fc865847ffa35780db005484333062985d3a19611b2e0dbf032f266fd3b5e8d5e45e7833b80d2c269e174e9089425906741b7f0ba7432c23ffd23ba103b10a682ee9183c06294ed7836b91b5e86d8433a033ac19dc06b806df835dc0d2c0af7032f2269d16fe05ea15ff065847ffa365d1b34867406770356c1b5c06e10cdf84a0c314c3ffd134e89be434b226d919dc04e8036c0628853f2256814b427ea126c174a0ba886fa5086262491bac0bd7039081c900e52212a0bc30a7e50940fff82b602ce85adc1a501ab60da606d70269d0a908629426f0c26853f229b850d4100511f48729472b21cb11bac0ddb037801be80dfc0ddf047ba23d911b608de1076091a8200a444c47d417510df486fc46eb01bc00e520e6f073704288195c9137064705e182ea21be91bee86fc46eb037780de007290737838d81cdc0578489b815a02f0c2d1d11762afe11ee88f6446f0838108c010460d12868a433a033ac1b1e06c605c705d2846f8323c898c38d82bc418e82f0c100511f488db046f0246941ac10461ffe862842c70ae684f70a2786fd237fd2f088dd6037801588deec74c82f0c12f820642118206419d0673c3768208c2168beac10010834259e19d633aa0dfc8ddb06ed0395831941c762b390400420a096684fd227ed0830259a14fc8695434b233ac19dc06aa06af1d03820022699082813460a188a1a44bf846a8ec8091a87ffa1ab91abe8ceb06778369c0db20c260c53072a472b21bb01bb6070e070b026dc4ef41ad41b1e0570457f0ba68212040c8675868688a28400853f28045094204a202a281d9008008ba7432c23ffd40de84a604a781d081dbe07a907ad8201c230886894346219d00cf20cfb069b035d81b1e0dae06e383718137e0c4f4443018680cbc938a0667a1609160c858c059f0b9f820023ffd40be8e9a077b81fa01fb404040407840150ce80d7606d706719189e861a2715076c40b914cb230906740d1307641022a2e6c0ed40fff5026018a51b5e8ceb06bb86669011c71d4818423dd11ec8462046f04119024a02386cba19d06e3c100108f88876021e2034901ea11f1174e865842dc016e416ec1fc9173f0400423e23ffd40468876021e080a80c528b7b05d3a66691aec8d7a4d17219d019de0bc70f5ba1b98667c36b91b5e8674067587add1aee0b7f33350eba023e212210d128d1643462622d0ce80cee033c836b81b8e0d9a06e314b886c385a586db864085d3a57807ffc100108f89d534ed387fcd0814081602290229809080485053f27fe1150e05b105bd82e9d174c86c84d57a74a9229a8ceb05e381b90667c2dec0b6208eb45d324518687411f13fac88fe047f812000b800ebe3fd1043111dd0659473785c38ca0c7f4833069fe445fd114d853f22e9d1ffe99834e2c06abd3a54914d42f202f1c0c02053034bf091a4b7e86618f5587f450fb007e80ee49d6a823e22e9d0cb09fc342dc02dd80f52103b48a6a1b21355e8ceb02f2035dc57fc100108f88a7e45d3a19611ffe9f6f425302538129e074203d08201c175e05da0cc1a363d0d9086c94365236593a5486740675833b819de0679032d02dfc0d120d1e035281b001b6c067e069b835dc1b0e06e4068701a580da40dbb036c81ac0272484884e28018a50b8a1f830fc307e241ebe8b67051d818c0190c1946192e06044e271c5e853f21460f0bc2218583429f90cb0851c026822218160c8582458d816c43eea85400332024dd11ce713e08f88a7e4667a1521168c092f11d7047c453f219613dbc852605270293c0a50052903a503a5c0ef40f4603ec81f781f7e07e2032e07ba41f8e9f5607b3214703b5e90883b570a7e47ffa26783e82851802a4276ad1abe86740677834980d4a0db6036c8313d186e06180320028690a188468098b0f9f4f9d87ce51b2e867406c79d6a85fd04534eb543ffd3e6a07c2461b9f2c853fa3ffd14ee04f404c787c6c1f6e8b660f940313d0db28cef03651d6a85d3a3ffd0c300bba430005405156c114d036c2174919dc058e06b705708200a23e914fc8a7f45d3a17511ffe9d6a436421b291b2c9aaf48a6a33ac19de067902f1017941a6e06d90358026fc189e99bf47bd230b8146c07c8425a014c809ac87064707a37581bb606ea070d8389c0e520e6f07178759413be85e1485101549191c093a028aa10a0ab2c29f91ffe8a3b02a4276ad1abe867406778365c0db210400c530400423e229f9174e8fff4f5e0716033068d8f436421b25355e914d4e95219d019d60cee02f202f1c17f4060105bf8339c0d12067e06bb8343834be8488458322a1c14be0886441311e68200211f10874043c0f581d6a832c23ffd0d7c0dbf032f218680b881646174e9aaf4e952175416fe52960800847c453fa3ffd0a2c1e8e42040102410ec043c0243024383d340745429203add3a6c7a461ffe9e9445bf866691aee998d345d0fff4e9f04560e99c2d9c174c8b7f3aa50a7f4f26879543b5686740344834781a4c06a506cb836d83cfa1e7943d083e7d3b5e0a3e1ecd0a7f43d481f550a4078d608f88a7f47ffa12210b8a1983436421b2919d60cef037201b640c528c4f461b818680c301d2a45bf879891e7e8520051f1c4c853f229fd355e904008ac054550c82052e0f2c21490bbd429fd2c2a85211f3d0a7f43ec01fa00fa29dc90bf3a148016ce3f7a3c181e4643ec01fa01fbc9dc905b397e787ffa76ad0ce80ce70344834781a4c06a003528365c3c2e1db10f1a878bd1f8e99bf482010b4823e219610b7007fc481da51f08a6c11f114fc848842e2829b8119e0937444b011243c4605d245b39c18853f22e9d1b2c9aaf433c817540d6004c50e9521521142e852e13d70400423e229f9174e894e025401e840f52048845370233c50bc100108f88a7e453fa1490148c1df7440b81e840f52079e4ed5a660d0ce80d964e9521a240cf2052e024421ac0e08c77b43b569dc4433a02fe819ce0d970ed881ee01ecc714e08008a7e45d3a19611ffe8aa702aa015540fb007e802020203c0f949dc90bf3a773916fe05cc0ea8a18682714865e4537036fd0ce80cfb06ad835d80a908581452d08868ce3217451aec85c5033a10058364274a919d60b7f06bb99c6853f22e9d3b56867406738365c3b6207b807b301ec533069c580e9526abd229a8b7f0297018d40bc8697e24361dac47ffa66fd22b042d223ba76a21ab60d8f0cdf840eccc1c2e9d0cb08bb605db818a818ac0c57065d032ec0eb20f0f02eb017603ac41d9245b302dec3ad4855a0364275fc5a3c75f90b80761214fe8c8f029e011c028ac100514fe85d4427a0136509b084c90264140682d8822d8236a85a54364233ac6c3c29f91ffe9d6a46c7a1b250d9486740677033bc19ce0689068701b480db210374314a18110a38121b23cd0dfa12350b7b233508cf14350e1e0713827b85134100510de04350823047c453f22d9c14760651436e236ed0ce80cee034481b240ba48ba642e28170024442dece81474f8ea743ffd189e9282163d0400423e23ffd08100876021e04100e99c1ba91bb48dd606ed81be80dfc10ee447d2480453fc19611ffe8d9746cd219d019dc0dae03709a4b8d57a2ffc8a6c548c32c47438314c19651cdc073a2bd511c746efa52150de0072c206106584e8a0fff835f036fc2fac2c7a12b6095e0a630a2e052d0548853fa237c191e0a7704c7814551c4e871446eb01bb00e0c072a0e3b18cc86c7a1b290ce80cef06df81b64d25c36b92fca8674030d017100d7c164631948ddf4a42a1bc00e5871da0a62152238a29c980e7e072cd0fb407e939e50a7f4e0a872c90a4a0f5f07ef03adc1f8e078a03fe1c5885d3a726939da8bb605db9c93823e229f914fe8ba7432c23ffd39649cb34553017701d34074e077b83be80f4a07d803f403f5c1fb619c646bb235dd1af48d7b433a033ac19de06790344834bc1b7e06c806d781b981a7605d145d3218a5189e85c402e282d78180e0adf061b81979091087b44e56026d81f0e866202980702009e80ccf43df23178e4443af8e49c3c5c0edc0740078f81e540f22716208008ba7455302a9c0aa8074e077d01e94338c8d77467581ad80ae2902a02b922d780f688bfa38c30f5f07ef1c9387ffa16c80c040ba648a4062983b60722c174e8fff4314a540438d885fe211306d9467781b28e2d417510cb29c750e3b071f11bac0e6f0851019850c8816ef0ad4158182ea21c180e6804d9432b212d8afe4409c2ea419650e528e5646eb0376c0e680739085107164330c35d81b1e196b456f0ba6823e236b90db28674067781a240d94456a290a632a12fe04be14ed0b5f02ad02e9929202c1a16be2e9a0c88195638aa1aaf33071b010b050fff430004534cc1c4104a4dc3af8e2544a0453f416702d2c11f111f6221a1ebe8c060f350a7f47ffa688d17f41b050e09270f90f228525052383f79180c1ed214fe9c240e1c070d51e5e8a470f750a7f43a02291c3a2c29fd385c8525052381ee01ecc0ee62d570a7f47ffa1db81e348f1f03ca814902f8a879945ff9aaf853fa3ffd180c06010e0a86abc20761c18429281db80e800f1f2f8b0fc7075b81e28cc1c29fd1e5e85250ffd076c380b0a6e0a9106fa437e237580de00e6f073710aa853f22568bc5c29f914bc044209c30fff4df522fec180c0bff0dff06abc8fdc1001174e8fff455383a681dee07d803f4067191aec8d77433a033ac0d900daf02e8a2e99189e85c40327167e87ffa6d08207605d145d322e1c0b8805c505af06ea90c020bfe03b31bd6838c01cd00e740aef485102d58657467502004100108f88a7e432c24561345c112a06cba1b311b34999a033a033ac19dc0d5b06d70371c1b6e06e10cdf865ad0c801b8c4be2a1979167c045104530229c1cfe077003bc81df01e0e078603c401db90f148ccf4a4281500238e0a1a0d658eee85d3a3ffd37361b944cdfa1ab91abe8ceb0677835dc0db20c4f4cb5a18600bc85dbe174e8bae02ec867190c088d77467586d18dc626e29371c198343a0210e03a2c1db908703b9a1d3e077e2f8b0400423e22e9d1ffe9b64422881148114c08a7022a0241c0ef80f0703c401db90f149acb077726dc50c3005f105f30313d143690731b5d0a7e45d3a5dbd0bc80bc70d3aa2d390a800d86433a01a941b6c06401435040045d3a196133068e7e074d81d540eb4040503a0266691d6e8d7646bba35e9345c86740675833bc0baa05e40d658341c0d4a0db606df836bc0dcc064003a4211a80cbc998a099f9515853f22e9d0cb08fff46c7a1b210d948d96433a033ac19de0679068381a241a3c0d26035001a941b6c0dbf033f035dc0dc806d9035806668338c0c4f4cdf86abd186e061a030c018040bc80aff4583215e81636058c032f254550a80053002970297c110c8400423e21008100c04c50244227ac360e24de31988e3743780709821c076083200143046b429f90a2c054105439b0088a80daf853f22e9d0ec81ae0455301d381df407a503ed01fa41fae0fdb05d7017640fca87914ce3235dd19d606c8036881745174c8b8705af0327c1fbc86044a42828bc238e1acb0fa3047c45d3a19611ffe9acd448701d6433348d7646bba35e9345c86740675833bc178e0dbf06d781b98d2641db0d6541188208c652053fc100108f894980d2522d7834ea1a2e0d57840ec33068451022902298114e0454073f81dc00ef2077c078381e180f10076e43bf21e29290a11c7354f0ba747ffa363d0d94867406778365c0db2689a14fc8fff42e8a2e1c0b881a8e42ac82cf8326a9a960627a18602ede851a051783bad345e3bba0cb08dae46d7a19d019d60dbf03720333c32f42e9d0cb08b06457fa65ad25d614bd458d036bd0db08674096d033ac19dc06a506cb819791b0e06a808ac02ee9169c85f105f3018d8cf84100108f88ba747ffa18040bc80bc70d2fa114808a8048505a7236191b0e86c4433a033ac19dc0dbf0364036bc0d78656634b20aff46bba33ac0d90103b2f55065847ffa15e8297a97c5433a01b210d948dbf0675833bc0dc806d9066785f58627c11f1174e865847ffa2e991b1e86c84365219d019d60cef06cb836fc1b0e06e4036c84560189e861a030c05dbd0bc80bc70a8a82d1d0b74197a2110410208c46892174e8fff46bb235dd0ce80ceb06cb836bc17748618189f08df326d047c453f22e9d0cb08fff4314a36b91b5e86d9433a033ac19de068903600365c1b7e067e06830346c1a6e0d7706c3836781abe06ca081d81745174c85c402e286668334c19bc0ce306755150e19ef429481de00fc208ff05dd2167015760b064cf902d3917ac89f7117f0ba742f4999b850f051e85d3a679c160c8abb059f82ee9124c0f0f206f0400423e22e9d0cb099c20cee2114808a80f0f05a725ff832f411f1174e86584c62a12210c540c572bd719bf33a5083e021085908200211f1174e865843b60197933068bba42290115015760634169d040045d3a2a9c0aaa2bfe174e8abb03b60bba823e229f9336a19620800847c453f21961100c19af0cd9a2938149e152208f884884220815785834100108f88a7e454381d900910844104932106458342e9d0bb005d90cd081d90bf2c1961196c0eba318b0a7e431b014b84fdc26fc4434100108f8843a021e058282ea21ca40e5c05e142b505fc8260025f853b429f90a5c13f20c020ceb06d7862987ffa313d32d68c3706bb213150ce8349a08008ba74bf3a2d78318a8bfa0be2a1294094c094e04a7812a01d0e077103d101e900f5407ac03d70201c101c0baf02ed048eccb54654c7ffc3c5d0b600a7f47afa1494cafc3ffd0c420b97038c038fc166e15e21ffe94850c77a301c0f4c91c732a5065847ffa17450b88065e430804bac627c29f914fe8b7b02e8a2e1c0b8805c50c9f228bc1e7e88df0647865051bac06fa039a0525087741c840e480b3a16b506584c9a019791b7e8674067b81a5008601342220a11ea322210060802847c453f229fd1ffe86620308056bc31fc19084298014b814be048843cf23cdd0d12868a433a033ac1aec14bd069f0625c15fe8582483583cfd0ab2087f079d2237c14ee190c42310104523f08ad606eb01c60577c11e90df48dd60afd11f8853f23ffd0a9086ae46afa33ac19de0d77037201b64c6b429f90a8018f5433a035d81b8e14bd0667a2cf857fc3ffd0d3c0dbf0c69230dc26ae13b208f88a7e432c23ffd16f60b5f02e8a18110b8805c5036821b450da486740675833b80d120dbf06bb81b900db00488432f218400a600c4f4667a2cf8975c323cb77c341c0d4a0d5706db011a822a229da14fe84f42f210401421b0219c208c1cd50dd8389a3086188b0c6083af8c3fc100108f88a7e45d3a19611ffe8a87075f044f8307c906e451d028bc1b5c8daf433a033ac1b3e0db606df8346c1aee06e40bf5819790c200b7f02e8a333d0b8a0642024425fb00818989d426097fe85d3a18d0167c0bba4975815945f7c1a100d4c0db702350190050f41be90df88dd60378039bc1cdc10a20cab0fff4344a61000cb08fff4344a1a310ce8067906d703718bebc41c48774100108f88a7e45d3a3ffd227c183e4837236b91b5e86d8433a033ac19dc0689068f01af81b9c0d1b034901b900d2c184c05dd2186030ac048842e0017450b8817e54308014c0199e97ec02062130409a2955c431b011084b3c29f9174e85c502e8a2dfc2fca853a0bf5019b90bec437a08f88fff460f0611c2f2e12220b8005d142e205f34bf2c3ffd1b2e97df433a0184084cc100108f88a7e47ffa5fac2fca861005bf818a50ba28dae46d7a1b610db285c5033a033ac19dc0cef067b01a241aae0d9706cf836d81a360d770372019f00d500d5f0244214c0199e97ec02062600d3008861802b28604519340bef44c38131053b4601d09880bef450b048ec16be0b3e057fa2c6810cc213a0c840a7644c38bef8bff0ba7853f22e9d0a908c9e0bfe818d05dd429f91ffe861802b282cf815fe8b1a0bf782fbd0c84851802840213916be219a0988123b031b051e8220955c82e217968200211242a62164a0ba485c4299106584bef8197920dc90f61b7f06741b9d065847ffa365d1b3486740677036b80dc20628430d065e842f040c82002269d134c84c102600103112bc3e3e08f88a7e45bf817450b8a048842981274890d89a7823e219611ffe8bfa099705ea922b08bfe06cba36690ce80cee06bb0371c0dc2164e430d018882990865e45bf81745297a12eb494a2160909204d06174e8fff4bb4a18680c3006220bcaa196120808d9a467701b840cbc8b7f29310401447d2115408ac047a1dbd05c505bd85d18bb7a1790178e12ee2cfd04c909b1098f09b10400453f229b80a305dce14b426fe0ba887064b77a37580c8c4f2a17ec17860ba88dfa437f237fd1bac0ddb037801cd01cac073a2d010400453f229fd0a2c052003d9229b8119e050e449ba2118262c2e9d1774860446cba19d03684172448d42dec0ba28ba645c3817100b8a0b5e0b86859382080175d2d2f07140a2b17470b72229fd0a481754475d83b381d7e0ed7291f175047ab83d681ebc5cfe0ba88659476b85d150bc00c5a075b01e242cf25bb614fe89ea0ec3173f475701e141eae0fd60b710f7e8200a29fd0ba886594b92a12a412ac079c47a385bed09b286440383238390e108dd60376037781cde0e1a039b01985214405350657a19a04e3c5c750e980ef607db05b887bdc37580e4207242a830761476701cf8b8cc1cd0657c100511f496e2422a81158115e0efe4a14a58442cf23baa0c7006440cc3047c47ffa1848189e8dae433a01a241b7e048849ab8110896341ca52b5e8dd6067301cd065741ce90de037fe08028a7f42ea212a409540f4707ab83d681ebc07b044d7214900e0c95610e1105d4432ca18b028288f8e432b213200e6c902509b1164e08200edb8200211f1174e86584a64a2d782d928674067381a241b7e065e45bf8174526ae05c5096321221092004410b05010311774841e05ef940485d3a3ffd0da00dae0627a2f180c200bba45ef817c82c4685c502e6059e41db687624af3a12d809b287064384237581bbc0e6f039b01d941dac10a20657a18e0adec29f90cb08fff4b0aa365d1b3486740677035d81b1e0dc7037085a692c9c861a030c01888b4343ffd1fd68c061edd0fff4b20218680c30062203b4229f90cb095dd46cba36690ce80cee06bb0363c1b8e06e1032f22dfc0ba292eb45d324d0894a417852144563a0cb08dbf09748197916fe4c3608f88a7e45d3a1961270c8b8702e204e282cc686740344834bc0d3c0dbf02442136826ae065e4298013b12c140be617750ba7432c23ffd1aec0dae0ab6a2f180c200bba432f22f980dc086e24675833bc1a7c0d7e034d0589109b40b1a09d90fff46cba1b311b3486740675833b81b5c0d1f035a035f81a2c06e10b178c4f87ffa57751b2e86cc46cd219d019d60cee06c7836b81a3e06b406bf034580dc20c4f43b421001174e865847ffa18400cbc85c40956a1745266685f22bc3146f2a85047c432c21745270c85d24abfa2bec09320b1e49b7835f929ea197a1b1e1603174d104008ac0f7789188486c8eec13240c8c056a026c22d5d0e0c8dd60e490ba747ffa2f18178e0c4f4667a55986d7c2e9d0cb08fff46d3036b8189e8bc62bbd06460bc3056a0bc305d4432ca39bc0e7806614851019100ce28cae461d81cd50bc286ec025d103c85bf05d182470b4e8330a4288190e32ba0ba885e14a6125644394c1645163c88470acd060002ff0bba83328c2688ac07608a92870689178aef8200a29fd0ba885e14a6121ca51cac8dd606ed81c180e180718073301cd01c2c0739026ca136109b810a2025a010a4195e8aef42bc216140b0c063c429a84e582ea21965174c8b5e0ad781785096c04d9438321c211bac0dde073781cd8acfc19650e528e5646eb0376c0e6807392b3f04014657242c40e6c8dde03840136509b084b5216b10a20330a1910657417511bf486fe4a8e237581bb60706072b0136509b084b620cd0dd60264107d829a0b8683230cae87ffa30dc0c508dae433a034bc0d3c0d67035c01af809b40af62ab7153a0bc3053e0cc30a7e45d3a19611ffe8c4f49c322f1815f60bba493ca17c41afc8d7f4675833bc0dc006e90940065e85d3a3ffd297a0c4f457fa18600bc82eea19d61b922936845043832375837b437581bbc0e6f039b10ab82ce0b4e82d00926820022e9d2a803ffe0ba485c402e29528853f22e9d1ffe92684314a18a11b7e86e0430d018600ce80ceb05dd21b701b6e05e60328232990a32321a2a523ffe167416b2186e04ec42c822fb8084c159a2a4a1bea096c13660cb08fff435c01af81b7e0af6032f218682c8c109449bc389d0e288dd60376038b80e70429a20ec309a24f218a21b5c94f4433a125a86eb0e2782df0ba682e2065e8244217142e9429f91ffe8c36029c89da8200a37e90dfc8dd606ed81c181bb4501e174e8fff4307052bc314c29f9094204a204a3040150ce80cf7035a8217c2b8c19611b5c94f4433a02dfc1b7e197a2308174a1ffe8c1e29a70a7e432c23ffd09e20a8f02e9219b00c38865e436aa33ac370436b90db28674067781a240d941184174d0a7e45d3a3ffd1aec0d8f05d322a3c23088d16468ba33b819de0d9a035d02ee915ee0c1e057fa1790314c170090ac3ffd16fe061005d32452031344ee86fd41800314c29f91ffe8a8f08c22532c314411c0513c19d0342c43d8344c42f42e944e480ba48ba642e2938a833a034bc0d3c52ba0ba8909302f0a136520f81ca61ffe8d8f06d7017450b18313e174e865847ffa313d0c340618032f24e2817748bc7199f04da13af065847ffa34bc0d3c0dbf026d01979186c275e174e8fff46c7a1b210ce80ceb06cb835dc17748c1e0b0504d9426c21324849c41011b2e867406c791fb82a88cae839081c9016742d5e22a01b2208028ecf476da1d941dac0eda039f021bc086a04114375237691bbe8dd606ed81bc00e68073903961478882022d9c1b2e90bd174d05d4432ca42c5214406460322032bd0bc286380cc304004200a11f111f48ba742ea219651ffe939205d324d5d16bc0dbf437021b850dc48dc6433a033ac19dc0cef033c81a141a340d7606d701a001a7c06a6033b036680d34068c0627a410022b00488460d82f180c240bba426d02f7c17cc05f1099e21078107c044a021104fa912ac052c021f030680ec08401447d24e68276813b50a022207c08aa04560457824580ee88789078b250911bac06fa023d048ec76f417510cb287240394839bc16b485e1485101910096c0661426ca18e00e108caf46ef07368200a17510cb2862c062d03dfd0cac8734439b237581bbc06ea038404650208c104509701786080285d447ffa1884172e0ecf476da1d851d9c0eda084981365204807064707a1c2508228dd606ed81bc00e520720071b81785166e05620af305d4432ca4ee50c18076049cd04ed0276a13c9075d819651ffe8621076da1d851d7e0765076b03b680e7c1093026ca1c190e108dd606ef01cc81cde0736061fa428819bc32ba0e521786080285d4432ca3ffd0c420aae0557815600fcc8aef438c237580e480732088d8b5786eb0734876b81d81273413ac491d9397853fa1458148e0524029083e790f32845a08e90a7f476da1d851d760ebf076703b680e7c139642920424c267e04d949a02383910fe06ec070d11c8853fa13d013d41ef227263b3e14fe8ec749b80762821c075e832c23ffd1b1e86ca433a033bc1b7e06d92509047c432c22dfc0b80487e08f88ba747ffa17450b8004884344a1a291a2c86740675833b80da00dae06bf03668189e904005e302bec0c0885f2163d0a3e25970ba749b4a17c826c48b1e494a868a85d3a2ee90c0886cc464d833ac1b9e19ba174e85f202f884ccd0cdc8d7f467786e985d3a1af81b2e1277163d047c453f219611ffe85d145d3217100b8a0b1a032f21840189e8dae46d7a19d019d6068906bb81b9009108aff429802cf8667c44fc2c0429f9150e05400a1d0400453f21031112e844104eba16010a800419124d047c42e002bec0910849a163d0ba747ffa17f80c000bba46cba1b311b3486740675833b81b1e0dae06bf01b842638861a031112fd832c23ffd189e8610032f217100ba28afb02e9215b858f42bd858f419610b7c197a174c86650cbd065842e8a17140b18058246bb235dd1af486740675833bc0d120dbf036881b9824fe197a174e865847ffa180017748d9746cd219d019dc0d7603708197916fe0ba6456f12eb833a035d816f605d142c60aff823e219610d120dbf032f22dfc0ba285c502c60122115fe849006bd2333d19de1b9a1ffe8dbf437021b850ce80ceb0677036b81afc0d9a0627a15f893cc17c433742199080410ca14fe898f053b8136124da277a08f88a7e432c23ffd0d120d1e06b381af81b2e0dbf094f0313d1b5e8ceb068d835dc255a065e45bf81745174c8b0642e2812210a6044fe0800847c453f22e9d0b8805d242e8a16490adc05c002f9012210a7409374212856685d3a19611ffe8bc6030802ee90cbc85f202e2059286758d7e823e22e9d0cb085c502c6012211a2c868c4677019e41b340dc605dd219790bc80b7f15ff0c4f4308065e892a0dae852f89bf829d066e823e229f90910925a0298049cc5d342e9d24d83ffe0be42eea16fc12220c1c0634199f0ba747ffa1888199e864e05e38604883e0e1b82c82313d0be40bc617750ba7432c23ffd0c508629430c0186890bc23e914fe84a4049388f7823e22e99123e23ba08f886584344836fc2330122223c013560ce81afa080288fa438c238d91bac0dde0375037e81bee10700823123008030ce7433b219e10ce80cee033c836b80dc206ce22ef0579447ba38d91bbc37de0b62489e0de038de0ce80cef0365016c4236a0ba642df048542e9416c490741ba815ac10461b1e86ca433a033bc1b2e0dbf036c91fe823e21961236a0ba642e9216f80b8a05c40244219790d1886791b8d10e00801100e1b350619061b02ee90c1c197a08f886584344836fc2364122220de10461bac38ea08f886584673a19d90ce80cee06c7834580dc211b505d32174923661222128e04a412350cda0a91104022ef05be0336065e82d80ba68244222d8477410050dd40721039201045167408de056b05ac832c23ffd0b6010400314a18a1194c865246630335832f410010b6208ee423b21170119c10321c3486ec1c1d0dd60e3d0d8f433a0365c22b0470e1b1e86ca433a033bc1b2e0dbf036c9177823b212602e94158412dc08c610770401426ca136112dc04ca0823119614ff04014437010d0208c2df849342e9d1ffe86c94365233b819de0696036c82699134e8629431422fa8179e2eea0b620b7e174d05be02e3065e820022e9d19ce0d9706df845dd0db08cee034b0269d134c895b02570103109822eea1b1e86ca433a033bc1b2e0dbf036c845608bbc16c45d3415a42cb4170432f41584208c139915341392096a13661ffe862943142307c0c2246360b7c333e174e865847ffa1864186c0bba432f2366919dc1b8608f88a7e42508128824441a251a2c868c433a033b80cf20dae06cd03718174e865847ffa18a50c508c1f030882ee9185e197a17748618171d0674034a09a7853f2296812b4054846ada35790ce80cee06cb81a5822b01346194c91490db106741ab7115848440d5b82e8a171424442e9d1ffe8bfe220d0a7f426ca26bd09e8133a0c80286e19d635de166e15e6217a365e1b1e90bc0d9506c94329233b86ddc1b6519de1b2a19dc1b2609a28420134f0c8f144f06ca0ba5057946eb0718859f89268673a19e10ce8067906d701b388374339c2064196521440caf4657218e00c8a198611ec86fa437e237580de00e6f073710ab85d3a3ffd0d4c90f5467582ff80d982eea08008ba74260025fc1774840c4367219e433c4337861fc376c0e72428a0ba88ddf488881bc00e58178608c204622025065943752376921628dd606ed819140e6807390330a18e0657c18045dd41be90df88dd60378039bc1cdc10a206478cae847d223d911ee88da0230091a8286241d4329419d06d741a950d4c86740675836b80d9841ba0b60427211be05b511ed059c0b490400453f225180a908d5b46af219d019dc0ce7034b0269910ae085b081910d60268a1a510d2c867406770365c0db041ba080090cd08372365d0d9c8674033c81a500cf0431a08008dae436c219d019dc0ce7034b010310828269a0ba88fff431081785182c872946eb0730833a0d8f833a033bc1b2e06d920dd096f04b701785132e10461abe8629467786d98375237691bac0ddb039a01ce4214432ba214432be12de17860858042e081910a20aa506d942a4233bc6afc29fd0cb28ce60339066188078e56884c06c68633827ed210a329a1b5c18a619d61b3212dc096f211f0ddb1cad0b7b174d040142ea212d4096c041142f0a377d0de01cb21bac1ca619dc35ba177486741b2f0ca644fd236e919d6351e19ce867419ef09be44dfa1848443c1058443c1c1826c4375838343ffd137e8629469ba33ac6d7c179865341a950ce81b720ce81a960e528dd60df508f64236091a85d3a41147ffc18605dd429f91ffe84f1061b89d78613062684cb85e182ea21824181c178608008ba74573a2b9920b405f4020622ae85dd42e9d1ffe8ce7433c219d00cf206b506d701b3815cc86284314a17d0179c2eea209418a21b5c18a2174e8ae7457322adc0be82eea0c508629430c030785dd4132026c42e9d1ffe8bfb05ff8bba8379083b823e219610b7005b90ba3047c432c232e81976122208f887f007db848882ea2303c0c0a17861ffe85990309062987ffa1668180e15ca0c1006060bc30dde0e1105d443752377d1bac06f0038301cb009b286080bc305d4437d237d91bac06ec039481bc80bc28ac610770411448d237691bb61bfa19dc345a0ba88a0e4503a2f5c13de85e14388a377872bc100108f88ce70344810310fd01222

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18273 22368 == pos 8 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18273 22368 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107)) (b8 : f 8 = false) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 85, 86, 97, 106, 128, 144, 212, 215] := by
    by_contra hno
    have : (pos 8 ||| neg 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 64 ||| pos 72 ||| pos 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b42 b43 b48 b53 b64 b72 b106 b107
