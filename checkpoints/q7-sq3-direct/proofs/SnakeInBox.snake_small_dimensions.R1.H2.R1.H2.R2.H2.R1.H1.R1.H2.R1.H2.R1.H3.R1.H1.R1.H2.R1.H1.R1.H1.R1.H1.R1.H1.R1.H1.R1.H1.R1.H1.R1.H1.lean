import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 4496351235) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 117877573070759544562450567))))) (.fork (.fork (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117)))))) (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 118482109776547054372307076)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452))) (.fork (leaf 1171471) (.fork (leaf 25839664226311) (leaf 43431850270727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 81605370723245044522893318) (leaf 113810124955783)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922))) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 18143082831885))))) (.fork (.fork (.fork (leaf 44531361898509) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 46731190542357)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 30238650327047)) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199)))) (.fork (.fork (leaf 84023517546404981246148614) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423))) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 101715094462613))) (.fork (leaf 119307280507029) (.fork (leaf 119307280490633) (leaf 119307817394313)))))) (.fork (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 3959676955) (leaf 6107160603))))) (.fork (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 34636696870927)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749201)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910169)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621))) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229502117))) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576177102004386)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128104447402149) (leaf 128104984289447)) (.fork (leaf 128104984289445) (.fork (leaf 128105521160357) (leaf 128104984289417)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 33538124898317)))) (.fork (.fork (leaf 59927477723179) (.fork (leaf 33538124849165) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 25841409253391))) (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971431) (leaf 131404458746027)))) (.fork (.fork (leaf 131404458746023) (.fork (leaf 129966536164050399005032590) (leaf 1450033))) (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 35737416572945))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917)))) (.fork (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 64325524299813) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 103915996881045)))) (.fork (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))))) (.fork (.fork (.fork (.fork (leaf 65425170161703) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 135801968418967)))) (.fork (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 135802505322647))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 8657575985))))) (.fork (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))))) (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377247941) (leaf 117111747289221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 136617030250594996665729156)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 137221566956385805480247430))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 57729796874311)))) (.fork (.fork (leaf 48933166964745) (.fork (leaf 48933703852101) (leaf 57730333810761))) (.fork (leaf 48933703852041) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))))) (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107668906181)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 130306155323589) (leaf 114912724033677))) (.fork (leaf 130306155323533) (.fork (leaf 130306960629957) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1695823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 131405532717199))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 1712209) (leaf 44535523123217))))) (.fork (.fork (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 132506252353743))) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 132506252353741)))) (.fork (.fork (leaf 132506252353737) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327135158341)))))) (.fork (.fork (.fork (.fork (leaf 64327403610181) (leaf 64327672045637)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 121510330785941) (leaf 134704470319253))) (.fork (leaf 134704738771141) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 122609976631447) (leaf 135804653068439))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882121))) (.fork (leaf 48934106505241) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426767385) (.fork (leaf 103972048137830297584173080) (leaf 123709622509781))) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930329)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 105181121531399715726983244))))) (.fork (.fork (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 1826911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 122609976598687) (.fork (leaf 144476007394360208863641758) (leaf 123710025212065))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 65427854876743)))))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 136905372803303))) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915945))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (leaf 132506789159081) (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376))))) (.fork (.fork (.fork (leaf 147498100659037338361987240) (.fork (leaf 147498100659037338227769512) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004750229731) (leaf 1941613))) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016382146554406048989228) (leaf 110016824881924623630434348)))))) (.fork (.fork (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826438291535))))) (.fork (.fork (.fork (leaf 69826438291503) (.fork (leaf 61029808201775) (leaf 69826438094895))) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 110620845065368920025317422)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442033838) (leaf 149311710744885116767158446)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192107185))) (.fork (leaf 141303419363561) (.fork (leaf 132507192074449) (leaf 132507192074417))))) (.fork (.fork (.fork (leaf 132507057856721) (.fork (leaf 132506789224625) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 2007157) (leaf 68727597867109)))))) (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 135805189939383))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440393817) (.fork (leaf 70926621122665) (leaf 113643749955258445950943288))) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554793) (.fork (leaf 136905641238713) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 8523849851)) (.fork (leaf 8389615675) (.fork (leaf 8523833451) (leaf 8523833435)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846119099))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 70926889607285)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889607277) (leaf 68727732084845)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 70927023825007) (.fork (leaf 70927023824991) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))))) (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 2105473)))) (.fork (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358904001))) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4260103) (leaf 4309255)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4292877) (leaf 4210959))) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113))))) (.fork (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358447) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4325687) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939)))))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4342095)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (.fork (leaf 4227417) (leaf 4276569))) (.fork (leaf 4227421) (.fork (leaf 4292957) (leaf 4211039)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4276581))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4276599))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4292989) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424069) (.fork (leaf 4473221) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4424073) (.fork (leaf 4456841) (leaf 4473225))) (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4456879) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4473289))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))) (.fork (leaf 4440549) (.fork (leaf 4424169) (leaf 4456937)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424177)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4522493)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))))) (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))))) (.fork (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))))) (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))) (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))))) (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 117659019165736)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 112161729380396))) (.fork (leaf 113261241024556) (.fork (leaf 117659287601196) (leaf 11543470124))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (leaf 117659421818926) (.fork (leaf 11677687854) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406)))))) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 117659824472116) (leaf 12080341044))) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 113261912113206))) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214689846) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))))) (.fork (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 13826023502) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 113263388508236) (leaf 117661435084876))))) (.fork (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (leaf 117661569302606) (.fork (leaf 13825171534) (leaf 14698528846)))))) (.fork (.fork (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582)))) (.fork (.fork (leaf 136353267253326) (.fork (leaf 14362042454) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 131955757547606))))) (.fork (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 37716295688)))))) (.fork (.fork (.fork (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39461732434))) (.fork (leaf 39595999320) (.fork (leaf 39730249820) (leaf 4964915)))) (.fork (.fork (leaf 5046879) (.fork (leaf 5128809) (leaf 5210739))) (.fork (leaf 5292669) (.fork (leaf 5374599) (leaf 5456529))))) (.fork (.fork (.fork (leaf 5538459) (.fork (leaf 5620389) (leaf 5702319))) (.fork (leaf 5784249) (.fork (leaf 48189956681) (leaf 48995361355)))) (.fork (.fork (leaf 49800766029) (.fork (leaf 50606170703) (leaf 6185553))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xffc0ffe07ff97498cad6bfb203f203f281f9687e607e70393c0e500e8f03a403b181d8e07ac07ad03de81ef607da07db654583ff03ff8cac265594505839dc0eb00f4b07ad394303d8c1ff81ffc0e8b03b003d581eec0fb672860fbe83ff03ff81ffe5d2632a181f901f940fcb43f303f381c9e0728074781d201d8c0ec703d603de81ef607da07c9ad4e07e7d9448ca6a653d47ff83addca6f93fa0ffc0fff30e818d151f2e8b1bc9fd5d26058d8ed6ae93010a0ca0665187285b94ac4d2207fe31dda2b5f29557499357d9414ba4c652021c9a282c1c6e0f5b07b52a4f517976af2ba4c071e07a581ef81f16a6bb45e581391f5243ffc0f940740075b83d380f6d0df20ffc0e9b076903d981f0e0fda61c9e1d0b27f210a0ca0663bf474581d801eac0f7687270bd3074983b280f5c0f7e86f907fe327d23b28c3a03f4a080085ae43ff17498c9b6892e024c024c80e240e270398839981d5e075803ad03afc0ec00ece476b38e1c15ae2c301e83987a838680c5f4a229576014be23e32e41075485af21ff8c3a0634543f60395c0e580e9703a603b3c0f6007b103e081f080fbc0fbe03f418e1cc7c48ace1fd5946c40fa4e4ad44dd826f8137e0f074777a1410c3c48bc705df82df90dec8def46af835981bcc0e0e070d8361c1c2e062e71f20a4071f3416b90ffc20f010e598940c93a89f20282028180a020eef4797a1e853a502ea571684763b23f8125816bce48772459925016fc8ba732430c5f837b237bd1be48d5f06b3035ac0d7c0d8706b5415b83ff18fc81dde9d28c8ad062e47072384d1abe0d6b06af01b080d83056e0ffc64630317238391c1e870846af81ac41acc0d5e03610375c0e1406c6037701c380de82901313503ebd0adc054203ff045b84f288eef429d074a02a84125816bc87fe31fd03bbd3a506456322c22e9c188e62261f5f0b5e72070b7e82d721ff816fe0b6e4543015410a74644b462501e8513e6aada16bc87fe07d7b8899171c0b33320fa31c8c8420b57721c2357c1c3663e4165083c1d1e5e893b04fb897f8475211180dcc0dd706f1815600adc0b5253ca223d8091c06ee46ef21ac41acc0d7e035e0374c1c3c047242af38f90116621ea1bcce1d41bcf641546af8375c0e14056e031f29e51193e06ee49090b5786ed8379815de8b5742b72327c4a001bb216bc86f646f7a1be11abe0d66035a0376c1bcc0df607070386c1b0e0e1706ed0317d179c85c831efb876e10ac2d79c7e422fe46af8383818be8ba731f48b7e82d721ff816fe0bc705b7387ad09c2078e422162a286f9235ac1ad445ba0c7c8c9fc4690b3705f5be72961813c6cc3d58f7a0adc9e5214140b5e462fa18b9174e0b7e45c701720092c153c46b301bb01bbc63c9459b82d6d351e8de7451381ac41aef3f5e11d48b330577b19f1157c8af642b7212180c443f300c7d07fe31dc83a5c1d9c07b003e0c393856b98e54c73e63a231d518ebcc7588a0b073b83d2e1c9c22680e780e7e87272c3030f563a7853501cf81e950e4eba4c5a3031ce03a7c1ed50e4e0e220e3a071fc393839903ac81d6d0e4e38682ca30a9e235980d640d7f3015c453ae93024b81c4e0e6603ac01d681dacac300e1a17248594622ad13a9b80ad54fc10010b5c87fe07ff17498c6ae892e0497812601264093303890389c0e620e66075781d600eb40ebf076323b391dac8ad730f50b0c07a0e1c342aec051145946075451f1854f1b9048d66052f8139018bc950903a8a30dc2c2aa08103ab227cc0a2c097a487f84f187ff18d15c692e1d003f201f981c9e0728074781d201d8e07ac07ad03deb19ac1ff80fd807c103f4634083ff03ff8ba4c0fdb70e80fcf83ff03ff8c6660fcb472781ca01d1e0748076381eb01eb40f7b03ed3538847522d790ffc61d0072b81cb01d2e074c076781ec00f6207c203ef02a58c59e85d805c783168c61089bb04df026fc1e0e8eef45df82df90dec8def46af835980dbc0de606c38385c52020b33061502d5d0c7c8ca605a7814d1144c120a16bc87fe317103bbd177e0b7e437b237bd0df0ac3046af835980d680ace28d88376c1bcc0d87070b837680fa4a9011078023a90ffc0b3306151893816ae863e47d7a15b8169e05420241215410a7404580af10b5e44bb93c710b5c87fe037b2b0c11abe51b106fb01f49179ca1cb312802e6c16dce2d006178f2f84fbabbe82d721ff8c506628568d881f49c56089bf10e5874a0c4a062bc44f9028180a02097f44bf23cbd39541e86c5728b33061562aa82d722d790ffc0616061782df91e5e8b9b04fbabbf83ff03bbd0a080b33061518a610dec8def46af835981bcc0e0e070b9082c5abc2a1817e4339a4bf9219b919be865c065f01a480d20ca5e16bc8616061502df9c518063e4310831791c1c8d5f06af01b0b1434385d1c348d6606b581ac81b14116e85472c30050561e88298014c80ffc61eb0777a26fc0ffc0b1b311483ebdc4be0c5f47072383d0e10e1ea46af81ac41acc06c2038501b180e1c06f41480823a916660b5745a582d280904863e428a032490ab40458091507fe31198a404c3e807d245678872cc4980c5e470721c211abe0d66038501bd3127433b932c31f1216660c2ac3bb0474447521ff80c440c4a03d0a27cc56988cbb0334033782fe41905044ba3c1d0884044103c7211e9120c0482428e02d2c284a0b3316af06c246c3a36291abe0d6606b5838381bde0e1a30f30c5e857b98899092d884a0ffc0c5f47072383dc3d48d5f035882b38a3620dd7037701f490adc054210780872c3a500b330577a14e82a8410010b5c87fe07ff987d00fa4c75a05678150841e021cb0e94030bc0aa08f2f44fb8ad3119760668066f05fc82328844c432d21048196c0cee0689825fd171614f2a36261ea0a9e255d118bc8d6606f32357c0e14542a1637878a1c1ca98f0e1106160615160185af2311c0c4432aa16fd0b5e424b083e841ce21122acb063e45a50b57847522cdc0be80b57464922d2c0a28120a1abe06b106eb81bb883e43ffcba4c60eb44bb81390c2b28ace056b82b4c0f900f9203e503e580f980f9a039081c880e80074103ae03d381e9e07b607b703e6d1f1c850405e582c6c16bce1aa5754186b51abe0e0e295f0d5e03610a40503fd85ec4396618f42d722dfc16dc8a8630ca8185818be8e0e43842357c1acc06c20385036fc5202063e50b62294d652c31c81ffe0bfe07892ce6909208bf616bc8b7e4a59a1bd91bdc8d6606af81ac41b0e0dbf06ff038381c162901062f2b295193c0c07428d082f862742d791ffe04de04df0291c1e248efb70b12357c1b3406d207070317dc2d20b7e46f7a35981c2ecafe17c6094e04c521370136c04d2429728cc85af21bd80e140b7e45f182538657c0bfe19550c5f847523ffcba4c058e30a5184f9086408ff024001c440e44872a072b03978c2101cc211d48fff2e930226808fc08fe038801d050e940e96074f184203a843ffcba4c120d3099238f80e7c07a607b721ef01efe0f8a308407c6ae93183ddc24a8eb303da03dad0a080bcb024b045f10dbcad1b48c32df5ae93184610c780fde428202f2c286e8e0e43842357c1acc06c2037a3e4bae9318448c21a873207459843874fd74981c4c0e4b072fa1412cc9d7498c20e8762076583b5d1796aab2ba4c610245e5840811f8eb0c2ba4c60fb47e3b642d0a0806f44ac98deaae930aa35b32685041fad0fff03e403e480f9407cc07cd01c840e80075c07a703d3c0f6c72021ffe5d262ea01834d137609bf039a01dd81de68778077703ba81cd40ef203b921d481c540771076f838ac0ee00ede056b82c6e54d44834c19a8732075903ad80ec53c6616bc8fff2e93181c116f4060a060d0306c0c1c063c063d0396c1cbc0e9b074f03d981f0e0fd302dc03e691fbc8ef26606a2b5c124c09fa058d981f10bb060ab42980a4050c5c942d0d85609964a3818b90a020f4659580fb2c1f64d0a942d202ccc1acc0dde06f102bc90b048452022e08d687d3aad04159e21cb105283c2956988fb244e382f9c197650a94599819a01acc467c45ada11310d940708053f8379d10de062e435882968140c0da604ad04d4862da38390e108d5f06b301b080e0229010a229251c1e14ab411f4f0fff2e93181601f2407ca03e601c840e44074003a083d381e9e07b607b703e6d0ee48b1f0e4022b3815a60f8e50e5874a041473036080084746e9302b5c0b1c602a4405022681136044e0388839dc0e7c0e8b074903a681d3e873456180f41c386855d807372b28c2a788d660384180ac18bc8c5f461b854242c2aa0810739a145813e6095e0279234291a168cb6032e033b81a74ba9614bea6fa16bcdd262ffca29a80e3c0e3f073f01e901e960f7603df03e181f16877056180f41cbeb01c3407b7aaee1288a55d802990297c0ef88f0f4a9e211081acc0708062f2317d186e15090b0aa273c185c208105bf23cdd0c42051604f9825780c7c97e549faa32ec122caf36ba4c5fe803bb03bcd0ef00eea0735038a80ee20edf071583b789534ac3002990297c3869767eba4c5fbc07b503f1c1cbe07c6039801d401ed60fd603f713c6c58603d072606a27e8bf8690452fe881f5156820f0b45f3bcfd85af22cccb9b41b7145ff854f12ae88d6606f32379d1bbc0d5f0358835dee6ed7498577094452aec014c814b64efd91930a962f7297b2dbf648a0b071d01cf01e940f5607addd2f82d7218c1bf308bd605eb817b00e54074a07af03dfc1f740c662de3930357a0e2c3002c3070d01f5cd5d8078d2992cb7ce87d142990297e23c423a9bf2a84819e33040145af37e1d14de0a720390039fc0f7807c4278d977400f70cc0d55a0d3138200a23a916bcdf6f4435821b80900072e2703216180e488b332fba838b956820e4742d217cf42d54271c17ce2bb8455da70d134ce1ba2beb85f642e97a1f841f3edf2045678872c0a4c17f2484e2b4c8200a23a9113c089f047f01d38b1ea8926be4108ea6fa217d6111fd3036bbb088ea45af216500b2c047c2c85a37991bce8dea46af81ac40d6806f606bb837480e041c340a22975148da423a916bc85862f9b177610b2c590b46f32379d1abe06b1037b0374817f4af7a080288ea45af22278113e045103a222ccc0b4805aa46f32379d1abe06b106ef81bd80ddc058142bc22bc90a900b9616fd5f072e97b30351d0c89fa15a082b3c43962b4c439b22ccc197609c705f3819a05770844c4e1a221bc0dec8def46af835980dd00dce580508ea45af2165016540596023e1642d1f3e8de646f3a37a943960d5f035881ad03a5006f606bb837480e041c340a2281e01ba8a32a905bf31f1017f604960505131b1219289f303120f3e823a210c811e60710038e038f81c960e52072d156402300cc0d5e838b0c0199c866844fd070d0196c0cbb0a22957600d380678038b2bb88717c11d10c60dea5450582838141e0508071d01cf01e940f5607ad8f41c58605dd80e1a01ea1abb02c2c43c3214c814be04420a9e235980e100c5f462f25424186e1615504081e6913e6095e0278a26bd4b2e1a1a0b5c86306f4822f5817ae05ec039501d281ebc0f7f07dd03198b78e3d071618070d0abb00f1a532596f9dbbaa1f4608008401423a223a91ffe5d662f34a206811fe072e27032249813f45e7d0723a83c043960acf17a8ddacaf39270d10dec8def46af835981bcc0e172ef2214c80bfcfb8258588532052d8297c09c444780a2821c617e7e1c92bb888abf2f31a1d381ece07c4bbb108ea6f06228481426050a050b039e80f4c4c0d4493027e8bc5251fa55eb811b111ae845c2f27978442863790a0bb41d285818950907ed44a19079b21ea91dee85010625051154d9027be0802de11077ba2f9c288a8dff43802357c0d620d5e06d30269d09a4886f043b824e8103e897f441d033b90cf08cb6065d8fd750cd0469e0bb005e10e1a21bd91abe0d920369036bc17fe0f0e55eb811b111ae84522f0883bdd138e0be704d3a134910ee095a4503030bc2774c7797f2caee8067726586856c100511d4ddd02eec2227c08a0040a2606a249813f45de142ec02eec386886f646f7237bd1abe06b106b3037981b2e06da070b9779114ae053005ff839bd09742bd7027b011b111ae873a44af022ec117c097e4beabf5d85ada2d69166e41d258588532052f81388138e44780737a1cd97e7e1d1258601c341616214c814be153c64a38359a4804100516bc8a6f0539039fc87cacf1b1480b01bc1b148d6b02ff3f9e8200a2d79bb705da14537829c814e60e7f03e2020480f70abcbac3f0400423a23ffc1ece4c0d47a92ad04124c09fa10780872c159e19fa0e940ad3108d88aa6465d8209c1994066802262241c21d576710e9d74be2a788d66038448548200a23a9bb088bbb0e1a21bd91bdcac3046af81ac4113c089f0228810281d0c8ddb06e381bc015262bcb03a222c191666062c15e52c2c42990297c09c409c72ac782d79981a89fa2eb583a180efc8f135618054f14d022ee81fcb2359833f82ef7438401e511736182d18bf21cb15a082b3c5698a6ae0ef508ea45af216500b2c0e4e03de01f8408f8590b46f32379d0de88dea46af81ac41acc06b4037b035dc1ba407080381070d0288a5d4505bf22e6c17f40f9f534783ead188e0a0a18bd044605f102add1576854010f50fff2e93016401c940726074501d180ec20f5707bb83edc0fb807e003e423f1915ae0b1b05af2b0c038682bb842990297c2a788d6603842c9f823a218c10ffc0ffe07ff8313cb982859002c902c9c18de0e4a039303a280e8c0ebf03b083d5c0f740f7703ed23edc0fb807de47df81f8008ec08ef063381f2187260cb3056b973d513760532052d8139009c409c703ba23c591dfe89fb02c70b0c09dfa0f9e492849d382c702d7958604f1b15dc368c80bb0077444df827ec16665cd66e6d054f116b68bff06b3037991bce8dde06af81ac41aee4f1c45af33f5d17253c625202d10e43612169a75e42d790ffc0f9e5e7222b3c17ce0be2077fa2df9303cc9d305cd832ec1a4c0d4a240122fd8520285606afb015087d5410010b5c87fe07ff03ffcb846880b0497024bc0930093203890389c0e620e66075781d600eb40eb743b003b190ec80eca076721da01da4080605b3032cc15ae058e161813c6c7a0e5c906e491724c531622ad13a9abaa05bb62e3b029a210b0140e1d462041724609c8042c0ea35c782aec051140ea8a3e32e41213900ea289fb04bd233b9196c067e05dd5c4494c588ab417dc1753075d22b3c08845c3e44d92f334bf9417602040104503a8a26fc13f6097a4677219e119e48cb6065d832f819b6067e06a9819a00d1006a80bf90479cb8a48b0b03af2125816663fbb6d1ab190c1acc0de74359035fc0d62070e2e29b2316361d274535043159b89c0eba4567dc3ba88c82d792ae88bff06f321d511abe511207532fe65f82c1388138e07545f82a11000a3026be7478075445f7218287ff825e917740cee4677a19e119e48cf3465b0197019760cbe03300336c1aa6068a035401a382fe411e7062ba7321154c86100a7905ae431821ff81ffc0fff2de1a2dac17a605ea05eb02f5c0bd80c6e072901ca81d24074a076583d781efe0fba03f423f4c0b600c6603f221f2987260cb3056b96f18b7f884de04df83c690eecdb782aec21639e83d6fc90b082c301e8396fd920415766abb00f1a6df3a1392aecc163858604f1b1e8396f70abb00f1a6df3a13900eec8bba8ffb298b115689d4d2ea62ea816ed8b8ec0fa285345325a281ede3c17602040104503bb31ff4b78e4c0d6de481f459006a0f00567867e852028aa6429d08fbc166653031f5d51192321c8128248485184f9027ecb7441dda0b5c863043ff03ff81ffe5b6842db01828182c0c170635839680e5c0e9a03a703b4c1ece07c403f081fa80b620b6703f621f990f98c393065982b5cb6fc5ba144f9027ec0ef084e4b3295b94427201388138e07786606a3c790f08892602c4010011774458c7f31058e02002b0c05770da3202ec01de1981a892602c4018a90d4c86a846a9232d8197c0660032d033c819b410e466a0097f84dd81378137e0f1e43bc2b0b1204086f646f7ab0c11abe0d6605ff035d80dd00de6070d8361c1b9c0e17031f2a405ff7411d10c6087fe07ff03ffcb5728a0b0283028380a100e37071d039d80e780eb203d203d281e9c8f5603d621eb80f608f660475823b80c640634065982b5cb5765b172d9516d191376b0b2585884e402710271cb64c0ede43c323bd9303c8cbb067d833fc1a8c0d4a0821221c8b66431de4677232dad8741ff81ffe0bb305db817e80bdc04d8425e04ce84f9027ec5a6c84e41dbd0400427201388138e0ede43c323bd90884181e465d833ec19fe0d4604d7a99e082141760b59a058e161813c6cb4640ede44df827eed864401912befc4ab5fa849002970a4050d848d8a46af835ac1c360e1a2d67018f90bfc07a84567abf4ad7201ea1159e1ccc465d833fc1a3e0d2614ce02d7917dc0ba605bf217205a640786648ba1c291abe0de605ad368d4167e0f5342a1056085af22ffc2ae8975343c32379d166e05f2035881c38174c5ace45bf21448144e05c803c8a3bd9157cbf0b449d821bdf78544845af4161058604f1b2d190411416160f53424b02ccc7f76c64306b301ac81afe06fc2cefa296a324d0de549ec10b0a2b83b7a080085ae43ff03ff81ffe5a2e4535029ac0a6c071e071f839ec1cfc0eb607a581ed91eec0f7a47bf01f051f0e08070202016c80b680cb3056b8163858604f1b1e83968c0b464077044df827ec092c153c6321835980d640d7306bf8372c0df83fad05dd16a0c1ee4da6c452f8296858588b338c930630458581545b48e3f41468ba1a311a36868e461d032d80cb80cbe03300354c0ce806a806798479c0c70897f462ba18444a5568d51bcc8de746af81ac40d8406e60385035dc0d8c070e2363b6949918a0f6f4567815411a2e8d1a465b032ec19b606680bf906414954c1df2577094452aec0296c1e1e8b331f1783dbd159e59a64882055082a8a345d1a34868e5fa0a32d819760660066d833a80cfc0d53033401a2019e617f208f38fc9c87242d6916b68b4bb01904e408102aac8216168643b841ff81ffc0fff2cc8222680e220732073b81cf80e808e8b0747a3a4c1d2e8e9b065982b5cb42e858e021601cd109c80a07b327599544bb826fc13f659d602c70b0c09e363d072ccf02ee8092c153c6321835980d640d7f0365036c81bbc59ed452d8297c09c409c70737239ad7ddc18084c6c01ce119760d5608f38315d183c0b33022d02bd913bc8a7e053f84acacf085114455a0c1353a9abaa01cd68bdb05cd8ba6d7ddc05020e7159de0599966bdfe3414000a040e73439c2f2d812fc895e24510e6e82c20b0c09e36599e058583a1d166604962854a2d6d8c860d6606f32379d0d640d7f06f101bf01abe06b103610363c0dcc070a06bb81b180e1c59b6452f82968b362c647919b410f6bdc839adb35c59af1156845a13a9d2316466c296c09c40e6e4c04232ec0cd059a61f178742855f82b3c0884055802252f83110de05f2157710452ccc966690a6557b27f8f665e14be053011568b8e93a9d457039a416385860102014c59223ac301661d0b0855d144fd816380ffc0ffe07ffd97c83ff03ff81ffe58f644f90149813f604fe027e027d8b2e20fca07e5a3f381c9e072803a403b1c1eb40f7b07db155887c9c1ff81ffe59082cb103e481f2c0f9747cd01c840e44075c07a783db8196658f439010401447521ff8b2a6840c040d010c811fe0480072b01cb11cbc0e2b456b832ceb1d410050ffc58f42ca4220781c4c0eb303b101d981d9e876aa16507fe2c9903f680f6207c207df03f481dde8f2f43d0a12589ba0d89c43852385d1c348d5f06b3035ac0d7c06b206c5592b85af232cc9c0684e42c9522de818f52dfe22dd033e080084746c902219c0868086a038e038f81c960e53ab612d314906964490f4c07bc079321e71092c4bee4a9e362fc1acc0f7346bfbd8a881021bd91abe06de06f31642c5a3942ca11d48594059505aa8200a23a90ffc0fff040d81038113c089f047d811f811fc071003a0a3a580e988e9e2c7a032cec7ad6172ae8d5946606c1ff81ffc0fff0567163b10e828748456b874c83ff03ff81ffe58d607c903e4d1f2c0f9747cd01c840eb80f4f07b70feac15a60cb307c7361c4b0c858bf2701b58307c7c1ff81ffc51b12c6823b1d15ae3b3e0ffc5870456b83f681cae07b103e103ef81fa407d26c3203bbd092c0a072c5f83ebd166762f2161623e14525d58e83ff158043ebc412a2c4d3617109f809f60797a1e8508b40468023921af91afc8d7f46af81ac41acc0d5e036c01bd022dc589c05abb0339aeee8b4a052d813080c7c8c3313bd0caf032b063e82d722d790ffc558e452581498147e0a46027e027d8439620f00797a1e8523ea045a023402a990aa4a78d023922a1c16dc86be46bf22dfc667a8b8606af81ac416fcb2a919d6836cc0d8c0972062583c1d0f1cac0a428816c1827f586583ff03ff81f940fcb47e70393c1eb40f7b07db01f41b0c9558a0b115746137e09fb05dd161722c643ff80850437c0727d050847521ff81ffc0fff2af595b4c1fb4072c03a603b3c0f6207c207df03f481f968f976c0ba14c414ce0caf032b018f90e148e17470d2357c1acc0d6b035f0362c1bcc06b206c502c2c1f5ed8264567146c40fa49f5e0777a26fc1774366550e58da9049a68f0742500f1e81e5e8482422d0119823941ff8b0120eef44df82ccc11d487fe05ab21690169607d2424121ff86d483c7a1e0f57a8024b01ff82a78c64306b301ac81afe0de22c0496014777c2cdc0b38470811d507fe058583ebd140e7ac2137e0b3305ada37991bce8d5f035881b081b1e0d9f038501b1811d487fe058582ee81f5ed7da452f814a814b40500028101e851e5ec5290783af1e80904846605a58247dafc6492a0fa50401444381110103e89930459821dc08e2882e09a30401447521ff882b6d7b90783a6079302a27d8065d85fc80fa48668067f81a201a943c6902d201e39af760482422c011c908d0084703d0a207d8a52082b0797a1444245411987c5cf1aa080288ea5e3d0120908cc0b4b0239243a11094084602c0a2c1d123e8aeb032813c4d17d618fa08e885ae43ff03ffc159c056a28d881f4916160faf424b02cccae7a57770777a26fc177436655b520872c1e0ea4d34eb9352c409400b8705c50128419760f2f4665019a019bc0688069b035581ab4045a028105fc823ce047242262b25008d0043a43d0a12100c88f55e080288ea450387d7882545755097082d5d16940b4b031f212090a2804582bae2357c1abc57454f58245b81afc92bf5170a1ac412dc06c6083f881f835f0362c1bb60472424522bf8156615e211d48a5b027095d151abe06be06c58376c1bcc5445023922d5d08cc0afe024135bf02bc435781bf61eb046bfa35980de80b5745a50c068200a23a916bc844602ec15b79140e56010faf152d48254570f452d81384130e04c12087a1af91afc8d7f46af81ac41acc0d5e06b7835e80d8c06ee038701bd016ae8b4a05a5818f90904888b23d90116016fc848a42ea02acc10ec0578440fa2bf8427c23a9adf68d5e46af81af81b160ddb06f31511408e48b57423302bf8169404824579215e10c7c86460559848a847522d793d60916e06bf235fd0d80c0ce0358835980d6806c606c981c380de80d9e05aba2d281696063e42412145008b0048a63d9021d816fc895b05d504c483ff03bbd137e36a41b32a3c1d16fe0bd246fb237dda95c1bf21ffc0fff2b4003f281f9c072803a403b1c1eb40f7b07db03e4dad808a6607ff139001dd689bf03033a7787ff15af07540bca5715b05d80200a23a916bc8ffe054b02c2c0facce400775a26fcad143ca84385238591c2e870c470d2357c0d620d66035a035ac1b1606d2036401ac81bde06d106c50baacad168be71e3d012095dbe046605bf22dfc17243c761b328264c0fa084d244d3216a014a6087721690ffe78a5047442d723ff8138e04e203c0a1e31303c981513ec495886598483411d48fff2b2f216501654059603b101ef00fc40f92456b816a91bcc8de746af81ac40dec0dd22b3083ba9137e0b5e424b0af7416fc8bfa07cfada90174c510e09c810200503adea8200a23a91ffe564f440d81038113c089f023f01d051d3c0ad7278ca13909d12aab208028fff2b23220780e280eb303ae21da815af4902080288ea47ff958e1103408ff03912397815ae563b02c44c0c84bb81390976eaa361ffe562a43d303d3d0f680ad72aeca1390161607aa424b0281cac0210205a53040145af23ffcac308a6f0539029cc1edc8812056b82c2c1ee6d0a9424b02ccc1acc471c06ef057887ff957ec1f341c804567015b015a60f8e4585816201f1ecc0d424b0281c09c856010810089511ffe04de04df03c4942ca3bee0dec8df246af835ac0d7c0d6a3d610ad72aeca25dca1648a0796ff06c246c52357c1ad60de6070d016a90b480b4a0834bce49404153c83ff03ff81ffe04320388038980e380e3e0390a392c1c9e8e53072ba396c19660ad716181575c0b11303609c4e8f209c8102014c588ab44ea68a075bbf0400423a21ff81ffc0fff2ac7210c810ce0434043501c401c4c071c071f01c851c960e4f47298395d1cb64393065982b5cab420e2a4272156c509200a0702c70b0c020405ef20b1c3d07161804080531627535d1e02fb817f42c080717a39192300a64b4667228c9f90416b912ee09bf05dd1564023008cce43342fb15196c0cbb034e0354c0cf00d4f08f393b904bf41240124d2cde0ffc0ffe07ff94140a57a556107e503f2d1f9c072803a403b1c1eb40f7b07db03e4d0fa0d565456b155a473c83a776864226f8137e070a470ba1e051dd68d5f06b302f9c1bfe06b20609a41ec0a62ea0a1ffc05e6285f226fc775c3ff8a94089bf27200eeb83ff03ffcaa268ca702988299814ce0cb3032b032bc1fb4072c03a603b3c0f6207c207df03f481f2e87d2431f21c291c2e870c470d2357c1acc06b406b5835d80d7c0dca03740376c1bcc0dfa0359037bc1b9e0d8a02ac154b8a9408acf04df83bbd0b1c211242ec0f9ac9e663ebe7f56058e0200a23a916bc87fe0599829e816ac8ab742ae3546117d4043c043b82df90904881f454782d2c0aa8d18c1f5f040142fb33f5c7f94b0d8596707fe07ff950641fb4072c03a603b3c0f6207c207df03f481f2e87d26a6383bbd137e04962a502feac163454f6278d83c1d302a17f22a6a2156116661a5e0dcd3fab1618054f11acc06b206e58100511d48b5e4599829e816b6c67c46f322fa817d60d5f05bf21b081b1e06e60385015600c7c939a421e021dc0904881f45a7828ec151e0aaa4423bcc58c0f2fca419760668067b0264816660a7a055ba157117b6086f29823f1184bb816380ffc5427056795281137604de04df0293c0f1c8f07424b0281ca94885d81f3583ebda962543e4f5824366a22c1af91afc8d7f46af81ac41acc06c2036301bd011d48b331e3d099a85abc83e8a25421122a18549f90e651c6831821ff81354544b45d902ed823ea869c469d234ed0d3ca1cb465b0197019760cbe052781480148e0ce7068381a5819d60d0b034c035581a0c0d2b2a3701e851396051a25b3b51c9183c0611031c22ccc1926063e451382fac0a688c924d460dbe8200247f113a68826128f07fe2a2d83cbda8c6cb53061383ebd15b6543e42290af6c573c1ff815b40b3305aba2cfca88e8542061f8afa8200218c1139e094b02880272825580534451d018f918fc0638461d813c509e4883f096907fe28e32293c7cd60faf6a1f223a916661eb0422c02d5d0d648b4b494108ea42392239d08cc116e46af21ac91abe0d6606c58361c09048a2602ce106b835f21b011abe06b406af0367822dc098f691a098e9fd58b0c0a28f457e0d388d3b469f232d819760660066b03378197e08d769f6846c87ff94ec81f240f9607cd01c880e82075c07a783db81f1cd3ce42ec02b3c17640bb608faa5b950d388d3a469da872d09c80cb6032e032ec09bc09be05270293c148e0cce03388344c1a2e069a034901a9019bc0d1f078923bed5338058ea7d30400423a222ec117cfd6608008474431821ff81ffc0fff024b0281ca254216507c7b2d4c0a840a9f429e2209c082408934220811e912168b2e0597a2d5d0c620b3f05fb056087ff82a58a38c8acf04dd81378137c09bf052783c491df687725f3583e3d16260496050388595204086f646f7a37c91abe0d6606b581af81b0e0d6a9e670ad7297b14c4512ee04e4090682d79a7088b7a05bd818f018f40e5e074f03e9d152c51c64567826f8149e0f0a5f3582f9c1f648b170200b42a51acc06b206bf81258140e116e047331b1d11ce88cf036121b11103e8d5f035a01060106c06e806e7a2c68200a23a9a6c2881b02070227808a208fb023f023f81d0cd26b161634719159e1020426f026f8149e06f646f7a39bd0e6c8d5f06b302f9c0dd00e1b06e70385c0ab00bfe031f22cdc144ef2baa6ac8c7b072701ef0a6ae4deb68e32163897540530a59705e6a5c3535142f314d491c774b9a7cb8aee2a38c84de04df0293811d4858e2990a284814260a16071d83acc0f4c0f52568a23bdd1e1c9020456782f9c0dec8dee46f7a357c0d620d66036901b780dd00de606d503738134e84d2483ca156010de09860260045f113748b53021f02add1126853a03342440c553410055558d3194206020681c5c902045f3cbf28200a2d799e363e974537829c81df48be757eb0a96298314719137e0ef203b8838ac1dbe0eea07350f9c685943bb9137f471a0882224a0d8486c446c52357c0d680d6b06f30373c1c3405aa42ac02d2880de18fa16bc85d82974a2de816f60e5e074f03e9da5d80bba1de504e408fab47750e5d4b0d09c8120da5ad0eb303d30b8110a600b1aa3f308ea42ca02ca81c9c0e8e03b101ef05bd4853002d622c6a8fc54b2858588e4e074701ef01f3ecdeb48faa16380a6021cb44df1443847522848142c0eb303d303d495a28873226ea52be05dd1160d1dbef96a17743bba080288ea43ff03ff81ffe0abf294f21030103408ff024001c890e508e56039623978a3620cb32954948f0715c13900bfc52a142ec0179817fe51ed426f071895da818f917f4af220ffc0ffe07ff94a101f240f9347cb03e5d1f34074103ae03d3c1edc0ad3065987201163452894b72a1390140f37c61ffe51ed426f026fc96de1dca080288ea43ff03ff8a3625262440d81038113c0451023f023f80e908e9603a623a781966526b2937947b509bcf9f60bb00bba1616213907355495c1cd489bf279082c6848bcabb846eda699c822c1ff81ffc524a43d301ef01ef687c003e123e2819660a96a4a904e402f302c695565493509c8058e15dc21760a3da84de20ab077149ba026fe8f6c1ff81ffc523a475981d881d8e87660767a1da8196748faa16489779e333e9903a9226fc152d47ce0ffc51c5691783f680f620fbea38f040145af22538094c204016fd08ea46599481d0b280b2a02cb031ec1f7607e229093484ca43a0780690f03ba909c805e6a4153f297cf909c705f38b325208a86f646af81ba01bcc0ab7455385aa826f3e7ca906947b509bc09bf25b58eea82ec04dd509c82dea45fd014c13a8547c90f680a9628fd9480512ef3c761dbe84e428fe21760140eb8129d113b2a09bc0bff1e1d12f946f321bd11abe0d66037b50a785dd51eda8e3b47b0a3dc84de9e5b0a9627444f7682ec02a582dc60ef248faa13900d388d3b465b032ec199c0cd6066f05fc8a3a889be0785251151bfe8d5f06af0281c2dc0916e47c1047442c714408288a0f0a45ff83c7da394846c5c8098f9824b0281c2d2e5f4e0b1d46b69d1141060ffc0ffe07e503f2d1f9c0f5a07db146d10bb051b744dd8299809c850be9f2b06061e62246c68b743ff8754084de5abd07fe07ff015a015a43f2e0ffc50f00906945fd0a620a6605339460d19660656065783ebd0c7c870a470ba38691abe0d6606b581af81b940ddb035901bb01bde0d8a02b714630a252518743ff02ee842243bbe0bb051874200af0c5a291056e0ffc4e8844df92dc4777c1ff81ffc0fcb4303516983ff03ff8a2cc0fcb68b4a1760a2dc8def46b30385c798889bb02720271c09c450be28818eeb87ff04080208a0eeb44dfcf959d5021378137f432a0ffc2c30289003ebda2b489bf28ae0eefa853a35981b0ea632092c0a079ba1513942990297c2a78957446b301ac81afe0dcb0376037780adc514642ec13a21080293fd5fe3222ccd2c4ff245af544a49d108bba08faa1a711a768cb6065d8335819bc17f21fb505a5cbd55448c092c07fe0a9e255d11acc06b206e581bb01bbc056e289493a2117740eef450392e18200aff2948bc8a7a020b0e3b42aa41760152d3a228f653c727ca889bf28880aee1586405d8288c217fa88742d7917fe157446f32357ca206cf1845c911b482990296e77ec2d790a5c29014361236291abe0d6b070d838680c7cc7b223694e889df108ea46ffa1c09a1ee8d5f035a02d380d840dea02412a4049d3437fd0e048d5f035a01b081bd4290116b50af72863a26ec09bc09be04df848340ffc0ffe286503f2d1dde878e4783a16909f620b5e6854b3c6c58600d66030081ac80d9c0de205bf22fa8a1a48b8f03014f138599816a91bcc8d5f036101c2852024fcf9f950ffe28592d5e97823cc483ff03ff8a17485a407e503f2d754085d82820a3ff80bcc104568318eeb89069429112ee50b168590ea810bb005e6a0830cb37ca907fe07ff03f2d9f633ed608008474445381151671c361c5202feee0d640dcb083dbfca83ff03ff8a0d40fcb4777b4250a12a8546284ca1958195ea96ea12e2a572a792901552c86c285dd504185af341b916de0b8e05c7817209f624f1b2813817a10a8c506b0200a23a92ae8953c46f32379d1acc0d5f035881ac81b960dde03610363c1aee0aaa459993f5d157ccf13443b810f0103e848244238211a812d3ec416bcac309e39108552030b5e47ff1416ca0bc0eeb576f82df91bde8d66070b8bc109f18f31216bc8cb3161811b4a82b2176075408cb305dd3e54a829232cca0a24f0a57713aa042f1504183ff03ff81ffe042821be03f281f968fce039401d201d8e0f5a07bd83ed876623e4e0ffc0ffe07ff93b749f520fda039601d301d9e07b103e103ef81fa40fcb47cba3ebd0fa4856802d202c4c9f624f1b161813ed41ddecef2a0490df65499c94b851d891f85af21ff8166605aa46f32379d1abe06b106af01b081b1e0ddf070501c280ddc070e148093ff416fc8b9b280003c1d0c00063e451382fac19248c1e061983cbd796c2c2404bfa25f918ae926a3aa307fe1f94818043c74100511d48b5e43ff02dbc14fc4fe50783afca4303c98151f77032ec2fe40f2f43330186815ec88b6045b81209103e8916041d3f318200a23a917d40abe443b810f0103e848245490234c110e0b07448fa32796aec100516bc8a7e05c702e3c157c8af6420c3ee2852d018080c7c85f4030c1a8f8200a2d799f7e0b7e453f02fa8129c0abe44c52263d105642d616bc854805d70100516bc898e56ee02eac103e8847160f04960503855d19e7254f214ce06560657818f90e148d5f06f302ccc5ab43ff81ffe4cc107ff03ffc9eec0fca07e701ca00e900ec707ad03dec1f6c0f9343e82ea8115a44f9542724ed285af23ff81dd6aedf185d269ad17c40b9227c42271c09c407815f94878c87ff0f3110e14870c46af81ad00da406d11e2882ffc0f02899303c6213490960051004bf2f2d83cb423a916bc8fff022313d410b280b2a02cb039380ec407bc07dd81f8808f80f9247d5a3e7d15ae0b1302d5237991bce8dea46af81ac40d6806f606bb837480e040bfa05bf22f88156e8abb42a001720288a21ea16bc8fff279122de816f60c1a060d8183818ee0c7a072f03a781f348fb247d3a2b5c0b484f32458981258140e0b5a5fdda37991acc0d5f0359035fc0d84116e8d8f0ef26606a2c4c9e58ac1405ff8f1f84930235d08d8845c022902ccc0b048af246efa357c6edd3b7a78ec271c09c407365f948e6f8906cf1985d30b7e837424791e6a411aa606c1b081b3e290104c99190e48a42ccc162605aa46f32379d1abe06b1038501c39f39c14c814b609c7027113b859e044eff62c58e2b83a923a9d7e523aaa0b1c10390aba2379d0d62070e0599cef683c52fca477f42d7918160bfa169b975382d72196919748cbf465b032ec0cc00cee0353035581a7c097e48f38315918ae85d016148b6e877321df97e523c4e09c93aee0b5c8acf10e5883c04f1a0aa645b72ccf50b88065a5e658cba87ff03ffc1f94072803a403b1c1eb40f7b97090fff275da31ec1c9c0e8e03de03eec1f248f9f66f5a2b5c0a604baa05fd2750886985aa87ff93a5c9d5e0f96039101d701e9e0f6e07c7a3e39162e0ad339010ad725f70483411d4858e2750a2848142607aa47a921690140e04960e4f0b5a8200afa5d7d48840c03922391d2040849602d20435037b4100511d48fff040d81038113c089f023f01d051d2c0e8645690b0b10b1c0a07979d0401447521ff81ffc0fff057b935cc6a5e23e126e4939a51036040e044f0227c08fc08fe03a0a1d211d2c074c474f03a1915a40cb3024b12b910b1c04e4050392f35f5241ff81ffc0fff272da1e981edc87bc07bda1f000f848f8a03dc22b4819672f8e080087fe07ff03ffc9c7e0fca07e5a3f380e500ec707ad03ed81f2687d04569139001dd6cd81176f934506174cd9502a20187812fc897f5fa0abd982723c2c847521ff81ffe4e2f424083acc1e9e8f5f03d8a1ed015ae0cb3024b12b9109c80a077d254ddf4659938049c06cd81268a1365412fc897f62b7938189c428c77031e4c0d87ff938701f240f9603ae1dca856b9381111d48b5e42ca02ca80b2c0780424b02f9c138e05ac5f3da379d0de886b106b3037480df81b2a055ba17205e7c3ffc98181c8a241b30361ddc0eea981b0401447523ffc09c84df64206012000e448e56072f02b5e5fac281c1ffe4df147cd22b5e5bfc3ffc9bd64de643ae21d9815aefa5e1ffe0fbb07c922b5c9754b4c61ffe4de107cb03e3915a672de15ae120d7d2f07fe07ff83f680e580ecf07df03f481f2e87d266de015a01dde84960503937280b1c153c46b301ac81afe116e7f8d0656993d040044930fd347eb04b88446ba11b1196c045e045f8345c0d4c3f68080d04004318225dc9b024d1426b49365412fc897f62b7936590d388d3a469da32d80cb80cbb06670339c1a1e06a606758355823ce0638601a031597d920c57430f018440c84094a4529210080822096b44d70892824b4d9386772b032694c16b90ffc097e44bfb31ec3a04456f0ea881e391e0e8f2f4281014409afc851a03d0ab0a8587e2dba2fe4a67d430f3031829a21b791b7c8d5f0358835780d840d8f06d581b180db134b20cb48cba465fa32d8197606600353035581a7c11e77fcd0ca70296029780a620a67032b032bc0c7c870a470b2385d1c348d5f0358835981ad606be06c5836bc1bb606c8036d01ac80dac06ec06c5015b89a52097e44bfa12b89a78865a465d232fd196c0cbb033001a981aac0d3e7fcd08d74236220fc104c101a0ffc4d2c434e232d80d4c0c57462b300d0183c0c3703d0a16381666415b45792236827c41ff83a044d240f1d0cf24e4a232f80c3c06a818ad08ea43ff025f912fec56f049d075441e0e8f2f666381209169c0444048fb3318805e426e11d4863043ff03ff81ffe0c9303188195018741cb508958fb147e820c564353235391a9e86a8465b0197019760cbe032d0332c19b60681069781a701a8e0d5b033a01a2019e44b69456712e209924852c052f014c414cc0a67265b1330c1fb4072c03a601ec41f7c0fd207e5a3e5d1dde87d24657825f912fe863e62b7874083aa2070a470b238691e0ecb9903c723cbd1abe06b106b581e851b1606c806c5133180904859c2d750b4e02220232c48fc3ff81ffe0cb307e503f380e500748076383d681ef60fb607c9a1819d5043ff81ffe4ca9465983f281f9c072803a403b1c1eb40f7b07db0f0847c9c1ff81ffc0fda039601d301d9e07b103e103ef81fa40fcb4657818f90e148e17470d2357c1acc0d6b035f01ac81b14116e82b707fe07ff03ffc98d28532052f9320d09c84bee07ed01cb00e9807b107e5b2e8c7cbc3ff898f689c70271131cc1dd6878158ef078c83ff03bbd12fc897f62b7874081e0e84e00f1d09c70271131b0966e8eee47832c77878dc3ba90f00b1de1e2f08ea43ff03ff898084c60424083d691ebe4c0d0f6307fe07ff03ffc98a40f9207c9a3e581f2e8f9a039101d040eb80f6e0ee50772820021ff81ffc4c0c261d03f281f968fce03a403b1c1ef60fb61d5023bad5dbe1a6b44bf225fd61748b7f22b7875440a881d03129507fe09069304c1fb408ea43ff1304c0e980fbe0777a1f4912fc897f424b115bc12741d020ea883c1d9732078e4797a1e850a340502160da50940dbc8dbe46af81ac40d84070a06d3018f9166e0beb02d62c08d31cd30351dd48f9f44bf225fd3a04f9f2092d2cde11d487fe07ff012000e508e5603962125a5724100511d487fe07ff03ffc97dc4be14206023fc090007224394239580e588e5e161621810204086f645998357c0dd0f9de0ffc0ffe07ff839fc0f4c0f6e43de03ded0f8007c247c501638092d1626140e0401447521ff81ffc0fff25e62206c113c089f023f023f80e828748474b01d311d3c058e161621258931440820ffc0ffe07ff92f041f940fcb47e703b1c1eb40fb61e160f9383ff03ffc976a8eb307a7a3d7c0f6287b4170221638204084968ea707fe07ff92eb81f240f9607cba3e6a5b852dfc9746ad364906823a97d2e858e02ca02ca80ec43e940b5507fe076783ef81fa407d2424b016382ae8953c65bb0de6823a228bc14a4cb8f023d2eecc090809ca0449244b4278c16b90ffc05a20463019390afc8b9e17ef08d7423621178117efd761f6c0f935e622ea812362408216bc8b7b031e012580b1c0b3305ada37990de88d5f06b3035780d840d7f08b7415a83ae1cb787ff92dac1e248bff1f1d3e975f3e0f9f82262ceec44bc1ff81ffc074c076783f2d0f1c8f0743d0a3cbd092c04b604a58b06d0dbc8dbf46af835981abc06ce08b704c4820021ff8159e05421f35a47d51764069c469d234ed1a7c8cb6032e032ec0cc00d17034901a901a3e0cbf054faa67014ec0406443f815850ac485a017ed0fff257201f200f9407cc07cd01c840e44074103ae03d3c1edc077244df816381ffe1c804567015b015a60f8e50e5883c03a501ff10ff4a3e6d13e4052604f9827dc1e748f27657ea70d1182406f646f7a1be11abe0d66035a01af80dbc0ddb07070385c1bb44b0302b703e3d0a84cd0e1894046824a4211c9185604ec2313040147ff8853541028a5604e3813881c1c8e13477da3c491abe0d6b2289835780d840db3036083e3d8d8e8c4a0234011c909f08416216b0400423a22b5c8fecc8512552a10c810ce04340388038980e380e3e072d0396c1c5489bf02c70f41c5860153c6321835980d640dcb03840feb4956a0e5f4505070d018be8c5e4abea5424186e04e20b0aa38bd139e2081038d227cc0a2c095e0bf2a965c4d7c313c13f648c621e6a511409c407164717a602119760668067f846010a420bee13670be791cd4a9644dd826fc1cd40ef203b883b7c1c56075203bc0163894002bb85618070d0779c1005951a880e040981638088c0a960218a55786b9c100595028e7f03d303e281024081702c7011182a788d6606b9c98284753284114240a130285028581cf40eb307ab83d9c0f680edf42c71299d8ea80f6b44fd8303c25f28de746f5a1ac41ad60d9306d301b8630bd292913f64a62428101402296c51615a6cb6a40c0a8607909c445f145dd05fc819760f0e458584be50cd00cff0344035280f548de6437a2357c1acc0d5e06bfbc6987b5a282828b0c503427103c39946e89f304fb83cd90f2492f945af237990de88d5f06b301bd80e1060a25dd017f2250c8c77919dc8cef465b019700d020d0a034202ccc8a320b5b43c921bd10a18093b06b3035fc0e100c5f462f23078186e09d242752272d08a405162fd104004e94217700bb4069c469d234ed1a7ca1cb89e949ff073503bc80ea4077802c70b0c02a788d660384128001de68a0a0e1a0317d185e597e189f160e08e8863064e2a1648164e074603b083efc0fc004760477816387a0e2c300a9e3190c1acc06b206bf8372c0e103fad24738aee1288a0a5b052f813881dfe8f1664ef921507e3427ec24a00b3305ada379d0d620d770363037480e1c49d31f178f9e85678110a4e842f9de724fc2d63bc8cbb0677219a01a4c0cb602252158510e40a87200d04014475211189302881b044f0227c0e9c0e9e0407810280b1c498964c601d4113f6499402392297c14b405020280039c90e74c529039b22f9c934004314822a1bd91bde8d5f06b3036481bcc0e17932f06b846b9235cd1abe06b106b301c281b2606f4246602d6d34ea418a088c06be43602357c0d6806f6035d04114218c28283868bfcd08e5044615dc2297c08e486c0435a01ae8152c10c616bcc92345bd8182818340c1b02dc02dd80b1c08ea649e83e9d928e494807ef227ec9296459105dd125810a040500079923d198a520f0a4a22a37fd0e048d5f035a01b081bd5250208e885ae62a602ffc1e148f1f4c0a860217174893e0bf9032ec16be0cfb0344035587db211e715f6a11e910e6e20e11d48df664a206fc8505062e8475238390e108d5f06b301b080de80b5a45ada2d389f7524cd0bb0493707ef228282abe18ba189e09fb054b119d62c65249c1e14c54c44f9028280a040fde479922ee8159e21cb13f73665a4928da90ab0428286d483f7a913e058e1e838b0c02a78c64306b301ac81ae60d7f038402a5a488c181017fc10628cf909c705f38cac4ba9d228491ce43b14a228296c14be04e2247f255d11bce86b106bb81b181ba4070e0ba9a2cddf15c317d2a125d4e90a848f443f723e991e3c878444fd82b3c08842ec57e1748e803ea21e411e16c8c94293027cc13ee451307a3a3ccd7b143ece13f722aa3869231a080288ea45af21118174c1a6b42e4119f10b380b37031f219440ca40b5a46f32357c0d840d8f0373012090ab00aba4415810c51194f3160c08f37208028b5e4417460b83ea21e41890c3c2e9004957446f32379d1abe06b106cf835dc1ba4070e05ff82d79132648b744e3c8088200a2d79088c468d05d305d4d34d68b37084d217200a280abe4415887aa224a2b3c439627d815a621de9197604425d890bff900504014223488f82ec01638080284461e838b0c02a78abb84a228359814be04e206b981c20152c488d420402058218d22110a4c09fb04f9827dc90aa87ee43d1282043cc416b916bc863045dd017700bb4485c460b818300fdc8f1e43c22317918be95090b0aa8204185c07a245bf225780a2c0c470278a1f611a148d0b434323439196c065c065d832f8199c0cee065b819b8198e097a4bf916b882d722db91a768cbb066f05fc82d2e1724462fa5424185e58560b5c863045b5017a817ac05ec031b039480e54074a076583d781efe0fd303bb226fc0b1c3d071618054f18c860d6603590372c0e103fad241121760177443ca47eb2297c09c40c5e462fa3c69186e15090b0aa273c410207a044f9825780a2c17e552cb84d8a40c03f5914141c34062fb1fed2a1209f30b0aa82043d04313c13f647fb63fe9200c0fa2957446f32357c1b3e0bff05af23c6913263f9d03c122f9c174c17534d35a2e49958c2afc16660b5b46f3a1ac41ba51ff2138f1fe60c08f392288a43ca43c1213887f3a3c6a0c608fdf47f3a1fd11fd48feb43fb23fb91fde87f847f923fcd0ff4c57d42ec11ec50c6c0e52039501d281d960f5e07bf83f4c0eec89bf02c70b0c02a78c6430822870d01acc0fd64359035fc13f646cb03e8a2b3c7f8c8400452f829680a040500079721e818f80266d4677219e1196c0cbb41d7065a465d232d819760cce06770337812fe97f2049d024ec089887824437bc26859b909a8318216388f1e860a0635039680e5c074e076983d9c0f8807785618054f1137e10450e1a035980fdc86b206bf81bf08f3246cb1f4d0acf0fac01f6116663fc645ada29681bce86b106e946498200211d10b5cc76142190219810ce0710071301c701c7c0e5b07152b0c02a7889bf0822870d01acc0e5f4359035fc13f60b3305ada379d0d62070e23b122b3c08948cce4334232d81976069c033c025f912febfc64281014001c649caa0e3504b216dd46c31c8d0401635f91d650818081a072f11d5039842c295e5d1d491d6607a603da03dad386895350ded08ea45af31cf118340c1b074f03f791414062e470721c211c268d5f06b3035ac0d8406f4036082d6916b688e6424713ee8200a23a98e64881b020702278113e07504238aff34e1a4b0c02a788d660359035fc0e0c0708239322f280bc405de076bc63c8200a2d798e2a8a6f0539020480f8c8a0a0473a2ccc16b68de74358835dc1ba4055c5fd60ab78200a2d798dd487610204016f00ea48ed744df8282811ce88e64599c706824124fd5fdac23a916b68de646f3a357c0d6206c20373035dc1ba446f6422c01209091c05fe1f751753875da1560159e20f02208a11180a840550429d011608cf8be950ab91c3407e303bcd137e46cb03ea22b3c43960b3305ada37991bce8d5f035881b080dcc0dd202ac11b4919761d7244f9027cc77083d1e0cd00cde0bf90641408988f0b4437ac098aba2379d0d62070e8d87040144752239d7594239a16bc8b331fe32296a348411d116bc863046279160d137e09fb234321644164c0b27039301d180ec20f5707bb81f805860153c4822835980d640d7f037601bf016663fc645ada3f9914b40de646f3a3fec1abe06b10373037480e1c464902b703ea91fc68b0b03f923fe80ff8468c45d305d4d213469ae236a2d7a1f3c8558056781fc11fc48ff71fed0b5e6305318cc8ce08c1a072f03a780b700b761fd3c67585ada37991bce8d5f035881b981ba4b28a179e8b0b037e23ec91accfeee080288ea6335a2278113f12de16660b5b46f32379d0de88d5f0358835981abc06f606e901c381afe06fc22df82a5816163e9f232a0ff1914b405020280465185af22dc816ee2f3e16bcc649079521e798a520efe45f391651e725191c7c94f3920b480bfa05e7a720cba9c1b491b4c8d5f035881b080e140de7202f040145af2b0c02a788b7e46b3029bc0a700dcb155508ea45090284c142c0e3b073d03acc0f4c0401459982d6d1bcc8de7437a237ad16160d5f0358835981ad607aa46af0364c1b4c0d7f03709185d14be7aba16bc85344281014000f248f36629483bdd17ce09a74269221dc1724256a11d4c5ed45090284c142c45f1059982d6d1bce8deb4358835ac1b4c06e1029a214080a000792479b2f2d88a52097f477ba24e817ce134a138e04e2077bafca47874100511d4c5d7444f0227c1d3c08f7047d011c50d7c8d7f46af835980d84070a037a02d6916b68b3722c6018f90b4c416e16660b5b46f32379d0de88d5f0358835981abc06c206e301b981bae06f606bb837480ddc0e070387035fc1b9606fc22c8916f97c94f9de08028b5e62d1217880bbc10ea453d014e0208a8408040b116ad0a8c056e0577a917908b40c3642b2406f82ac015292734c06f055bb043d17ce05021f711ef19f4f916308b123fc6452d014080a0045951e7221e511e768be72294877e85af22e982ea6909a179f0b5e460d016e016ec3fa7179f278d4d5b0e2e5f9487188200a2d7914de0a72039010f943dc439a81de40771076f838ac0ee8f95216bcc54145bd8182818f40e5b072f03a780fc00fd305bb03bc9137e058e8adb04004c0b3ebfa2a5115301e14c56846279560823a216b91fbc96e304fd86054303cb6a40bf9032ec1f4e868806ab0479c17fe0f1f5c5d2fca516be0b0b1f6c83ec908f485a402870462014a485161e8d09c71659144584f9028280a04050007ef23cc91e8cc52915cd8f0a8475312f514240a13028501c701d6607a607ab83d781ece0edf44df816388a4489f20505014080a000f6b43c923cd98a522b9b1def18150c0f2f2450a1817f2065d81459ca0c516189b28c4f2281a13881e1cc50044fb81e4925f28de7422d030bc0d6206d809dd040042d722b3c41e021cb1954815083a501ddc59cd0154119760b6e453b819e04cdccc2a0a68ad1b45cdae0c977405fc8890c04006274a74a10bb805da034e234e91a768d3e465b01970197606600667019f01a1e06a1067f01a90197efc4e63bc8cef432e01a1016660b5b437a235981afe07080473a317d08a4045a060f067c03c9411d10b5c8f6b5698a27ec6d480bba0c0a81388303c8f524bf903c3919763f295c5d21a201aac0b0b05af8479c0f54bed902d2011e92310050e123c8f368200a23a9896c889e044f816382d1a11c60b5c863061e6a26ec14ac0a5b052f8271c09c44410224a217a817ac05ec031b039480e540ecb03bb216380f048f1a5618054f11acc06b206bf81c2011cc88e7621e03f5913f60bba7f3b04014475311690864086b043701c980e5c0e2b4a2821c610b1c44732242073085678872e1f442ccc16b68de7437a21ac41acc0dd206bf81c200ab888e745770c5f82d202d6921a090c94623998c823a216b9189e09fb05dd0e2e93010a7d80c0a8ab397e528b5f065d85fc816163ed90344035580e48847a48f3816900a1c118814c40a52a228a38980b1c153c46b301ac81afeff1a11ccc43c11cf058e0a9e235980d640d7f06db01c208862ff1a1e26877e4c04260547e528cbb0bf902c2c0cd00cff03440352878d21f3a16bc8c5e462fa54242c2a8c2e2017a2df91b14862106b5bf9e8200a2d79126c049c03b083b4c0ea48eaa4753b10701d76ab4645678872c87d08c5e462fa27cc13ee0eae61f48eab8aba237991abe06c2220a03b5d18be8c2a2ea709fb1f94a2c2c821e3afa08028b5e4537814e014e405be071f01c801eee0f7f03e20205c16ee0771477d21e210b1c153c46b3035fc0d980db6038402399097443e003e32317918bec3e503dc22b3c439643e844f9827dc0f388f2644f3830acbf1cbba0569897f233cd157446f3a1ac41ba4406f2ea705ae44fd82ee86d4838ba4c0f260547e5287b845af832ec2fe40b0b1f6c843091ee6843e02d2011988b3d0f291c7c0f7f585905ae431830ec50bd40bd602f6018d81ca4072a076581dd9137e058e11568f41c4ea694451d1e0baa05c6a8782478d227c814143f9a7f3b0400423a2b0b17d42843204330219c1c4c0e5a04df81638455a3d0713a9aae48288a0b9b17540b76c5c760e46438b214d1159e09f20505011291cbe8668465d980383ff03ffc0850437c45e981ca80e940ecb07af03dfc1f7407e847e981f2919660ad7024b0ba71140e437d48102163881cc1638bdcc10b07fca41e886ef04e4056baa4183ff03ffc08d4049621b3231ec1c9c076203de03eec1f7c87e207c923ba919660ad70503adeb83ff10d2c86c48cb386a70fff21af81c8a1a641ff886ae8eb307af81ec50f680edf456bc335a1aa838ae1a641ff886a4072c869904e4056b90d3108640e56072f2a3782c7434083ff03ffc1c7c07a607b721f000f848f8a03b8a2b5c1966ff2e0ffc0fff2198a3acc1e9e8f5f03d8a1ed01dbe8ad7065981390140e3ff456fbad1b83ff03ffc864a8e2603ae21d981d9e876a03a922b5c196604e4546f07fe07ff90b7c0f900f9607cba1f301f34072103b9232cc09c8352f4503883e825c20cb7465d267b10cb80cbb0569819c819fc0cde07c725fc8860886c246c3a357c1acc06b283d304016176a357c1abc415a436021ad01b3c098e44c7a12b885ee42ef103f0fff025c025b81e748f12426f011080a2cc31216bc8952238b08ea435f036680dbc08e64473a263d08b842b505aba243c20be891b123c053483ff1098085aa8a660659832bc0cac0fda07e908d48777c1ff884d407ec07ed0395c0fbc0fd20777ad4bd84ae0853042b01969196e8cba465b0197019760cce06898345c0d4c066a0339033781aac17f22155235791abe06be06f34149823a223a9167e048e1290812090a6889060515811e9088212320ffc426c4567015a00fa4c29407eda2ccc82b486be46bfa1b051abe0d6606b581c280de80e1305aba317918be8c9f287107fe08e98479c82b486be46bf21b011abe06b1035a01c280d8c0d9e2141890601f5e8b3382490474447521ff8149604fc04fb03cbd0f4291de452d8271809c20f0743c721108112c886f0439811e9122c048242ce022bc245454f11acd098615ae17cc0afa03bb80ee8153c612b835980d640d7f82b507fe052f814c4140e0ef20777038a81dde8ad7546f07fe03612361d1b148d5f06b3035ac0d7c0de6070701ac81bde0e1a20f71090914be0a07077903bb81dde8ad751fd047443ff0239911ce845c2104850dc84240e5707e903bbd1fb6b52f501fa138418bc865a465ba32e9137609c603c7232d80cb80cbb0783a33380ce40cde0bf910851159c056803e921108112c8873023d2146009188b3f02d082d5d1f5e8b370311063e85ada2cdcb16c2b5c83d20b5a45ada48341de68b37031f2327c62f5081d15ae4be60ffc07ec072b83bbd6a5e885608e98196919748cb6065d8344c1a2e06a606ab01168754211e7097ca3cbd1f5e8ace02b4013f048301f4a0ffc05310533032cc407e3bbe09c880fe0ffc0fff02ec1062c1de40772477701dc41dd40edf071581d480ee80778071503bbd6a5e8cb3056b812580cb48cba465b032ec1a1e06a6066f035582fe4058e1618054f138680d660779a1ac81afe06ec06ef0378823ce402d0200a23a916bcc18e059982d6d1bcc8de746af81ac41b1e06c606e9105690a540502028003b6d0edcc19b02413067008e288b3040fb00d01dce8b4b048fa221c10963ce44583a2f888404236e0ca411d1120c3c7a023d2f4917d5a0a2e6ff104014233023280adc081f453f857884f9027d877081dba0ffc0fff205c01fb01fb40e57039603b3c0f6207c203ef03ef81fa40f97442b8214c10ac352f432d232dd197484960503832d80cb80cbb06670344c1a2e06a60335019c819bc0d560bf910561195e0656031f21c291c2e8e1a46af835981ad606be0359036280b1c0401498488ea85af21ff882860fdb45df82f1c163e0b7e437b237bd1abe0d66035f037981b0e08e64473a23a91666045809120b578200a23a923ce4137209c816382a788d660359035fc984c1b091abf00360ffc0ace02b401f490b1c40f80797a13f048300faf459987d78824886c246c3a357c1acc06be03593aa1823a223a90c60c10f46bfb04301acc0464037a02d5d167e0b4a05a5818f909048c7e0483018e108f484410519848c8475223997d94239e11d48d7e46bfa1ac41acc06c6037701bd016ae8b4a05a5818f909048c7e028a011600914aed245598307857b503bc81d8045a20672239d14b604c2035f279106bf41b091abe06be2f150474447521ff8819c89bb052d81384138c078e4783a1108112c886f0439811e9122c048242ce022bc09148d8b4363236391abe06b106b3035781afc0d6e763311e311d5058e022d02ccc11ce86be46bf235fd1abe06b106b301c280ddc070e06df81bd016aebfea031f230cc0a240af645590c9287ff832cc177c0bc605e58139080fe8ace056b82b4c0f900f9207cb01f301f340721039101d701e9e0f6e07cda3e39204088561a97a1bd91bde8df2432d232e91abe0d6606b581258140e0cb6065d81af81b3406de06c3835a81a260d1703530355823ce4083427e027d81e4e8f3a6010c02c87ff890601f1e858e3d69040145af23ffc80bc8a6f0539029cc0e4007a607b721ef00f800f8a024b0281c80db01ae0be40b37156f058e14ae953c85998163816b6953c46f3a35980d620dde03820374815de8ab746450c3685af23ffc241a401745bd818281834060e031e031e81cb60e5e03f003e691fbcb52f432d232e9092c0a07065b032ec0d4c0d5608f381638805a40320799213f016660b5b46f321bd11abe0d6606af035fc3d603b8407d923d1916160c3f18ad0b33022d048505794100570ec23aa2a6a1b0a080288ea4238222bc11640482440fa28d8097010fe5e6485348200a23a9119608ce02412207d0a22094f029a213d02624100516bc8fff2005a10300e448b7e437b2357c092c0de602c712f987ff900101f24075c07a78281c0b1c70067ff88eb303b10fa8d092c06ce46b301638a9e42d7916fc86f646af81b781bcc3ff30503bff08503917c8475216501654fa3a5a38058e586105f2059b8fa35577216b211d48b4f06530f9e02414fe8062b4100511d487fe07ff8206c081c089e044f811f811fc071003a0a3a580e988e9e0735232cc15ae04e4152621258140e1020423821bd91abe1afa09c8a9067f5e2d7a0bc805e016fd10455317040144752239d11cc8b3304598116016b6881f46f3223296ed423a91b0e06f405ada2d690b3899aa0c7c86c245a510d483ff032c819663f6e155ca4b5592b104574770be77dc507fe07ff815b00ad43e5e16bc87fe07ff818381fb48f9a4659921782d72fb24810c386831f4fc2d7e200cbb7e230bba1fad051823e53f0b5f8f062a977409a0411ae846c5fc2a74a10bb4069c469d234ed1a7c98f9465b0197019760660024f2f898200216b91ffe3f0b58ef232ec19dc8cef4679a19a019f60cff0344035181a940cb6032e019800cb4068a03470fdb116be3247029e3eec97880fb65faec235d785211b2080084744413822980aa2847a42be019c118ac866006ab91e78200211d10cb40cdb186c840682d72335919b49cb5465b019801954069c06a9835487d922dba0b5c8b5f02a2018787e82055151f7a3369396a866006550354862b4345d5a90346e0800847444fd0bba04d0208d7423621178117e3c29023d274a0114c196363bd0886218508ea4385238691abe0d6b06f30362931d460542fe4b3867e44096b48f921460135c430a187604f07d570cb6033f09b38353232ec196c0668066f033ec19fe068806a3035280cb432475e23087e135f3f0d08e93f0b428c011012cc433783bd8fc2208008cba033c2c06823a2337819f65b020800847442d7224bc09300932038901cc41d5e0ebf0753212f919dc8cef465b0197019b60cfa023d221cc0a1c266e13368cbb19f7093b1e5b097f82a8a1080203423a9141410d84473a30a808b0062e4aa08482847521119ea8c10050818043203888fa910c083e843869040058ef2110019dc8678465b032ec0cb4067e06a3819a00d102f1018dc88929958249d8233142683182315918ae8c3a7cbd0cce4334232d819760d5306a79c9f8200211d10c60bea84c01afa9918740cbb0e4a033ec1aac097f431c2bcc1143c06410433010d04cfc26f8137ef4920c60868806ab11368e4d89ebcc01c726c390e600e5498b0b20802be9c16bd073407152c2c85af22dcc0b782f3e09340936050384c4871301cc812ee058e7ca90be710f510204d338de6969b245f120409a670dbd04960b590401422302aed156e883302bb03249144e2d2c10f506f646f7a357c1acc06e8070b84189f3bc2ffc737c2ffc78bcb4b51826853020ef05110a6904014475221ac10dc2aee0c7c8a2719250ee645678f975149e0a4b15efa16b90c60854202a92af981a2e8c56462ba32d80c3c0c3a034e0354dd534307c31c49e3532ecf96909c8b0b21dcc8acf1616226ec41e021cb57d72c301e838f9210e148e1a46af835ac1bcc0d8a148092f98605818115dc4f3507a543e0815dc251140a640a5b052f813902a78875206b301ac81afe0b3305ada37991bce8d5f035881b981aee06c603870f8697c565d4e11d4891a044390e88200a2d79088c05f2064922fe816fc8b96055f2f87810f48418041588e78200a23a95abe04865a9d04014475211181dcc855811f083b9d7c1885f2055da2add1066087a42433d5385af218f90bf80c0b57cf05d803020100516bcbd55424d024d8126e049c0204020580b7807524272017987b3e8abf05ff817f820ae863e459b8f690092c153c4aba235981bcc8de746f5a35fc0d9c06ec06ef0357c0d620d6b03610363c1b740d770363036980e1c06e1023a223a9140e04c45e1503aad7b661a8f5e86213480a688c1e0286028ac7b7488f60483011605afc851e4239221bc08d00ebe45858b0002fe4047a5cd92110023ce88924e558d538475211180904887a048d82af915dc11ca11d4844605298289c0a2806460241221e8169c0abb45658247d08cc08da02b70af2827e03aad0a24049606199a8f875da2b3c47c220f010e583af9092c0a070a9e235981afe0db203720378815260b331ec4a27d809f80eae4755a11a1294423a90b5c844605ada37991bce8deb46af81ac41ad606c20373035dc1b4c06e102ac02aed156e853a02a822a1816dcbd6c0241221e9169610e942692327985dc23a95a580486029a2276808e486520755a11a00c7c8c260757231f87aae97f2466da19c1196c066003530355d76947a583972bb4a208a10207aa1081f446784728243087a85af22e9816fc8b8f02e40f4fd0bfc063e459b82add159405aa48570379d520206b103773d3e9e828ee68200a23a9088c0b5b455ba2af91bcc8de746af81ac40dcc0d7702ac22b282ea69c8345138122010f4841815ed09bb026f026f85770bd2445f3bd2283b623a9c81042d79174c04961e8b23a9d1d548bfe031f22cdc144e0b5b4d483d0c85af2408016fc8eda43b622e3c17fc063e459b8289cd47c100516bc849a049b81348753c37fd5266407a47c20ee7424b054f11acc06b206f10f3f01666f392080288ea45af22f880be41a6b431f22e9c0ba80b4a0583a43a416b488cf06f322ccc103e8d5f053f81b080dcc048242ac021d82ae42d7979b8a901436221ad01b9e055805d32be785af22d6d1bcc8ba606af82df90dcc055857b906e846e92357c0d6206c206f38a40480bc19b90cb833fa196c0cbb7857040144eb8253c260811c2108c247e1ffc07e403f30393c1d1e0ec603d603de81ef607da1a9c03f3d76623c3079510cee4679232d8197c069c06a981aa023cee61e156e8c92429d03078154c914718af0ffe1e40af291137ee8f61ffc3aa042ec0e8f512ee0ffe054b014000a040f3f43cb2f24d738e895e0bf9225f92faa336e79223c4f0f0304744c0f260541276050c065d85fc819ec0cfb034403558132411e704cda294910e64ab61ffc38ad42ec0f0841dd689bf054b3c54822c0167808780a26091508ea45af23ff816fe0b921b328f0940fa084824233011100b50051c123f04004200a16b97174b1de45af824f819dc8cef5788032d80cb8065a03308101908200872053b8207d105488cf69030ffe1e278f0e43c0c3ff85dbef0d616bc8ffe05f38bb7c34d68b7f05c902e3c6cca07d042ff02ffc0c7c8b3b0513832491c368e1f46af81ad01b3e06d434d90ffe13ec01f4117f40bff0d35a1e3116fee2ea27ec10061ffc09f204fd8f084775c281de10c1a98e43417c9e12411d14d8c845e61b30be709a90be760470b3b0619814486494ed1c76b885d8081022ef8178c06f646f7237bd0df08df246af81ac41acc06b406b581af81b240d9a036901b780dd00ddb07030365c0db40dbb06c381b401c2e0dae06ed035a85d562f041d52045b8181c08ea47ff0ed9477cebb3e022d0239d08e0b36103e82efa911940bff0241214440a6886520a3d0401440fa253ddef43ff80f2c84e61dc283cfd1ffc3aa11dee0b52c3eb4131117fe25da08008401423a223a91ffc0fff056f0ea840fac8c3f133e8eeb808e08452022c022cc0904881f448b020e817fe078c428b0eecd149411e746550354d1aac8d57465b032ec0cc00671034d032e80ce00b2f0203211e90870242e08e88c565cd921a991434426608008401447521170772811e7062b21a99196c065a034a034bc15b40afb4545010190820081f42130232809888bff02412256d13260a265d3b05ae46a9a1aa91aac8cb6032e032ec0d4c06980695034ec0c548ada06130434857dcedf8080288ea44732239d119c08cb7591040144752ea840adc3b6e0238223381196081f4241229fc0b3c087602bd22af90be430da080288ea42370116011660482440fa28d8097013da1ffc04de04df01e310f028bfe031f2289c6aa214d216bc8ffe1d502e2b509bc09be178221e310f02870a470ba80c565920d5f06b3025381b3406b205bf245b812de263a1ffc09f6027e03cfd0f2cbb3e1c56aec3941fabc12204086f646f7a37c91abe0d6606b581ad80d7c0d8706b50baac22dcec661ffc04281d85a27c813f609f6027e03bad1e7e879642720ec39204086f646f7a37c91abe0d6606b581ad80d7c0d8706b50baac080288ea422d011c1119c08cb040fa1209129e0a7f043b041c9c56a477923cabc121ffc3af81cf20ea8109bc09be04df81e310f028eeb45038e2b56ab82f0443852357c1b34098e5c76098f87ff017607598ba3d42d7218c11ffc09bf0b58a196919748cbf465b032ec0cc005000281033b81a1e06a6066f035581a7c0f3f43cb25fc823ce3ad446130184416dc86384259028bc12f684e814a505ae4629abb49187c0a1b05b727644094025ee1ffc3ac66dc308cf02330207d115c120a0b5c863047ff040810dec8def46f92357c1acc0d6b1a97a1af81b0e0d6a032d232e9197eaeab065b032ec0cc006a606ab034f823ce3aa4062ba3159754207d6461d018780c708c1f16dd0ffe02c202c2d16c41628f584e79074ee842808e983ff80858352f4775a32e9140e0cbb1c56a3378194e0a67178225fc80e148e175089280c51abe0d6602c2036680d640def04c72e3b072d01e06715aaf0443852385d1abe0d6606cd01ac81bde04015cfd8b5e9d2aa12402fe48cdb466f232d819760cee065d034ec23ea3a5c1c56abc111ffc3a640775a84490b08e80e1ffc17ef44bf274080f188bff03e822b3d5a643ff8140e05020775a1e592fde9d5112fd0ffe1d1c214c4748e8ace05690e8680fa0a1cb0503814081dd6879653f7383f9d1f83ff8140e0eeb5cf601e317478b6676cf30ffe05dd0281c775cda6c609c100516bcac9a5db538ad46538297814ce2f0443852385d0e188e1a46af835980d680d6b036901ba01be606b206f781b441b9e0d8a1d0ca3ff8177411f54775a872c0fa08bff1cab078c87ff394582d723ff873ea3a0b456702b480fa0a1cb1078072e44f1a0aa6462ba17105b743ff874060eeb5cf681f4117fe078c44c9b8e887ff0e7f517fe07d053c68b76508943ff873621e3272aa907044b70263d12de10b2103f05841cf583ff842240eeb5cf601e31686ab4bf686909aa73c505ae47ff02b480fa0a1120775ae721c1fc299814bee2b60b5c8ffe1ce38e2b5194e0a5e178221c291c2e870c470d2357c1acc06b406b581b481be606b206f781b441b1409931c7522b48707e87d045afb434823a23ff80a000502079fa1e590a2c095e04bf233b90cf08cb6065d8336c1aa6068808f3829490a180a1a08b990c79cc70a529c56a329c14bc0a67178221c291c2e8d5f06b3036681b5e06b2036b037bc1ffc39854bf92336d19bc86705089245b8196c0cbb0330016100d4c0d3b06ab899f558008c1e14a881e592314e5be1a1e8688465b032ec0d380d5306a78315d52a2315a1ffc211248b7080c50b08098e5c7601e0572da8d0f4344232d81976069c06a98353c18ae8c56460f0a5440f2c91de022d027382774100516bc8ffe1c7f8e4585bf42d791ffc065a465d232fd196c0cbb03300343c0d4c0d56069f0e3fc18ae8c5645bf2a54409501e5a23a6e50e715ab952507e2f049c56a32ac5e08870a470b2385d1abe06b106b3036681b9406fe06f7b8f88569087303e84e4fc140ee1d20d100d5633e70b5e47ff0329c0a622f0443852385d1abe0d6606cd01ac81bde11f550e581a711a748d3b434f21f41196c065c065d832f8199c0d0f067f0342c19bc0d56068305fc8721e0bfa05bf2e4680f02894e604d040147ff048814062895202540207d0f2c84b80286091e479fc2d791ffc0be705f101e0516fc92204257091fd12e40a3e028603cfd23e45f5e10e408a65803040147ff091fd12e6050c040fa253c3cb441ec20e0898f4200a2d79175c0b7e4603a29ec12a40aab4547081f85af225388e2c2ee8085804004200a11d111d485ae45af23ff865c88b6f05bf82f887174078158132ba74134e893a02e6012a812a60482443785fbc12feb067040fa1e59122c17f20677233bd0cf08b6e441d011e9196c065c065d8c3590cb40661033401019089888ab054d082a98ef26079302a0cee465d85fc8196c0668067d81a201a8c0d56034e38808200211d10b5c8ffe1c3a226ec09c804e204e383bad0f18878144fd810b04fb0181e4c0a82ee8197617f218ef219a019f60cff0344035181a940d5606772479c196c065a034e0e20116be093e17880101910e408924220011e90a1c0a52426b099b82d7218c1648e0b6e5c29a12c0147c0a1e1980217e031c422c8115e4c1616bc8ffe1abb0daa40f18b7c045b782dfc17c4383e0775a27ec6d468dff43812357c0d6806c2038501b80707e0ffe021602ee8617c366503e823ff85d560534450b8e14c61781e060800b1de4c0f2605419dc8cbb0bf9032d80cd00cfb0344035181aac3247032d0479c080c8a52443f014615f6c3ff9b4fc16b91ffc37f11c0c0e0a9159c0ad203e82872c16dc8a8619cd25fc90cdc8cdf432e032f80d24069014ce37f788e20304d5a3630be06ffa1c011abe06b10361035dc1ba4070e08b704a995d56053454732145146fc16b91ffc352f432d232dd19748cbf465b0197019760660068781a4819bc0d1f06ab034f82fe4299c08f382db96fee11c409532ce5c0950094e079fa1e590f0289f6028b0143052943ff8159c0ad203e82110817e48c5e11d48b5e47ff035790d6086b248ce2357c0d620d66056702b5815a40d9a06db81b780dd00ddb037f0361c1b9c07d042ac0301d18e406521755814d16f98842804c7a17300950094e05152244c0910157a11d48b5e50e58dac845f48b9702e6012a0129c0a2a44898243857b423a916bc8ffe1b740dc8d17362ea81b93a25dc6ef63784456901f4147c207d656ec8de3d1abc86b043592357c0d620d6606c9036680da406de070d81bc01b0e06d0070b8baac132605fc05d702eac0bac3384431f226295bb80b3b0649230cc12b6ae9d024122478874c2d7922dc0bae04c7236691b3c8d5f035a01b080d802eab3d6111c40609a37fd0e048d5f035a01b080dc02eab5d5b05ae42140215810a6352f432d232dd19748cbf465b01970197606600332033381a1e06a60675833f819bc0d56069f05fc823ce0b6e5bb004671b9dc3ff8159c0ad203e821108112c886f1ba0826391b348d9b43672357c0d620d6603610367c1b4c0dbf17558264c670889a705f7028ac0f0289b3426d2265c12d489f614a5047447ff891fd147c04841b56043a8200a3ff823880c134953226391bfe870144b98357c1acc081f4361035fc0834094f17558239d0f2c85844da70ffe0775a27ec0858bb7e16bc8ffe05bf21bd91bdc8def46f92357c0d620d6606b5836680dbc0dff037f0361c1ad40c13456702b4817dc0c07432901f4108842eab029a2dc001dd689fb021602ee86ccaa1cb127fa4d3907d245b86d64898e442b0214c6a5e84ae032d232dd19748cb6032e032ec199c0cfe066f033d809b489b24bf9014600990b6e0112d0ffe05ed82f9c0be40781460504711b6fc10b0775c21cc81942d791ffc36b105bf2af205a3606f646f7a37c95a940d5f06b3035ac1bfe0d8706b5046e017dc07d042210baac0a688a171b5203bad61ec92a648b7024e8131c84ae1b592215810a6352f432d232dd196c065c033e033f809a084da4439814608194872dac3c3ff817362e030775a10b176c412b848fe8997135f0ffe04d50d9481dd689fb6d33042c4fb10ffe05bf82f8818268ad203e8210b01774d99617f62bc8618d0ffe021602ee86cd036791b4822f9c0f02a7d8686b0b5e47ff0304d17f60ace056902df90fa086f646f7a872c4fb024d35b32a357c1acc0781449d093fc0dbc0d871755885b429a42d791ffc0dff43802357c0d6206f606d302df917362ed8456702b480fa0a1cb0eb928725a1a43ff816fe34354200216b91ffe0acf10e5883c03ae4a4d345b7232ec150c278d466f01541161c17f2020a0777147cc14f212ee36214214045b916bc8ffe06af21ac91ad4919c46af835981ad60ace0569035d80dd00ddb06e70385c1be407d042ac0872c41e011f5042f0cd84303e88ea42d722d79088c0b6f05bf82f8816dc8a8605ff015410c7c853a059d818600abc9fbb457b2289c121c21ea16bc84461b00235790d648d6a46af835981ad60d7606cd01b780dd00dff06c3837381c2e0df204c72263d12de0b7e575582f8812a405cc04a70d79517fc04dc043d218f90a2814d216bcb5dd1afd236691abe06f6303f040145af22639131e896f04b702df9103e86f646f7a20dc10640d5f06b301b780dd00dff06c3837381c2e30c60609a2b4817fc04dc02ac018f90abc86486aef0b7f07ff02fb817fc0bff03e82d6180f02840143ff03ff81ffe0acf1ad9a24e80950095203cb2207d0a18096e04c7236691b3c8d5f035a01b080e1406c01755818f96b128c7e1a97a196919748cb6065d819f00d420cf602f7155482d721ff81ffe098f5018836691b3c863e46af81ad018fc06c203600baac6b1288561a97a1969196e8cba465fa32d80cb80cbb03300339c0cf806a10349033d81a3e0d3e02f70264853380b6e454301589111c099e44cfa14302524872c45b691f566c3094e04c7a36691b3686ce46af81ac41acc06c20385036981b7e063e45138d5445d5614d216bc8ffe026f026f8137e078c43c0a3bad17ce354145fd8d5546ab80b7e44a70263d1b348d9b46af81ac40e140da6037d02ff80c7c8a276a890401437b237c91abe0d6b06cd035a9960c2d7917fc354d19648b7e847521470136e2e9d0905094e08b721ac91acc0d87070b8baac0c7c8a2742bb04d44559818605cd4304d1bfe8d5f037b02fec16bc8b7e44a702ffd16b4313c0cb0352c47ff010b01dd684e4028202f2d9d7c100110ac0853080d08ea47ff0ced90bb00bbb0e1a21784179606f646f7a37c91dd68d5f06b3035ac137e06be06c901b481b5e06de03740386c1b0e06d006e70385c1ad434f1424801244092405260bf92336d19bc8a0a065b032ec19dc0cba069d825f912fe893a0ea8874080f2c878c42710d3cc0f028be702880c08c0a68851c090505ae587d9ca987ff0d39513e40a5f052d0140418b40f3f59f48d0d00fa0860465d5343d4607816b969448b5f0607018c11ffc34ad1a5f81f4117fe078c4258025f919dc8cef433c232d80cb80cbb066d819e80cfc0d53067d01a880cd0068805f7017f80c7c8c7e031c228c8660084d8592384c887ff02afc159e21cb107802a183ae4855802a8232ec0a740668066f01131320a086f03c0a2f9c55d43ff813ee079657558d2000fa08acf05430ce680f18851a68890ffe1a2301e311326347a44fb81e595d56347b03c0ad25869001f420800840142d72872c5bb232a905b727771127c0cbb0331019e0097c895f02032104014ee0872040fa20a9119c045208e506040475217f80c7c8c2b660b0be75835040147ff0d0d00fa08ad2185d218100bfc063e463f0d1a80f028a2704d3a13491064c1a60800847442d7218c15dd031de4677233bd0cf08cb6032e032ec0cb4067a033f01a701a8e0d530330833e80cd0068819e222db95e200638454d024f8080c8a3204390d019112489ab0220077b04cdc1468687c8ffe04fb81e595d56053442891ca087ff343687ff03cfd13e633e919f80d07c0f18b43405ff87d082d723ff8159e21cb0eb922db919760668066f0777108989905032d221bc0f028cb605f3833b812fe893a127f84d482d723ff80a2c095e04bf233b919de8678465b019701976065a066d819e80cfc069c0330819a03bb80b6e43e822b486174b3c4454d011d11ffc0bee02ff0cc0109b084da431f21040094204c84224011000994082a423d212b008a408ab03cb230ac0a24277a1ffc04e204e381e310f02aee818ee31de82d723ff816be04b204bf233b919de8678465b019701976065a066d819e80cfc0d0a067d01a880cd006880eee01f411ffc2d5e428b0cf3409900bee09b1040042d72c91c6600840642e7021f813cc846121850400423a23ff8112e844c45ff81e310880087e231b040042a922a99107c0412080d32e544f90292c0a4c0a3f19c92139067380b1e64630442044ba3339199e8cb6032e0196819d40cfa04b50431d080085ae53342ccf5150e05c247a30b5e45b7b29c822102fc86536225e0802916e09532263912a445861ffc0eeb44fd027cc13ee0f3f43cb2ce0d17c405f2058f02d79410293b81c1d2ea80a69040142d723ff866728ace056901f41439620f00e940cd8441028e0e4707a384d1abe06b106b5835780d84335f437d01b045d560b7f061702db9150c0550429d02e6912ac081f4467252882c209e356ecc16b916bc8ffe06eb81bd816fc8b9b05b72b76441028e0f435881bb817f6078c42210225d199c8668465b032ec0cb40d33199eaccfd15ee054202b7015410a740c2f022d0af387ff02b78589410010aa48aa645439eb587ff0cc20664407d6598922d790b08208147072383d185e045a06af81ac41bae06f6038501bb80adc0b7e4579217f0167618fa16bc858c0625011a041028e0e43842357c1acc0db3037b01c0416fc8c1345d70295827c42d791ffc2bcb03e822c7841028e0e45fd11d5849f0177025f42dfc185c0b1e65f905120649214d1167c0a3609050400432d019f82412101a1ffc208147072383d0e108d5f0358835980e14070e03808304d14b604e205f701e3165d207d042ff32ab82d722b3c4396182057ed31aa65c50b5e576f8b7e87ff0ca91137604de04df026fc0f1887814775a2f9c0a0832c905fd82d79652c8b7e44a7080c417fc063e4513885755d5688df08a586c28200a1bd91be48d5f06b5836681ad4116e04c7aa4604c742ff8a1c438391c1e8e1246af81ac40d68070a06d30367813148bfe04db018f9144e134a0cd8aea4465f01768096472925ac018fa0c2818fa0cb48cba465b032ec199c948a0b5c846a05050c90d17360b5f194421390163cca5a199c8cb6068f01a445338158a16bcb2315894abaad0d848d8746af835981b340e0e03590317d22dc0b97131f0400423a23ff81ffe0eeb42ed02c7864c28ace056901f41439620f015a622a184f1a8cbb02a8233280cd00cde0eee264140898865a432f21048196c0cbe021d2339c19dc0d07068983418120e04841752a76384bfc2d7964bc31af636b040047ff01388138e078c43c0a12c063bcaee80677233bd0cf08cb6032e032ec0cb4067e067d01a880cd0068819238c36c203411d10c6087fe07ffb0e6858f016b916bc8ffe190e2139064628b6f05bf82f8862528b6e5755a872c0d8487d046af82b498d5c77446442aea819158baac403ac5b216bc86c246c3a357c1acc0e0e03590317922dc0baf131d0b5e5894a2df95d5691e61bdf047442d723ff81dd6b1f5456702b480fa0a1cb10780ad3116dc9d28065d819a019bc1ddc42262225d0cb4865e4220832d8197c047a467701a581a640d2b04838242812feac2905c581541154c8542056d815d0589416b916bc8ffe18dc21388138e078c43c0abba05dbe30ba58e58c77919dc8cb6034e02db916fe0b7e437b2357c1b240daf63b930c3424f097f82d7233b919de8678465b019701976065a033f01a701a8e0661033401a203bb80b6e449f2f458200274a11536069c469d234ed1a7ca1cb065b019701976066006670343c19fc06a4065f8bd18226421c82034c6bc5d840b5e45bf22f881826870146b301c2107441bd955488d5f02f9037fc609c10010b5c8ffe024801244092405210292029382fe48cdb43372337914140cb6032e032ec19dc067c068b8331819fc0cba069d8c51816dc8b7f18bb83bad606285dc1615025f912fe911a42c203cfd3a040421049f075441716078c43c0a1e590aa084e2028d02b385d842d1b58370ffe02720c5ad15a407d056ec884486252a0e7100e894e040fa81ba16bc8ffe08ce0471022dc098e42570c5250b08058c137881f590fa0b15705bf21bd91abe0dff0609a17c954c4100108028ffe04b7825c812e6078c479fa207d08200406443f02a28118e108a16bcb1295073a35187ff02e6c62448584189483bad080085ae47ff074a05d4ab0fb04bfa12c8096005d104b301e053aa20f3f43c6240c9138e0796428d010505836855045672d1b85af2139061ec20e705bf2317d0c288bf616bc8ffe187a82df90dec8def46f92357c1acc0d6b06cd037fc1c2e0d6a1886a2b480fa0a78d42ed03bad163cc3da1ffc144503c0ac3ec1dd684e40953245b81826893a04c722f6c618c0bee0257013410f18888f09b51d281752a25fd12cc049e206504e441f5040042d723ff861d20eeb4e940ba9512fe85d104b301545082840ca09c80616058f20f1824f021c811248440023d2143809a0899b42f72190009ac294a10fc30c5218508a608f50401585ea85c831823ff819dc8cf2465b032f81aa606a8062b2315d0c380c1e031c22e690c2209530f2d05f23941051805f704da82002609112fc8d3e44afaee98529ad6184250aae82ff0289c31f43ff85f7e078144e382f9c606217f218190c2306144869c50e5832d80fa08cee02ff02ffc12feb02602ec0af20288a863e4513afc882d722d791ffc0b6e4e9402dfc12fe8b7e4677219e11bde8cb6065d835980cb40e170eee01f410bfc0bff031f2289d7e7416b916bc8ffe183382db93a500b7f04bfa2df919dc8678437b237bd196c0cbb06af835980cb40d9203690386c0da00e170eee01f410bfc0bff031f2264c195c0a2704d3abc6c10ee0fcf44ad230ad6b041001080288ea45af23ff80d388d3e50e5832d80cc007d04677032fc0bfc0bff04bfa25e90f1885d805dd012b812be095e07e7a10191e7e86580208014041826abc806ffa1c010c7c8d5f03588289c1abc06c206cf836ac1b6606f606d30207d13260b7e574e8254c090484e60469028d827b424e9810c100119b68cde5781232d819760cee069d874a02234842112fd0a5e0657032ad7f8428980878135217dc3012434e234e91a768cb6032e032ec199c0d0f067f0337819ec0d560264300482d722d791ffc0b6e4e9402dfc171624ff05bf2bf3917fe07d0507802b3c55343ff80d388d3a469f2872c196c065c033001f4119dc0d17035303458197e05fe05ff81e315fd68a5e0657018f90e14870c46af81ad0d45c100108e8863047ff0bf1812fc895f1623810190aa28411049f82a2d112487964220026b80a20047a57e40304d5f9c1c3407e7a479c18ac8c3a05292287c31c41bd91bde8d5f06b301b480da069b21bfe9a700e01063042ec012f0579004d8431f228c8f5d410010b5c8ffe17d2224f8093c0b6e434e234e91a768d3e50e5832d80cb80cbb033001f41199c0d0f067f01a9019bc0cbf05ff85fc8080caf100f192f9c4bf92336d19bc8cb6065d833b81a76af021ffc2f5103e822ffc0f18aee8177083f3d5f08097f4e9421a711a748d3b469f232d80cb80cbb0330033381a1e0cfe0352032fd7a6c1001080284744475216b916bc8ffe0677233bd0cf08cb6032e032ec0cb4067e034e0351c0cc20668034402db95e200b7f020322df908200872053b81bd91bde8df24449220a91abe0d6606b58110008a406be06c3835a808f4881f4483022ac09048796449382328140c0b1e08e521cb0567874a04a48733208008474578805421080c850e04392c0184392f118200211d11ffc0a5b052f813880f18af1002032104010e40a770415212b0112484520220011e911560796461789de8200216b91ffe093e024f02db90d388d3e465b0198019dc0d13068b832fc12fc84064210815450a788adf02b8ac8a867927251197c0c93032a01aa00c7c8c574513830796b0410190c6087fe04af8448910fc0518044921369135e899702fd21928529432b8195618fa0b5c8cdb466f232d819760cee068b834ec16dc9d281346897f82362235d0800847442d721150114e18f9023d22db93a5008ba049f0658c4bfc47282034336d19bc8cb6065d833b81a761d2830492ce14bff17f287ff02fe80fa0aece50e59d2883590372cd2e43ff85d5c2eba176103f3d1774bb3a0c6091e7031c230ec629c3ff817f40bfb03e821e3143960acf0221075c919760668066f2b6185050aa7d0be40c134380a35980e100c2a18bf0ffe04f9027ec13e609f707e7a3cfd0f2caa9f5040a17c85a881c220b089bce0a688a2b5bb108ea44950249c2414285c14b4052e549b1d2812fd0cd64336232d8197c069c0679074a1621c2f9cb5cc10b03bb410010b5cae811734a24bc0930093203ac01d800ea28ea656ed8a62c137e0534451582fec17dc0754426c219f9196c0cee033e025e9148c133a0800847444330219c0868071c0725838a90e2caddb14c5826fc0a688a2b05fd82fb81c5e89b3433f232d8199c067c08c0214904cfc100108e8ae17171c2202808f008f2039a23a2c1d240e9a0735a26fc5bb6298b029a228ac5c76858405fd01d09159e26af44fd8600d17741c9b065d819a019fe0d1f06930355853381c9f431822fb817f60e6e4221026cd08948ac644cb01930392825fe5c4c23aa16342a6657552e3547ab03d6d6164b8c85c6085905bbb0f7603df2c2c84752b87d1f74078243bb2b76c531609be029a2b8800bf8063e438524fd51abe091e2e9b05844c7908ea45af2b0b116542dea424b02c7c1756432611d48a0b050b039dc1e960f5707af0b4505c088c4f168e236fd0dc08d66035a01c082afa8bfa02c2269296988f6b87ff0b7c51eb4a49916fd02639092c117c48c306de8367235981b7eb47208502d1c45af236fd1acc06ce3d7708ea47ff0b77d0b280b2a16f48fb682c717bc96988fc7824b02d790b588de6437a2357c1acc0bae06af01b3891049af42388997e1f6eb0b221621006344c1b7a36a0120a0b089bc611d48ffe0609a37fd0e00870146af81ac41acc0d5e036101b980e1406c606e901c381afe2dbb426f026f80f188781428e028e80904863e459f010f05afc324a080288ea47ff0b6901dd6adaa0241228ec0c7cada5040fa2cec08028bfa02ac08b5910642aee08028652031f2b57c103e897324410401447523ff813f60bba16be012095b1c063e54838324c14740f3f43c62b55d0b080b0b03eb2167808b0047255de9eab8200a3ff8167c2d5f06492207d1074111a465d819a019bc17f216bf221bc08988acf493d0abe4577048a823a218c11ffc0916051b0147014760f3f43c6218f912bc0c7e0872233b90cf08cb6065d8336c1aa606880bf9011e923ce06384529230ec14345f7e5790b50e1676324a167caef617fe1e3211d48a36048f0246c0c4c058a160f0bba04af0439119dc8cf24e4a232d8197c0c3e5a8d08e742392211c40fc8f843e8417c80ca418fa196c0cbe06a981aa0e4fc5fe0609c2d790ca4063e42f902cec18268dff43802357c0d6206f60387041a05bf4b4c514160f5603d72c2c822109b39696a3d9c0fc207ea5859120d5a5308ea42ce0122055dc23a95a048a120509828581d660f4b03d303d5c5a282d04568c0b46c092c45f216bc86de53a006e0968aa8f840b141eaa17f43d4a16bc84de04df026fc1e1c8ef7476fa2f9c288a8dff43802357c0d6206f606d30857826941258256614d211d48b5e5616216400b280b2a059581d881eec07bc02c7016a91bcc8dea46af81ad01bbe06f60381051141826878045f1026f816fc8bfa02eb02eac1f3e858011f08fab8203222e823d42ee8302a181e465d819a019f60cff03440355823ce047443182636018ac8c5748f9228f80a300a32023d243090c708873026b1cb685af22f9c288a8dff438021c091abe06b1035a0367c0dec0da606e9037a8156e85ac429702ffc132604d245fd017305bf420ac40fc23a91bfe870246af81ad00d8406e006f502d6916b6859c0241224780a688a17508b053253170558156f0512059b9160862f2317d2a1216154617143289d20207d10b60a8f0557229ec5bf411d10c608ffe07ff8225d0898890a023d22cc9122eb0ae0b5cac7c162ca479d0ca80d5346ab27250196c0cbb04bfa1a581a761d040ae5040042d7218c10c240c27030802db90d388d3b469f232d81976066006670339c19dc0d0f034b01a9819bc0d56065f825f912fe97f208f3818e158968c56464d01008083c0a5244a522668449416b918ae86a646a721aa1196c065c065f01a701a5c0cf205b7215c9171625fe0800ac47020322098573410010b5c841405c591cd82d7219680d382c2a16dd0c3e0259025f919dc8cf2465b032f80d020d0a03540272818ac852209e32bb84822a37bd20728d6606c3a90182c72bb886438a529613840082d721701358425f912fe84b139fb05ae435321aa1196c0cbe034e033c816dc9208577d09fe390308ea44ff014400a6889a7451b2bee866b219b1196c0cbe032d01a7019e41208579f11e7465b0d5384ff84f885f38abb8a2282fed1f1c25f912fe895f024f040682ac0abb88d3847a866da33790ce08cb6065d819800d4c0d3b06ab847d4d2bc110924c42ccc55bc2fb817fc078642210225d42fe26ce0878120a303c8cbb218511f513c682a994d44997657b82dfa0d4c86a8465b032f80d380d1b08fa855285898ee785bf22f881666af0614ec094709d509660eb10551866b219b1196c0cbe032d01a7019e41d2804bfa74084bf433782fe4430a4396268f4e94278d85af21c291c2e8d5f06b3037fc1bde9cf214fc2ade3a5025fe16dc84a012ff0401443b02af9106c122a1594156255582bb3424b22ad8200aa4684754ace113e40530052d052d51acc0d7306bf82a595d2c407818268b5e42eb017f1577c100511d4844615cd0ae41113c089f040781028086211c6241851160802840c040d038ad28a089bf02650ae4517f4aa521414ab3a203c175305f7051145696047443182ade10b240b2703b081ee81eee077447cf29d4d137e0acf05fd83c5908840ac643492ad3c693410010b5cab604535014d814dc0eb603d203dbd0ee0a7534567826fc17f60f0f42210414d0d228692465b01970199c066e0bf90897823a218c156928a0e028403ac81dbc87a85418226fc159e0bfb03c32110813668cfe467fa197019760d3a0e941d72876981f114decacf8141429bd43a923aed1d4e8ed744dfa7d890e582b3c3a50949e0ee287b8477d226fc4fb00a0a0f8d040145af2ac5514d40a6f029c029cc0e400e7f07a503ddc0f880812040b81dc554cc09bf02aa0125811d484460a5aa5d4c1acc07b846b9835fc1bc421cb0567810c4502c8651031f28ed89fac100516bc84461578a1c501cce0eb2075b01d841da60408040b016f00ea489bf054b01258296a901e0ba983598288a0ebb46b9835fc0e0c07080753a9f6008620ed7462f2580c0c7c88e64aa093f595632aa7d575c15510c7c8ab60d2f070a82fe018f90e148d5f036f037981bfe144505fd82fe847c62ace156b21cf01cfc074603a7039a90ea0873653ec0e8684752125827ea8b5a448f014d14c040a174bc10e3a071f81c980e5c0e2b4398238b94fb0391e16bcaaad46b3037bc16fc8be20609a37fd0e048d5f035a01c280dc00dea031f2125955a474a0096425fa16b48ca6029a2285c51ba8e3f073f101e824b14b58200a23a912ee2a8d444f0227c092c0a0748cf06f646f7a357c1acc298949e105fc031f21c291c2e8d5f06b3037fcabec304d0bfc0be211ab063e85af252d51acc0def05bf22f884b16304e140e0401447522d7954c02a544535029bc0a700a72053981c801e940f7703e202ddc522804960a5aa40781acc17530a22837880f708efa4567826f8439628164328818f90e1493f546af824780dbc0534450ba8d286e52372d1abe0d6603610a404a5ac100516bc849a038a0a6f08b3418f90e148d5f06e52a5586b30372c14f41552092c0401447528ab42f78886b0437132a8529a73a82140a90514d40e3f073f03ad85316058e021601dc1140e5ee6080288ea551ba2278113e058e024b052d51acc0d7f08e3040144752163853da89f20525828fc148c2a2c4206020694c9ca6f0541604961156852d5203c0d6605f705d4c08008b5e42160215810a6114a020329d4d2afa0cb745cd82fec0bf80bae14a1a19705330898e04fb033ac19fc0eda44b50110826d410011e94042c042b0214c0ee28406424b0263d131c865a465ba32e9203c093a0257032d80cb80cbb05f70304d288a067c067f033d817b60efa426721341522a264a0800840145af2a60d537e8a6f053901c801e94291414de010b010ac085302a6015380ee28406424b0281c0cb48cb7465d24078131e8cb6032e032ec17dc17530609a51141274067c0349033d81a3e07b845ed83be95338056244df01108111c0992133d2996537522ad11f2275386cd2a4cc964c1001085808560429815300a9c0406465ba32e90cb80cbb03490347c533829a843a9212582592a61e531622ad13a9a2fe80bf80bee031f2a6610e14856046af82cfcba6c11d10c608fff05938aaf87732281c957c100511d4840c0435821b822f2049626550d5f06b301b08520254f20a5c0530522f0e0e45af05161c6d040145af21268126c262e0800842c042b0214c080c865a465d232fd196c0cbb033001a981aac0d3e14a60a5b052c2872603b083ddc0ee88a07024b1211823a218c10a0c0a0e0284038e81d640f4a076f24710140ea4f252b684960281052d51acc0d7f2f15294648e98479c18ae8c5654a883b6d1d560e330793294882d7218c14da606110fb68b6e839703b4c0f880778424b0281cc334a50d092c0a0a2d0d0ed703e301cc01de68496050397bc82160ede88ce0263d131c893a0257057cc52628dff54912357c0d84a4061826944505f702f6c17c40ef651ab026f80c7c84ce45ff019f10f0c8cb6033f04d885af237fd0e00a90e46af81ac414a6273a5225086b0437117984b7112e9480aa3d147f4223826d417c8166e467a0dec0dd205bf22f89473437fd0e048d5f035a01c280dc016980c7d0dff43812357c0d68070a037011898475212501256120a16bc86c246c52357c1ad60dff070d0304d17c405f222d306f646f7a357c1acc06de06ff8385c182685f2031f219480ca20534424a10a4847522d79131ea46542e60244c09102afa48ca86482bc10401447523ffc513228600200aa3490818081a072b0a2b52f142d7951988b7a05bd831dc515a9daa08028b5e54528a2ad5166280943e00204816e4101e0964852d5288a0d66077d235fc0d9409be1448a10a00858077144c7a239d13ae256e08028b5e424d01d982592116644df810b1448c3ffc0f9007cc03ae03d381edca02e1ffe0ad702b601f201f2c07cc03ae03d381edc257644df810b13c543ffc17a6072a03a503b2c1efe0fd3141587ca8200a2d791ffe0446143221268126c049c038a0399c1d64075c43b081d981da6076a02040205815ae22ad0964852d52ea6101e08b3226281acc0ebb4a22835cc1afe0db6038301c201d4e8a9613ec010c41dae8c5e4b01818f911cc97e30aa013f58200a23a91ffe285b444f0227c0e828e9648d30a7b0aa90401447522d791ffe2845440d021ac10dc0722472b0397815ae14b546b3037bc16fc8be20609a1c010d620dd2053f0aba87ff8a0c0506a283c141d22b5c0ad807c803e6278a830501f8141543ffc506607c807cb01f30cf643ddc0f88a0aa4ea687dc03f5280787ff83d281e9c87ae07b302b5d3a9c100516bc8fff1403a14e014e60f6e43e003e2815ae22ad0a5aa35981bc4175303dc22b3c439628164328953785ad237991abe070a031f2580c193c07c642c0047d43eb03dce1ffe0f9633d9120d4ea70d662fef05ae45af22a584f148ad71156848344ea68c1a030709da94fda278253eb03e9d159e21cb0e9402db94fb20f0a4288051151e64945c425024d38475217684f86a7d607d3a9f641e148a260a22a37fd0e04945c46af81ad0161606c206f503ec909048b4b16b5156044fd86055261423a94f261437458583ec90b480b3305ad2379d1bd486b1035a01b700ddc0702057925114121c045a1455278d07d3a9e4c286e89fb13d682d694eae85a4036123ec91abe061e06ff8511417fe0f0a478fa602131b00cbb0e428c5682d72379d1bd486b1035a01bb80e04144505ff83c291e3e98084c6c012c01976097e46ab033cd23ce0660062b21a38173e0551429d02ccc577c38390e108d5f06b301b080de89d5e159e20f00543055287ff83e581f3419ec52bb22b3815a625781f1d0b5e456b848344ea68c1b13b529de92abe317a1fbc96e304fd89ab41f4ea76e46ffa1c091abe06b40361037a93abc511417fe0f0a53b48f1f92af8ef28b71827ec300698150e4d832ec2fe4068806ab09ae923ce069c4529232d80a300cee0861226b8872423a916b68b5a4489a63985af2407820729cf211d48b5e47ff03ffc0b280b2a03b101ef01f6c8fbb03f103e4915ae05ac46f3237a91abe06b4037b01c0816fc8be2182708ea45af23ff81ffe05ba05bb02ddc0b780b9b05b789c050b200594059502cac1c960e8b03b003d581eec0fb647dd01f841f248ad702d6237990de88dea46af835980d680ddf036701c0817f6144505fd02eac0bac0bae11f183e7d4e10157d02c003f1d1f56a7060585a68f82c209c0d0850042c04c70eea934782c5c7d5c3ff84c60858402c701f900fcc0e4f074783b180f580f7a03ed092704ddc0ffe124f23ff84d1e058a0fad040042d723ff80850042c042b0214c1dd68406432d232e9197e8cb6065d819801a1e06a6066f035581a7c17f205b729b3d0a240796536982c787e7c47d423ce0c26027e0c5787ff02c781f9e91e7123f82639344c366a1bfe8d5f1b670400434e234f9196c0660066b032fc11ae88bf080d06b246b324f18216077082d7218c1241011e705b72315d18ac8a52460f8326831c42e284bfc2c7c74fc1109334c16b90c608acf10e5883c0154ca6a2460b0305c0c54a67d397305ae4e8224d38200216b9125e0498075d23a9912f48cee433c232d819760cdb033405fc8c82c9a41163e3b5a16269a320b5c8acf4ca30b8b0aa3268a458f87ee82d729a09159e21cb107802db94ca80b1b1f670b1b0fa90cd64e53232d80d3874a20a5017f2462b2336d196c1a9a12be0872020324019197e8cb60330033b81a7c12083049095f080d097f44bf224fd31ec2d2c241443ac44bc16b9199c8668465b032ec0d380d1a05b72993054fc2d79175c48820b5c8778039a038a8439620f005b729950162e3b9e0b5c8542132622b990e5883c04572854205b7217042a942b3c1ffc0442044ba3339196c067e0348834dc136685624563214600a842d1e0962101a4c700bfa0fa305ac45a704828567883c04c680b1b1fad0bba02a92150816263eba11d485ae45af218c11ffe255e53010980117ac05ec039501d280f948ad705fd017f017560bae05fd88ab4296a87d1431f23c691acc070a49faa137808840db606af8379816b48b3f024702d2c09f00fae43d021458159e054204d9a2b1d0d0086601a4f0fff12ba87c88200a23a90b5c8fff12f0210c810d6043603888389c1c740e3f039121cb815ae249605fd01cc11c8ea5e244df810b0159e0bba10e58934d16dc93a2049f05b78719c38ad48f08f3e4b2a25db473301cf00e9c964e4ae6040042d723ffc4b2c89bf12e2224bc09300932075ba2b5c492c0bfa05f702fec1dac8eba43aa227ec088409b24beb097a87ff896b44b268e5a074d01f3115ae2496115682fe80bf807ee47d3218f90e1493f546af8379816b48b4b03ec22b3c17747d6208e8863047ff828380a100f4e43d902b5c492c0bfa080f02fb817f60f6a43d4251140f0c89fb077b21108301089b3465d8cff92baa57687ff895d43db4100511d48fff12b98960d113c089f1234074186ffa1c091abe06b40385037a80c7c85a616b50fff12ba81c840e8019ec4567015b015a60f8e52bb226fc43961d28429b0fff4ac10ad71156a3e48214091bc0bf8042c07ff8958115ae153c5156835980c7c8d7f0385238691abe0d6b06f3036284a422d6a0ee4a45c479f0ffe07ff81f900fcc0e4f039403a3c0e900ec603d603de80fb40f9352778953912ee8f3e1ffc0eeb44df894d51bfe870146af835980e140708129c03f3d085805ae47ff02ee817f407d045678872c49a6a4ff16dd0c5f462f21918f09416b91ffc042c127d22b3815a407d050e582db93a5024ff1269894747e7c11682394249813f41d72465d819a019bc641611d488e744732243891242d791ffc0bee02fe02eac175c0bfb0a59a31790f188d660707211081c2e0d5f031f236ac1b660512027301e5913dc09f7079fa75c90a2c095e065d833fc26d4803031f43ff8127c04a003c0a14403cb416b91ffc24cb4a2281e0517f4093e03e82872c5b7417f01c2e18fa1ffc093a125883bad137e042c07ff0930449968ace056901f4143961d28126983f3d49aa0b5e42fe02eac0c7c8c5e4513814481c1e933c12af0e1746b314b384fd85fbc3ae4897f4bf9032ec19dc99613bb90ffe124b051141f9e878145fd027ec2fde07d04bf919fe8200a1c010e0286b106b30364c1afe24b7441701068473c25690a2012b208028aae42ab214f8d2b4844849548d5f06af0926422dc248c131d040145af236481b34116845138144812b68bae0417098e86b30361c24142fe83e8416191a7c3ff809bc0bfb0f190bae16bd04da50bf889785af252bd1c1c870846af835980e1407010609a323c8b44100511d48d9a46cf2357c0d680d5e036101b0011ce88e6448701068982c3ff812e4096f079fa1e3113ec051614a50401447523ffc48de245c4435821b80e448e5e45750401447523ffc113c089f03a0a3a7815ae14b546b3217485af225380b9404a805152304d27361b7214f40b330af10400447522d790c608fff11f281f200f9407cc07cd01c840e800eb707a701ed833d88ace02b602b4c1f1ca3f91204210a010ac085302032196919748cbf49708839c41f42112065b032ec0cc00d13068b81a981aac0d3e120483e6d23ea11e7120a890601f1ea118464982d280c7085fc05aba2df9122604a8109423c9d1abe061103610363c1b8c0ddf0629a417d186e85ce0a840b0b12070a9e87ff827d809f80f3a4793a7b4013ae239e0b5c8fff062ba45140b8814f247fe2d7a16bc8fff10a6a872c23ea0f9b5073883e842240c5f462f21918172e063e43108b7e85af23ffc09bc09be078923bed17f60a2704a70728c5bf410011ffe1ca802362235d104e08bf029e2101932c2344e15ae4bea0bf854de09bc09be0ef50acf439b0401426f026f81e3e8f0a4a22a12981bfe870146af835981abc06ce040fa25b84c74101910e413421ffc0fff11daa39781d3c0fce47cd22b5c478a953545fd08ea44c7a36690d9c8d9e46af835980d6806c2037a01b0016b48b5b448981209091c239a080088ea431823ff81ffe224e116081f900fcc0e4f039403a3c0e900ec603d603de80fb40f9343c0a26f846f8842811a72215810a6098f463f019180a2405140203236691b3c8796432d232e941ce0d5f035a032d819760c5f036101b001a1e0cde06ab03f3d090488e64bf9018e123ce04fc046582949145e3cfe46ae85f203230145046da8b5e517f2357c1b340df304c522eb841f40b7e453f0b9a847523ff8131e8d9a46cf247111abe06b4056702b480d8406c0070901f4109048c5f10e583f3d23ea1f580473211983eb48d4119cc2d791c2e8d6606f791c59089063e85d78c5e860512a6827d108e8200a23a90850098f46cd2366d1b3c8d5f035881ad01abc06c2036e01b0011cc88e7448701209145488ca0459081f8200216b916bc8ffe07ff88b14462c07d0456788c4d10ac08530203232dd19748cbf507d088244224065c065d8198016fc863e43490347c1a7c0bee05ff02dfc155e078c45b721108150c158a15a40c134e568dff855f82b3c43960ffe117d03f3d460e063e464f08c0418bca0b6131f070a470ba357c1acc0e0e107414b3864f03179230c383a1abc45ba41ce211208888c5e87ff047d43eb02209108901f590c7c865105ff0327845c2916e442d035790d608d5f0358836681b2e0dc703780262912ec8a9302340b0784c7a4af91b3c8466035a01b0047343ff823ea1f580f5807d6864f0c5e8200a404023880c1344c52263d1bfe870042120357c0d62081f4373037481056082f02ac0aba856b040402388107b131f0401447523ffc456c886b043701c8915ae5daa41e00acf02a10a9f85af28aa915ae12c90a5aa26291acc0def090611fd859b817c828762d6e08008fff03e401f280f98072103a001d041d6e0f4e03db067b11df68ace02b602b4c137c0f8e4605089d118e40648032308a0510ac08530203232dd197492e1108c0197019760b5747c7a1a481a3e0b3f05f701508155e15821ffe214d513c25fc919bca0e7065d8317c1a7685ba1ffe1d2708fa883c47cdc23a916bc8fff09708839c41f421121104818f916fca253464f019441abe0c5e05aba36681b6e0df307cda244c131e8a2a5094010a00c340f8f507802e690a840b0b029d0a9f90e6214d8475235784452916e0487120185af23ffc144e0a26110422fec4418a21c45f381f200f9407cc039081c880e800741075b83d380f6c19ec478922b380ad80ad3026f03e3941ce222946af836681314898f45d7810a018bc214d50e60f9b8200a35780d84116e082fa263d1b3c86b403600239911ce88ca0459881f8200a23a91ffe22134435810d80e4489a6456b939d87ff888400e82882616bc8ad7096482eb84c543ff80e500748108911688200a3ff81ffe044610da81f900fcc0e4f039403a3c0e900ec603d603de80fb40f9345f388789422412a6431f22b4817fc065110e3a357c1b34098a44c7a109022dc885e03582457d0d62046606bd81b20872c3ff80fac8ffe107388448254c863e456702b4817fc0c9e03e821e3118bc04de07e7a871d1abe0d9a04c7a10a03eb091f5469da749d19760cde2fe504014475235780d840d9f08b7012091326098f46cda36790d6206b406d301b00134c88e6443b93048200a23a91ffe21aa4435810d80e448be7056b826992738656616bc8fff0223085f40e8220fa108902df90c7c8be305ff086391abe0d5e06cf845b81326098f46cda36790d6206b406bb836980d8009a64473a22cc43dc11181aec0d9a03690263d22dc885e0359221ec1acc09a64368099382210225d13648cce465b067e8200a23a917ce0ad70a5aa41211acc089e044f835fc2394100508cc10e9448fa212c549c47d47cdc369cdc54185018be8e0e46af81b081bf6070a41690b5e507d08448429c215545f308575129c607e2558053444db8137009a4898a46d321ac46cdc2d790c7c8a3a02fe014d116fc894e25590bfe423108ea45af23ffc41888a5a02970294c421a0f9b4fac07fc41f1e87724970883e842308c7205a502d5d122605fc05bf284a11abe0d5e0361045b820be84660473235f90d8086b1035a01b701b3c1061131f06be0f5821ac10d6486b106b30371c0de00d87082fa7ad108cc085a023922a4c15d4160625c22112031f283d10d84a1101b0f070a470ba357c1acc06b241eb0b5e47ff8836c0ee4a0e90ee88839c18be8c5e4323083e816fc8baf0310826390c7c916e470ba359835941bd91be48d5f06b5835a822dc80fe0c9005140c980b5790738c5f868ba3469196c0cbb032d0336c2fe4777241ce061618bf0e0e47092384d1abe06b406b5835781b3c06c108b7023994090239e1ffe1fe944fb827cc1e4e8f3a42890144441028e0e4709a357c1ad606c206d981c280d82105f431f2232c188c09ef44eb047287ff87fe9414489f2028207fa43b942d7918be8c5e4623818880c2c0b7e4f388def86cf21ad0709418f90c2805f0062fa383d0e1086b106b301c381b7e0c92429a22ce8180e851c20bf058602a11a2184fd1fe987ff8125840fa207f03b927fa513ee09f30793a3ce941028e0e4707a1c211c248e1346af81ac41acc06b406b581b080e1406c606df81ae80d820534451b028dc20be863e459d1872862f21890c19c4b84407881ba16bc8d5e4359235a91abe0d6606b581b781c1c0e1706f9014d118be8c5e4328143485af245b8407e8d5f037b0382840b08d7f436021b051acc06b406b5836fc1b3c0e13029a2263918bc89ea032802ebc62742d7911cc88e75023a2dbc409086ce46cf235980d680dbf0709014d118bc89eb03280c4e896b04018200a2d793ba20b7e44c7a263908340973103f0401435f0366896c42d79403a200b062fa31790c44202b05bf22e5c0c28063e43852385d1abe0d6606cd01ac895241bd91bde8df246af835981ad606be070b835a80c7c916e06458239915fe2d5e08028b5e45b78311c3ba20c5e47072384d1abe0d6b06af01b0422dc08e744c7a239908347aae1acc385e08028b5e4707238491c268d5f035a035ac1abc06f606cf01b0422dc0b7e44c7a239912a47aae1ffe0f9b4fa907d601f1e84960ff881dc9140e7fc213f67fa61ffe1fea44fb013f01e749ede1e4f04963fc91dca4bf92337919760d3b3ae505ae497087e8039721d270f4b02db923ce0b9b054307ec9183c040145af218c11ffe1f5e0f4483c9d0c2206384649818f90b340b57459f82d2c33da8442078927eec22dc1eb0495fa4af8131e86be44b70357c103e86f621650b5e46af235a91abe0d6b070d837c8192485f016fd063047ff8314d0c380c3e031c23ce93ebc0c7e031f228dc0a6886de46dfa357c1acc0d5e06bf9eb08200216b90c6087fe07ff03ffc092405280290814902fe48cdb43372337919be8670465b0197019760cbe0330033380cf80d13068b81a680d4206a6035601ab81a760cf706ab82db9150c055242a822c380a7885980209010500894844204c90266c17bc1f5e0fb60314d0c88061c0c71063047ff830780c501e890793a18440c708c9305f7818f90c9c859a059f8b5783852385d1abe0d66035f01ac8f5842c2c390885420bf9215493200336e0b5c8fff05af82dfc3de084900248812480a500524029305fc919b68cde4338232d81976066006838345c0d4c0682069d875c81aae0772450384b843e5c8c1e0613017101e4e8aa64f4482c2c7c7c2d791ffe0c574629a2c2c1f1e9f1e08b707ac10d7c86c046af81ad00dec0d9e0f5d8b7e86af21ac91abe0d66035f01b881bb60e0606c38385c3d68885e02a087c1d08b41e894239230cc08cc063e482fa2d28166c2d5e0b5c8fff0793a7bfd1716094602a822a1c815c18c11ffe0f2742752274908a409cb4239230ec08cc0638482fa31f8166c0c3615ed0fff0e5c872101f1e9e9608f387b9c0ee48a073dcd09fb3b950fff04bb87b2913ec04fc079d23c9d092c04680f680239908e4916e4457835790d648d5f06b301b781b0e0534451b105f835f21b011abe06b406af036788c5c2d793d1a0c574f37812583d728d5f06af01bd822dc1eb045bf21b010d680d9e05d7098e863f063886cd01b780a688a2b3d550a77080d08e744732116008cc417e0802916e0473a2399116608cf103f0b5e45f7019483d380b7e46f7237c90d620d6b037f035a8180e916e026e098e87ff82fec30e28f12466721108d18c354d1aac8d57465b032ec0cc00cce065d019c08ca43ffc183c0c260793a125808b41e7d46af81af81b5e08e74239213b922dc84680b710d6786af036ac22dc08e746bf21b010d6206b4036c0367809dc91de139d0d66070b943887ff812b83bb41ddc465d819d81a340d3f06a58795920408bcb037b237c91f368d5f06b582c2c1b340d6a0f20045b8140e1e11449d04c4820023ffc3c500f9b45858281c3c80040644b52784513be093a04a3026291e4e8d9a46cda11681abe06b106d581b6084dc10010b5c863043ff03ffc0842041e0890a154133da8cce42e2032d81a3c069106a38354c155e11e702b12314d19360bf644b386208200a2d790a081dd104c722629105c093a0f08a20e8103e8d5e4359235a91abe0d6606b5838381c2e0df2062f2558862fc188431f4100108e8863047ff8101912d484b4453b811080a2c089746672333d19a48cb6032e032f819b6067a033f034780d220d53035103448155e1de40529277ac0b8c8642031c22fcc158c89b345a3013210a1c11ea0c6087fe07ff8321817be84cc0b73063883182777c0c708bf3064b0ac683182190018fe171a0cd00cde2329065a465ba32d80cb80cce06758225d2242044209690b5e46cd236791abe06b4037b03848a58411d10b5c8fff04bb874790b081c80456702b4c1f1c9cb90e93874a03ac21d72465d819a019bc068806ab01131112e912108ca2641410de0441022101969196e865e477da11e9196c065c065f0271c09080907021c0339c19dc0d0706898345c19d60d0604bf225fd12741d8e05b7225ad17141d9107cda75f8ec44479c14a484f018a705ae47ff82d7c150c04b20e96094a82d723ffc16dc896b42500277c1e4e8a060617875e462fc1820386884d4437b2357c369438391c1e8d5f0358836ac0db009ce13b7040042d7232e80cf00d1a04bf225fd3acc0b6e488d22e2c0842154208008a8604b3015410828101a080085ae47ff8285c3a968cbb065d019e012fc897f4ea883c9d0a200efb449f01278ea6c10010b5c893f02500101912cc2dba08e885ae47ff819a019bc044c444ba4651320a0441032d219791df6847a465b032f80a200907021c033b81a0e0d13068b834181e4e897e44bfa128016dc8a860259015411396053c42b809d38ce385ae834e234ed1a7c8cb6065d81980199c0cde065f919487ff8746c39d43e6e39f805ae47ff873ad159c0ad307c72733119760668066f046510cb48cbf465b0198019dc0d17069f025fd0aa48aa6454302e2c5b7410502a8c10010b5c84b004af82db90942101a0b5c8fff02ee0176816dc869c469da34f9196c0cbb03300333819bc0cbf08ca03e3915a60b1b39011373023a23ffc396e8ace056983e3933fc1cb90e66232ec0cd00cde06ab073210898889748ca2479c0882065a462ba11e9196c0c1f0308810e019ce0cee04a5097f868d01549150c0a87223504744318219a019bc068806ab01131112e91e7031c2110418ac8c9a023d2121052941a9933f0353e0b1c72020c82267e0c608cd6466d232d80cc00d5306a90479cd8ec357c0e1446da196c333a09646b56127c2dba2178845e11af0cd64c6b066c8679097e86f7a35981c2e0bfe0c7d11e718ad053446f5a35ac370c16b90d4c86a8465b032f80d380cf22fff05ae4318233b919e48cb6065f01a701aa606a805b72479c0c708c1f18af0cbb062ba35588f3c2b3cd11c16b1351a426a0a2014d21ffe0a960e2ea27c8149605260d2fa70040ee489fb07cda70d1092c06f646f7a70c41abe0d66036f037981b0e0e1705ad22d6d34c40b3f0d17814d11f1c84e2056783c49088419ed42a11ad88e2787144092c0fff0cf6252d51acc0def0d0ea2e6c17f41a551f1d0532052f99ec87ff8176035f01c0103b9226fc380884900bf92336d19bc8cb6065d833b81a2e0cba069d825f912fe9c3742710271c1e2498241df71c284e188705516bc85e105dd8b7e837b237bd1abe0d6606f30361c1c2e0b5a49f30b5b85af23ffc382c0f9b42f082eec16fc86f646f7a357c1acc06de06f30361c1c2e053445ad269885adc313c0b5c8b5e4e0802db916fe6dc6080085ae47ff812c012cc05d10789210190828055045ff82b3c7c743ffc36361bf21f371020427201bd91bde8d5f06b301b781bcc0d87070b8698416b48b5b49f30698829a43ffc12ee09bf0de7214b80a641a61436121b111b148d5f035a035ac0da40e1b03688386837ba0f8e48db26f5c5af42d791ffe19fe077da6f540c7c8ba60d931a6b85af22e980c080bfe0d35a264c1724134a1ffe0c0f0dc083e39159e19fe0d1183bed1f1e9ba745298289c144c1bbd45a582d282606417e1ffc0fff05ad23799284a8d5f064981b0820be891605f702ff81e248442044ba3339196c0d1e0348834dc155e0b47158d0fff0dc482d691bcc8de746f5a357c0d620d6b06fd81c281b4c06e1029a26e440c7c8a3a051b83c491e74844204af10ee85af231c817cc0ba60d35a301d172409b709a50b5e45a582d2835c08be605d3069ad171e6a46369e8b4e02d306b8116bc9b550db82357c0d84070a0d1782d6d1bce86b1038704268174c69ae16bc8fff03690379816b68b3a06470417d0d888d8a45d302ffc0d680d6b0d35a3c490da20e1a05c90264c09a40efb4c0f2636019760d5608f39b2583240145016b6905f46f32357c361411d116bc87fe07ff82d691bcc8de746af81ac40d8406f6038501c3836540b7e45bf817f80c7c8c7e0d94a285c144e0512028a03bed1e4e905f4c0a8607912760916065d811e919f60d460439817b826842e985af42d79174c0b7e42cd109a831823ffc0b4c05a4031f23e3d18fc0b0b031c230e862b42d791ffe0bcb02f082eec0ee48b7e44df81bd91bde8d5f06b301b781bcc0d87070b8698416b48b5b459f84f9834c41a2f029a23e3909c40acf078921108112e99ed433422a18150e0cbb22350b5e47ff8297c0a600a5a0d7383e6d0bc20bbb05bf21bd91bde8d5f06b3037981b0e0e1734cd0fff0627867b916bc897704df82e98d6a418f90e148e1a46af835ac1bcc0d8a0c3e8b5b87c7a2d2c16944fa209402dba08008b5e47ff869ad17240b8e05c7814080a000f27479d26af52fe48cdb466f25fbd196c0cbb049f833b8197404064258897e8d4883ffc35660b5a46f32357c0e14063e4d44817f87c7411d111d48fff0d4483e39169c05a402d303e3d0c7c870a4386238691abe06b406b581b481bcc06d106c502d6d20be8bff0483024481e24899304d3825780a2c0efb488126054118c11ea0b346a3e21a2379e16b68c9246f3a1ac438741b480da269b211d48fff0567867f834460efb47c7a69d40c7c870a470d2357c1ad606d206f30362809a88b5a45ada2448c984194417fc0b5a46f32379d1abe06b106cf836981326134a16bc8bcf45bf237d91abe1bda16b48b5b42cd061f831f44fa8475412501256417e092c67b21abe0de616b7040142aa21559105e085b103f11e718af0a8f103f0fff0d28a137817f63c4a1ffe1a404bf92336d19bc8a07050501400196c0cbb03b925b941f368f3a467704469096243921ffe19ee47ff868b41f368501079d22fec17dc18714789233390884095e028b032d80cfc136a169c05a627d10fff0cff03bed343c1a2405ad237991abe070a22d10b3f319b0542058584429088205a133db18d130f30b5e45bf268610be018d118270fff0c440656418268efb45ed826f833e40fff050381dc91414050207cda3c9d302a181e4bf9032ec19ec0cfb067f81a201aac0d5a08f393e08c0a86798c0f42c3c115411b219ac8cd7465b032ec0cb40cdb0334119488f38a5287ff810b0cf7424ec0a1813aa140e1dca1ffe670e31d618ec0cf2a37fd0e0498d1310d10eb320b0b5e47ff861980ee489bf0cac83bed0858198307cda666033a684e20a5aa304d1acc0708084e94b382d723ffc1e2499c54bf92336d19bc8cb6065d833b81a76182442ed017705b7466f51abe666a112e8cce465b034780d220aaf0ac305ae47ff837981c1c0b5a462f2317d186e0c9f060f018f91c2c8e1745f7063fc0d620d6607c7a382c29668c4e45bf830b813be0f274286024ec2a1011fc04bfa2db919dc84b002a2032d888dc1c282c0618fa33180b5a45ada323819160c13462fa13881c1c8d5f0361037ecc15c2d791bcc86f446af835980dec070805bf2185062fc100108e8863047ff86054303c97f2065d819a019fe068806ab0479c32c084e2078922ee832a68c7e031c228c814a4850e023d211001124887204cb82668135e897f44af833b9080c8cb60cb50b5e4a5aa304d1acc0def05bf217c0c97c2d79138e14b54609a359817c64eb61ffe192f42710271c1e248efb4c0a86079197606680673064141f1c91b6423a223a90e148e1a46af835ac0d7c0de606c502d6916b68b3f05a70417d120c090f023d211c90a300440022e048c85a5905f847522d791ffe14b54609a35981b640def05bf22f8c0b940b93077da6054303c8cbb0334033d819f60cff0344035581ab411e709f083c9d320a0f8e42ff018f90e148e1a46af835ac1bcc0d8a05ad22d6d169c105f44898243c4ef411d1159e089742262110485fc32d868bc19440b48063e4603a38590d621bfa0800869c469da34f9196c0cbb033003358197e08d74203220ec1174430a1ffe638e1ffe0b9b0c5fa634430f20efb44df0638930bc63821ffe18df0c33077287ff863481f3698674384235980de8633a0d4c86a8465b032f80d380cf23049042c30f90702435a037a80b342d6e1ffe0bee05fd02fec30e28f8e478923339159e0442065b034780d220aaf158d0fff0c3301dc930d409bf0216061781f3696e502fe018f90e148e16470d2357c0d620d6b035f01b781bcc0dbb03790362816b48b5b459f86229138e0bee05fd02fec1f1c8f124567811083124105f45a583e3d1616054202a922b1d1a2e8cb60d2308ea447b0244c121e0b52429a211c908d0147a1ffe18771df70dff43812357c0d6806c20385037a80c7c8b5a45ada2d3c166c417e1ffe1877077da271c17cc304e300697fe065d85fc80cd061c6115e413e1ffe0bfa05fd83e391e248442056788978c33a3839243e1c22295e2d7a080284e40a5aa4b2425a40d6608b7035fc96c423a916bc8fff04fd827dc13e60f9b4793a3ce930808624062f243251c1c870846af835980d840db3038501bd0296a8b5b452b019440c7c8b3a082fa1238175c13e230668e0e43842357c1acc06c206fd81c280de814b545ad22d6d09c460b216bc8c5e462fa311818560c2e23670c2e16fd1218463902ce82c08417e18bc8c5f4617018905bf416b912fe897e449f012c05b742fec5bf4100119740678069d8600d2410097f44bf21278c04c100119b68cde4bff25fbd196c0cbb05d98127819dc0cba04bf22598203419e01a7618034904012c04bf416b90cf00d3b0904044dc5b7416b919bc97ef465d824f81a762dba1acc1c06080286b206bf8372c2fa84e9608e884910249047a866da3379196c0cbb0677034ec241025fe08e4895e022e09e6834101a18bebc311809ec863e446593f584f98145812bc097e4677232d80d020d0a04e504f1833f232d8677450c0200c2d790ffc17cb45bd02dec1cbc0fda4afa0ef283ff05ed42f7017bb0bdf05f002f840e570bdb0fdb8bb105ef0ba441c702f6c3dae086417b60e61161a2f730e530bdb0fd782721223871f01f1923a65eaa0ffc0a0b071d03ac81e940f5603d701ec11dbc87914272176383ff05e240e580ecf03d881f080fbc0fbe07e903f6d1e5e8eef48faa1a711a768d3e465b032ec0cc00cce066f032fc232807d24aba237990de88d5f06b3035781afe116e022d08e7847525d2109c817620bc1212041c765d762ef80f33439801f181f8e0fd72ec704014475247d50d388d3b469f232d819760660066703378197e1769440d021ac10dc0480072b045e499545d812328859007bb81f701e5692c92d5f0eb303b316dc847525d69090207a607af831d895ac5d310f7807c003dc24078182685f202ff018f90e1493f546af82d381bcc2d6a2c3412e105ad2483497141005088c16c2076f81d481dd40771076da3bcd271e8a5b022d02ccc16b68de646f3a1bd11abe06b106b3036ac1bae06d80377035cc1afe08e742392211c0862882f0417015e113b4856e423409ce82d722d790ffc09770b7185b082dca8bba0799a3f6d1cbe0730076b83da81ed607c607e383f5c28b805da02ee010b020720b6e434e234e91a768d3e465b019701976066006670331819bc0cbf08ca01f51237284e203c82100108028446022d02ccc16b686f446b3035cc1afe08e7423921170108e043142080101910fc095f021122a5c44bc2fcc4d9c3ffc26e63e6e17743f7a0d680dae139d0dff49550701871721440a284100516bc849a071303ac80ec20762076ba47d5177411d3034e234ed1a7c875248b3232d81976066002720333819bc0cbf08d3246500bfc3aee24a03f1a2d7e23aa217e267e1474051c031f21209166e08af20d7043c134f0400424f012f0080c887e0545045d08a44100108544fb608028b5e48ce04a9922dc04a804a782639103e95f304b98109816fc86f646f7a357c1acc06be036f0385c08e0863e44eb8194829a4100511d48fff04e785a31113c089f03a0a163808e4955e1aff0fff0a160575c0b1c120d0ae901ff81ffe167907c903e5d0e44075c07a783db80ee48f9b427205384a7a41ff82cd8872003d301ef00f84877143e32517009c80c1342f90580ca9bc100511d487fe0b2fa103011fe04800715a1cb10e60952b027205114a7a41ff82c3e164f4639031cc0c740b3705ada1bd11acc07080b2803f6d1de684e4255f150918bf040145af21ff82c3c07b107df03bbd1fb690390b00a2dbc2c5a8d5f06af01b081b2c070a08b70405d0c7c86f44970a359809c20d7f036701c2011cc8c5e462fa3118172e04c642130976847521af81bcc0e0e05ad23179193e063e470ba4fd51acc048e0359045b847344a8c3a9457d52c3416154afa0edf8475216501dd48b5b427212e185af25384207214f442710580516de1603031f21c291c2c93f546af81ac41bcc06fe05ad22d38603c1944193c432616bc8b7e4a9a2357c0d84070a080ba18f90de8862106b301c2062f43bcd09c84bea08028b5e459b817c818268dff43802357c0d6206f606bb837480e1c15e005bf225cc103e8832041b8abe85af2111812a40b9702e60253819248abe428a087a84fb816381ffe120d0ae8a55807cd41ff81ffe15b1471f01c801e9407a607b723ddc0f7807c24a2e051141df4850c049d816b90bb405dc02160542016dc869c469da34f9196c0cbb03300333819bc0cbf08ca10558ad52569d14160e3a075903d582aea3daa1ffe0f4e0a6595238a65823a90ffc15900abda28481426071c075981ec50f680f6b4a2c224ec2a100f0e4271014d11b7e86e046b301ad00e0455f611d487fe02ca0392c0ec40fbe43f103f1d28868b5b449d81bd11bd48d66035a01c082afa84e20a840f178609a2f88a59c1ff82ac0155c039603b3c1fb690392add0b5a45ada2d380b4c0b3709fa863e85af22ccc16b68de6437a2357c1acc070a03840317d18bc861605bf21884a1c450dd0e108d66037a12f98a95851142a900e5f0785a24ec2a980b332aa70992099d0b5b46f32357c0e14063e4a8402ff83c8417c8182684e20a8407908a9fa2cdc0be40b5b4609a379d14b651fe11960466189d15330a9d235981b0e06f420670708062f232780c7c870a46af8379897cc1005081804320717253d1127604e20a84071886ffa1c050e04901e46af835980d6815120e6107fe07ff83e481f2c0f9747cd01c840e44075c07a783e6d29c20efb449d853d109c415081e25070a0384037a818be8c5e45ad22d6d193e527e222286142967040042d7217680bb8042c05b721a711a7c8cb603300333819dc067c065f825e912be04064439022491356266e16bc94b546b301c2018be94ec0609a2e4ca59c23a90e0087024a5721ac40d680646036e037a81454891316b708ea44e3852d51acc0708062fa53351bfe87024a572357c0d680a26032301b080e140dea0241218f9169e2d6a18268be3296707fe07ff8285c14340a1b051f01430293c0f9207cb03e5d1f34075c07a783e6d1df689c70a570304d17c614b346b301bd026522d6e16bc8def038402df91756317a1bfe870143812357c1acc06b4038501c200dc00dea062fa14d116b48b5b46530322c31f411d10b5c863043ff0510c28a014580a3e03f681cae07de07e903f6d1e0e85da02ee02db91a768cbb066f0355808f48638448b0324c27ea063e459b82fac16b68de7435881c381854324a241a047442d7218c128b81445078503bfc0e2c05da02ee02db91a748d3b432e032ec19fc0cde067b0355808f484c8031c22458192613f5031f217c8182684e205f704f203bd41c05203c8d660384143783ff01ec51dee89c705f3845f1182694390dc10401447521ff810d604360396238b9138e0be70609a4e704d3c271c17ce304e11d487fe02ca03ef90f008b5b44e382f9c1bd48c13435a07028615063e85af2306818be3f7a0c7c861405d58b7e84e38ef7842d81559109c239a1abe383a0ffc04fc094e84dc0283a0bba1ddf045809050de646f5a357c1ad6070a0370818f9144e14d227d889c7027102ee80ee80ede071501db11db4850c0a080503d26d019f224a6337a0800847449b52146008f4887308faa474c1a768d3e465d8198021848cbf043f01358080c84a21337040146f321bd11abe0d6606af035fc272c239e11d4870a470d2357c1ad60de606c513a782ce04828429040682c704dd09ca42478194c105f459d063e8475219201226063e45a7905f85ed811d116bc863047ff82fb8278e8a1a050d828f80a18047a431c213201df68c9305f302f8c0c7c8e1746b3037bc16fc8bfb0789211004d9c2d790c608fff052924eb01df68be605f184ed80c708611032222cb816b68de646af81bd88efc2d791ffe0c930519018f91e248e1745fd835981bde2dfa08e8893b0267213412720264a0904859c16b7081f442f814f8557424e812760e2e45f38269918268da6435887008599829e816b690e60ab9085b042f881f89b88494026e69375271f0518217f0b5e45dd047d51ddc0edf0779038ac0ea40e2a08e981a711a768d3e481c84078196c0cbb03300304d199c0cde065f82f8823280b7e45fd0ee685dd0eea85dd077187ff82ee83b942ee876f411d10c60897709b321418141c0a524687a32d80d3847d608e887fe07ff84ced1c7c072003d303db91eee07bc03e001f091f1404e402c70407818268bdb05f383be90a1811f548e981a711a768d3e465b032ec0cc00cce033e0343c19bc0cbf05292465020aa8518023d2430910e604d6133f06b11b270401447521ff81ffe131c4206021ac10dc08ff024001c891cac072c472f0139022f2058e05999327837a04b905ad42d7916b68de646f3a357c0d6206f60385037480c7c91bb15770401447521ff81ffe12a3098001ec41f7c0f9742c704be51bcc86f446af835981abc06c206bf845b811ce88e6422c022cc090488ca103f063e46c5235ac70d4139025fa120d25f10fff07cd2163825c20b3316b70401447523ffc0b1c12e105ad22d6d16540b3307a784b2425a4116e04c72263d25c88d6606bf8239d25a8239a0e020e1725810651255f040146f321bd11abe0d6606af035fc0d9c116e0473a2399131c898f420d0109840fc35790d64901046af835981bcc0e1705ad248bc5adc36690d9c8d5f06b301c280de8070105ad22d6d245e304e131c88ea46cd236791abe06b4036101b000904845811cf12af48be22ccc0dc28b5b46b58deb88d304670910c28b823d41b791b7e8d5f06b3035780d9c4a922388119c08b7098f8200a23a916bc87fe07ff81268947c100511d48b5e43ff03ffc14940c52093a049c512ee1277093b212680e280eb303ae21d880ecc0ecf43b50459909c80d9b436724699235e06b106b3031c80ca41185436e036fc0e0208f6029a2304d17ce28aa1eee499e24cc872624cf0e3a075903d28933449a424d812664715a1c98927c1d490ec2493e249a479e1eee124f0ee3125423cf0474431822b78241a124c092aa283c11d60ede490421a71196c0cd306838274913a6893f08ad125146ab232ec1a7647d623ce8bba0ee911e74904244406ab41ff823ea869c469da32d819760d0706ab048b80b1c123f03d801f788f3c139011d4922c48b7235790d64901046af835980dbc0de6070b845f016b68b5a42ca0323890c43d980fc0479e08e8863047ff84815141e11e743f0048443e44123824144670238811c908b7098e86af835980e1406f405ada2d690b3406510c7d0b33053d02bbd16b686ee43588de782c803d5c238811c9131d0bda16bd0b330381241d45adc21f826d416b917660bb716dd09d244e9a24e808a4098f4473a36790d681b02238c304e0d38869e465b032f81a0e0d0604e589d282d722ec8176c2dba08e88630452921438143c047a431c21100192e089244cb89b38891863086b30d8786cd2357c3854239911ce88cb045784828385116985af2462d131e898e46b5212a012e40d6b06f90b7e86af81bd85bf410010b5c8bb205db0214c10ac0b6e4203234f90cc032fe16bc9048481c82f88175c2dfa16bc8d9a4367246991abe0d66037b01c0418268be202fe0b7e88da8c138609a17c80bfc18fa17c40bfa16fd063e45bf2385d1acc37be08028b5e424d03acc0ecc076a08b3219448d341100449436690d9c8d5f06b301c280e02063e42f90c138609a45d455bc2d790d648d6a4808235981ad60be202f9116b8200211d1159e1121044ba113108820406421c047a88b7045c4200c41e031f42c5c08d0436222e445ba08028b5e424d0399c227c459a0800847444330219c449423a914240a130a6905f2059b8304d157690af0e0104620845044008f50d5f1abd098f44c72253c8b0c100510b4085e103f0e1706f902df90bf818fa211a159a08028b5e449b01d4909c8262a0970207e1864324a080288ea47ff01ca00e900ec707ad03dec1f6c0eeb4241213900d848d8746af835981b3406b204c7a42d44c5444bc4c7c1d4909c8419e2242448a0d508cbe1a370630432d232e9221e8cb6065d830e8899c23a91b3486ce46af835980d8406f4210d093e12ff063846550287852941a981aac06384655111286af8d9a8253081f820021078443418c11a148d0b465b019700d4c06aa062b21950838c21f888fc2b3c10fe225e0ffc0cf6067f83528871c1a802e9410010b5c8cba033c034ec080c897f42508b6e83080c57864f063e865d8d3b832d2425d196c065403530c5685678150821fa887f044ba15490cd08cbb1a350c3f08722279920d433ba10b41312080084744567815080aa48d17468d232d81976065a066d819a0080c847a421c044c88722225d0cf08cbb0cd10a7a15550466160f0472486f08e688578de78445091f85dd097e886101320135e89b2451905fa8200a105811bc081f45ad2434c6af42d6911cc86f446b30d7f85ad2357c6f3415105b741ac46d342c5816b490c946f3218881abe070a0c7d0b5a48620c5e833d019f8099026be0de88d660e11047443340337885f421cc23d411e910e6224a0800847442362235d114e0454045f90258212081f840fa221c48fc25485bf42639105c262a0d62374a0d848d8a46af835ac1bcc0e1b070d016b10c7c852e213508ea437b237bd1abe0d6606f30361c84342e4c62fc32ec66f427384ed442085af411e9196c336e0c60865a465d232d8197606a606ab018a90c2018e208c0235e11d486ea46eb2357c0d620de606c3041cc24141b091abe0de620f30b8e05c78c9285d38b7e8200a21d80834122a0adc2bbe0802843020d90b330b550a370a6905ac438121ad06f54169831f424ac0b3816b2195418e20802898a44c7220b8085c207e0878122a196c342a0be418fa0c30324a08028b5e424d024d8140e262a166e18fa129c04a8145508ea47ff81c880e82120a11d48f52072383a1824143aa917fe3aee0f708bff0f110bee05fd03dbd159e158a0802844602392239d091488ce04158431880f040e42040304e16bc85e202ef0b7e83ff03ffc138e04e4077b23b79133e899b449f05ee837b237bd1abe0d6606f30361c1c2e405e0800847447ff03b180f580f7a03ed10258200211d11ffe0eb707a701ed808f48406466f232ec65d418785b742d79177c401e1bfe870246af81ad00d84070a06f5023a916b48b5b459b816700c7c8b4f09050b5e46af235a91abe0d6b06ff837c818268ba605e30b7e8200211d10cb40cdb020321e900f7411ea

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21891 25986 == neg 8 ||| neg 32 ||| neg 36 ||| neg 76 ||| neg 96 ||| neg 106 ||| neg 119 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 32 ||| neg 36 ||| neg 76 ||| neg 96 ||| neg 106 ||| neg 119 ||| neg 125) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21891 25986 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩, ⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.scInitC)⟩⟩⟩, ⟨⟨(sz.scPropC 1 0 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 7 0 (by decide)), ⟨(sz.scPropC 8 0 (by decide)), (sz.scPropC 9 0 (by decide))⟩⟩, ⟨(sz.scPropC 10 0 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 13 3 (by decide)), ⟨(sz.scIncC 14 4 (by decide)), (sz.scCapC 15 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 32 ||| neg 36 ||| neg 76 ||| neg 96 ||| neg 106 ||| neg 119 ||| neg 125)) (b8 : f 8 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b76 : f 76 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b119 : f 119 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 65, 73, 153, 193, 213, 239, 251] := by
    by_contra hno
    have : (neg 8 ||| neg 32 ||| neg 36 ||| neg 76 ||| neg 96 ||| neg 106 ||| neg 119 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 239/2=119 by decide, show 239%2=1 by decide] at ek; simp [b119] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b119 : CertH5.Sinz.extAssign p w 119 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (119 : Nat) = CertH5.slot 54 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b125 : CertH5.Sinz.extAssign p w 125 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b36 b76 b96 b106 b119 b125
