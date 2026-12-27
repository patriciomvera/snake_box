import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9329221763)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 37935634358277) (leaf 78582687194285503361908741))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666230281))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 1138699) (leaf 14844279480323)))))) (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 24740957888517))) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95118293082253) (leaf 112710479093893))) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183188128672001376388) (leaf 1171471)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 81605370723245044522893318) (leaf 96217938911367))) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 120294539230241169366663302))))) (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 44531361882121)))) (.fork (.fork (leaf 44533509398537) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 30238650327047))) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84022336846697872777953286)))))) (.fork (.fork (.fork (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279848181778)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782145159))))) (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 6107127827) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10537361555)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 14698143899)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 121506572230797))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 53330676293663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))))) (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 88255274414891845003001860)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229436549))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))))) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 127548389367904913555996806) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 22542605918217) (leaf 57727112241189)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403964965))) (.fork (leaf 33538124898317) (.fork (leaf 33538124849165) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739076749) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 1433647))) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 61026049810471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34637770743823) (leaf 61027123585067)) (.fork (leaf 34637770711055) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 1450033) (leaf 35737416622121))) (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 35737416605713)))) (.fork (.fork (leaf 35737416572945) (.fork (leaf 106114751783081) (leaf 132504104607919))) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913)))))) (.fork (.fork (.fork (.fork (leaf 132504104607889) (leaf 130572843752768134553338000)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773))) (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 64324987297813))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702859460757)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 65425170161715)) (.fork (leaf 65424633258023) (.fork (leaf 65425170161703) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239))))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 66524816023607)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117023) (.fork (leaf 64) (leaf 192)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042086981)))))) (.fork (.fork (.fork (.fork (leaf 55530505150469) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 136617030286625992707948676) (leaf 56630687948871))))) (.fork (.fork (.fork (leaf 56630151012359) (.fork (leaf 98530627489893313900199942) (leaf 98531217785703672605851654))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 114912455614661) (leaf 128107132035269))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 51132458688525))))) (.fork (.fork (.fork (leaf 59928820162629) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61029271330891)) (.fork (leaf 52232104534031) (.fork (leaf 52232104501263) (leaf 61029271330831)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131405666967751) (leaf 131406606508239))))) (.fork (.fork (.fork (leaf 122609573945487) (.fork (leaf 131405532717255) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 53331750412365))) (.fork (leaf 53331750412305) (.fork (leaf 53331750395921) (leaf 114912858317001))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 132505178595529)) (.fork (leaf 114912858284177) (.fork (leaf 132505178579145) (leaf 132505178546321)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 64327135158293))))) (.fork (.fork (.fork (leaf 64327403610181) (leaf 48933972254741)) (.fork (leaf 64327403610133) (.fork (leaf 64327672045589) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)))))) (.fork (.fork (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 134704470319301) (.fork (leaf 117112149942421) (leaf 134704470319253)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426915254295))) (.fork (leaf 65427317907539) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 122609976631447))) (.fork (leaf 118211661586583) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 53332287348821)))) (.fork (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526963769429))) (.fork (leaf 53332287332377) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912))))) (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))))) (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599))) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051153) (.fork (leaf 70925010313297) (leaf 70925010280529)))) (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523)))))) (.fork (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15504007363) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 59930162520133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 65427854647335) (leaf 108203214782563847118569510)))))) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 66527500738601) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744))) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899593) (.fork (leaf 128108474212521) (leaf 136905372803273))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216616) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 1941613)) (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630988) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))))) (.fork (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 140203907735783))) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))))) (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 132507192107241))) (.fork (leaf 141303419363565) (.fork (leaf 132507192107185) (leaf 141303419363561)))) (.fork (.fork (leaf 132507192074417) (.fork (leaf 132507191877809) (leaf 141303419347177))) (.fork (leaf 132507057856721) (.fork (leaf 132507057856689) (leaf 132507057660081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419314385) (leaf 149916247450678124873580752)) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975031351) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 66528440295513))) (.fork (leaf 66528306077785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))))) (.fork (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833451))) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255266907)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245))) (.fork (leaf 141304224768221) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985951)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241))) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4276489))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4325661) (.fork (leaf 4342045) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4358445) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4309295) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4292927) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227417))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))))) (.fork (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4325759))))) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4440461)))))) (.fork (.fork (.fork (.fork (leaf 4489613) (leaf 4407695)) (.fork (leaf 4489617) (.fork (leaf 4424085) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489649)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424129)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4440517) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))) (.fork (leaf 4407783) (.fork (leaf 4506089) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))))) (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))))) (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 112161460944936) (.fork (leaf 116559507521576) (leaf 11275034664)))))) (.fork (.fork (.fork (.fork (leaf 14698217512) (leaf 11275165736)) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 98967723868206))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 116559910174766))) (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 116560312827956)))) (.fork (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 116560447045686))) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846)))))) (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))))) (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 116561923440716)) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14227824724))))) (.fork (.fork (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 876635) (leaf 1925211))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107921520) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))))) (.fork (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 38119047188) (leaf 38387613732))) (.fork (leaf 38521847846) (.fork (leaf 38656098346) (leaf 38790381618)))))) (.fork (.fork (.fork (.fork (leaf 39058980934) (leaf 39193231434)) (.fork (leaf 39327498320) (.fork (leaf 5210681) (leaf 5292669)))) (.fork (.fork (leaf 5374599) (.fork (leaf 44162933309) (leaf 5456529))) (.fork (leaf 44834103871) (.fork (leaf 5472915) (leaf 45505274433))))) (.fork (.fork (.fork (leaf 45639508545) (.fork (leaf 46310679107) (leaf 46444913219))) (.fork (leaf 5735091) (.fork (leaf 5751477) (leaf 47787254343)))) (.fork (.fork (leaf 47921488455) (.fork (leaf 48592659017) (leaf 5931723))) (.fork (leaf 5939787) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ff8bd98647032c1a28d81d0e0ebf03bc643d87ff17b30c8d6653307e981d400ea20ed703b601e100f7c0f9707df83f2c0fb4e56d72a1229991ffedf4345130128b2b3429991ffc0fff6fa1a19e8c8bed0721f550a674553195290a880a7b02a0028bcca901a044ff401005c44664700d02238991c4e8e2a46e901ba80dd806e8037e037d81bd61e3b0413a23ac20c276b615fe6470c50b0a6647ff03ffdbe86867a23160f4e85332299d1ffc0fff6f6617d0d192e067a3111991c0390e0f2645190786c860f48eeca14652c3296a39c80e8c0ea7ca016523ca530ebe07b581f0328059480ca38873a075701de80f0d920a18960edb07cde4a283a703b4c0f920fcfc9055ecc3111991c0ca1e6514325121d88c2be3e2abd986223323801db8c2be3edabd986223323801148c2be3b2abd98622332380301c1d3c076a03c101ef01f9c618e1f6504014240a299914ce8fff6f6617d0d0cf46223322fb91c0c944881f042f010c80868048e03a603a7c0ea8074a425119390c60a89df030094b04a0e41d2214ccdf4344c782898c99c0a6647ffb7b30be868c97033d1888cc8be8b4e02d2191c0c9a28566057f4a8db111991c0bdf21d2214cc8a6747ffb7d0d0cf46223322fa274815160546029f01504150e09db039f392b134d2c68e433f21a050e428cfe0341037481a940d5b06b38351c1b7e0de7047fb28c894680458828b62233238183280e90858105530c61d20308c3e0f3007218533b7b30c44664703245a3a180ec00ef207bd01f041ee4e09b454582a1cc446645f634721c850e488dd206ed8379c1bb5041ebd9862233238192090e70073a03a703a98c31c1d26c8e0647f477f63e4b238191e8c8f087e2096f62d0b23804b7b237591d825bd91c6bd986223323803eecc31c3ebec5f28ffe2fc987e087ff03b3cc4ac1db21ffc5ecc3111825281cec0eaf077781df80f020f0747859857c3be43ff8bd98645244a5039d81d5e0eee077781df80f020f07478598e483be43ff8bd98644543a301d880ef407b407b583e380f920f9747cd98e487c543ff8bd986438451b03a1c1d7e077807b983ddc1ef68f7f03dc3888f0c74299914ce8ffe07ffb7b30be868c97033d1888cc82a0fd303f501d400ea20ed703b601e100f7c0fbf03f003f2c0fcc07da71d02286c144c0a1f0289148ed1e4c87b147a732379154c0a8bc7055ecc2fc99902d180e0e9e03b501e080f780fce31c90fb2af661900918960ea703b701e180f800fcf31c90fb6af6618fe50e980ecf077f01ee81f7607e231c90fafb1f18299914cedecc2fa1b8f9d1d0c0ebe03b003bc81ef407c107b938e81144c078c44ef9888f04dd8f811d4c0edb096f62f98240a12380ea8040145332299d1ffedf43464b819e8c7408a1b053982898143e05122e5e98f25103e085e073903a7c1cf4874844ef81602b0c4100114cc8a6747ffb7d0d0cf4622331d918ee5080c073803a701cf11d1ed9f444efdcc7af661888cc5f28452076983b29c16a3aca08028a6642e4a3ffdbd985f43433d012a0095204aa04ab01ce81d5c07580783017581df4e2e6b7f512de07ff17b30c1c46391442f01ce00e740e86074b81d380ea08ea603a4b888f0afc3ff8c5fe638a473b83bc81dfe62f90f090ffe2f6618ce00ea2076c03df01f80c7001f6a390e1435c6e90a6747ff17b30c446637344c7982e41f548aa605190721c2f2e0aff0ac90a6647ff03ffdbe86867a079338d410acc0aa604eb14af1a9600afa29e8069a458ace33903410345c0d2c0d47035301aa41ad40dab06df98d5517dc610331a7079c8533a3ff8c3b60f4e4517e28587ff182e47d54100514cee22302b235b181c4c8e274bcba37480dd40544053d815001bdc06fc06fb078ec104e888e04758adcced6d4c5c37441959bf266333466383a7f17cd8c4d131e0a664533a3ffdbd985f43433d1888cc64462f943b003dc9c01684ec295e2276e9d94120514cee223024718c610acc5f4b44e90276cc4b61cfa14cc8fff6fa1a19e898381d2209028a67711198c1513be630a424717d2cc1721d22bd986223317ca1d80c0163dcabd986223073d01e301d66615f1e3d065647ff019840cc4075403f52100514cc85c947ffb7b30be86867a3168212a0095204aa04ab01d601e0c0f0e02eb03be9c5cc62411def0b06055318b50c5be860117eb2735ca3ac29991ffedf43433d01dc987ce8a26222a068111c4c90ccc3fb0a67454582a1cc3fa68120b9286566f6618958c55886290315031581f6ee2b1458302a98c4464a4946eb81be01bee10a30533b888cc50a9a0442a0038991c4e8e2a46e901ba80dd806e8071dd68b853323ffdbe86867a312087d68533217250cac8fff6f6617d0d0cf4627d46070303c1f66e28a314f189043ea42c18154c536a0533b888cc50a8a8a02a00311d0e52872a472b237480dd40dd70374037b81bec0dea038a34c08533a2a1cc5088b0605531888eb39429991ffedf43464b819e8c44649920fa96271053323ffdbd985f43464b819e8c446618e03e8b41c8a8f13a1a14cc8a6747ffb7b30be86867a311181598c31c0b06312e83c79144c04ec312f152c0be96d3d004edd3d1b111e1178533b888ede3429991ffedf43433d152c2a244100509028a676f66022ac08ac0ed6076f03b2dc4800eb344ef829991ffedecc2fa1a19e8c44606010f2734b04a0e57fc214cee223311422c18c4628a8b054397cf11bce8deb46e901bb00e420e2a080c14758f193888c1bce8dea46e90375c0e420e66072b2251853323ffdbe86867a26a087648200a17251ffc5ecc02a40153015340a9b02a702ed81d160e8e03b083b181de60f6a03db03e3c0f9007ca07cb01f310f9c0f9e040d01038175c0f8b496f0299dc3e48a8b05438277c1e36e1f74583015851c4c8e2a46e901bb01bdc0deb84f50a6647ffb7d0d0cf44d410f8961ed453337d0d144c546b1e370a676f660112096ba8a6647ffb7d0d192e067a04c7813b0c3c0472db14f0fff6fa1a1690c3208b06c3750a664655a3ff81ffedf43433d012b00a4441004266234fd0d448cfe068381b381b7461c40ca2a317c0c5c060c032e2ac28f83c299919568fff6fa1a19e882020a5702688197149ec7c1e14ce85615967838991c4e87144715237480dd40dd70376037b81bfc0ddf038c01c701cac0deb0851928c884f4ca3403d1229ec0f5884c630cd2307c3cf02e8e031222fbb0cbc311d0ad885b45d1d0a664f33212b00a440c3323088840c3cc57d0da08a1f1209008a664655a3ffdc2be8a37028e028e80e84075e077701ed01eec0f7e30bf0128b0bb4299914cedf43450d828980a240f1767be0f3fb0b3378f014cc8fff6fa1a325c0cf4512e078ba13b02a02c5c746b3b82d919fc44b752050a6770b186f5c78bc29991ffedf43433d54748533a11e0c2b48a87305b1c2e82e4385550ba00e9b076960a6896f181d414cce0b330a2b44b80e7884ec2f7c8299d1ffe8e8f457f06809c16c8a2f8be3040042e43826d129604a604a783c28c27207716e2324cac15f551da14ccdf434513013b00b02600807ffa3bd915fc0b320533b7d0d662c8a2f051581dd134048eeb45f704061132c8721472321c911a7ec5ac46e90375c1bb60cfe06f381be01bb40d1e8bfd0a664533b7b3009d860f803e8a2c18c2188a8a02a302a3a2a557d0d192e5e3c2ab5086e07d201e2a480c217eadd3c29991ffedf43433d0a4190d9c86d1467f034281a7e0684653d0a67707703a3cc1368a8b02a3014f80a820a8704ede0cb8533a2c18c1d0e0b645438151286e4d8947d4641464533b7d0d192ed2f214ce8ffe2f66011481ce40eae075f01d841d9c0ed3076ba3b6c1d94e0b53059a274815160546029f01504150e09db305d382db063c3ffd15fc0872c18d12f92ced05c86fa1a85d90d148d17467f01a080d9c06a1148306d714a64265ec1708566bfe10ec74583450b897c90188533a277c14cc8fff6fa1a19e8c1508a1b0513172f41d648ec74300d131a897182566b8417211956e09b45cf8181018140606065b81ef0a19c5ef91f4f607847b581f181f3412de304a22c1b004429991ffedf43433d03e1db97a0afe296583c6909d81a0245f7040610e428724497ca37481bb60e2606ed010050b021a04455b02aac104ed62022db0f2fb03221ee825bc5ef9053323ffdbe86867a03e9344bc8be88a676fa1a325c0c021018497ca28bc14561ef68bbf0a6642e4232ad1ffee00b4313031380f80602507d5a128814cc8a6747ffb7d0d192e067a2e5e9810515f452cb0793a13b034048bee080c22fe80bf40c9f497ca36d9145e0cfe07a7b12ddaa8c680914cc8fff6fa1a19e817dc0601080c22fe80bf40c9f4793a39191b6c8dd7067f01be00cfc0a6647ffb7d0d192e067a0851951a81e9e84ec0d34b5a9853323ffdbe868c97033d02a98160c04a2190da2fb80c020bfa02fd0d1241e4ea1b80513013b0193e8db6467f019f834d210a32a350d6a47a7d7fdd154c0b06c00f3e90a1bb54ad0533b0c1d1c4c87144715237481bae06ec0374039581bd65ff8454502a3a083caad9a4fc160425bc5fdc2ff517fc01ede1bd60f1d0a6647ffb7d0d192e067a057f4eb3853337d0d144c0a6647ffb7d0d0cf4472d053323ffdbd985f43433d03dbea52c299914ce8cab47ffb7b30be868c97033d141c81ede512e03c72289809d8331642a2028ac145e0f5a4d0123d1917dc101845fd017e86b5287214391239190e489a6946e901ba81bae0ddb033f21a050d088de70713038cc0e3c072e071701cd01bb40cfe03410342815960d3f06b381b181b2c0db606df81b4469925f9c064fa18b80cb899b65552ad9a853321721be86864022c9a2e99148e095e22ca5ecd8240a29990cac8fff6f66016a016ae0b5a05ad819901d2e0e9a076701da00efc0eff07b983e380f9007de07df03f181f8e065e03ec2128814cedf7044ef81e41beaedf43464b82a98160d7d8214cc8fff6fa1a325c0cf45f5203c837d9115f40b06289db41947d357d0d192e5f57455317d711ba40721080c513aafa1a325c1c5e0e37039630e1853323ffdbe86867a26a08fa687ffb7d0d192e52cb4300944e815fc3e9a14cc8fff6f6617d0d192e067a02b302c1aa68c11e014cc8fff6f5b8299d1ffc5f3abd4d040158580481853323ffdbd884cf805332299d1ffedecc219b81f080fb887ec03f203f5c1dbe07e807e903e7c1f0c07d003b803aac1e1e04a22f8da2a280a8c0a8e0803ad1200b027f9ebe280a676f8aa2a2c150e12f928790581a1850a664533a2fb80c0240d5480c22fe80bf404ec072324be51bae0a1b0543815100a800a2b05178fa090df00f676f6aa14e0bdf035b362a203eb9160d52aa14cc85c84655a3ff8bd980538029a0291c148c35b34d34a19f919fe86814cdb233f80d00068206c581a700d600dae037301a581b7e0b4f432e303f8563408de0b8d21908110e067261728a0e853337b30bd9a8a6b1ad9a2cc8a1ae4d241f5d41025bbf0fff42c31782116965eb92f5e37b01866e894a03bc01de80f0578e61ffc0f0707bd83f2ef5ac1f080fd00f0fbd6b0a6647ffa1ce809450e961ffc5ea942a401d180ec4077a07b583e380f920f9747cd8d2ec7cfc299d1ffc5ea403f501d46d7e429991ffede392f4fa128a80ac29991ffe84a205333351ca8da4d3d267b951b89a7845ad283990b340fa05e3c2f3aa263cbc9c5e774535814e00a740a7609a9a6674bd04454307d7269a5a594299d14563e8247b3a112034d234b216efa16041f5c8bee6cb55e70450dde518d1d36b4181aa17ff289894c88533a263cbc9c5e514515828bc7d048f674f831799034d23801829104804533219f90d028d06467f01a081a0e0d4a06ad8359c0d2c0d4706df83568bc9e8a560244222ee17fd150c9a6e3eba8200fa0a14ce8afa0a642fa40aad4454a4f1532fe01514101842fd086e00e4287224723a37480dd406ecb7410a6745438b7a23474100514cc8a6742e4a32ad1ffe84a904ab03ab81de40efe077f83c180f0c0f0e03c42fa0417fe051a21ada27480a7c09df04ed81288862487724773b6fa1143c052a04b9033fd0d028d064ccea1a000d040d070291029280a4806b006df8356809e42059432e219b8505429991ffc0fff6ed8a19e00cf40a6b029c014e814ec0a7726a393d3cb59c4fc72ef323ab80eb00ef203bd03bf81dfe0782078301e110f0c0f0e03c426674b7d00a676a32228cc0c010d6e1ffc5dbb2ef1334ec7e5d773cbbaad46d280a90b349a7a546e269e13d4081ca07d02d68269a584ec3ff80fd4076c03df01f300fc133ce1ffc0afa2ee203f4c0fd40ed703b601ef81f2e07cc03f05db9aa3694054859a4cf72a37134f09ea0507303e85db787ff116b43f343ff899e6c2cd269e866749fb40f2a6ec814c882402299919568ffe07ffb75e5121e0a36051b814700e840e8703af03afc1ddc077803da03da81ee60f7607bb83ded1efc0f7f2ebe21288bb1e8afa057f03db9bb200f1745135474ade30a678533a3ffdbb085474078ba277cbb0c8b5e29560f6e85332275d4764299914ce8a1b2e5e828981edc8f1744efd28a853323ffd09453f1e09008cab47ff174910b5005a902d502d581d2c074c03b303b3c1df60efe03dd01f181f1e0fba07dd83efd0fc207e22ea1b753914cc8a6747ffa128817168d9646cba1b3119fc06800341019f80d9c06c2035081b70ba4cdd4b051707a4853323ffd094534f614cc85c84289018c00ca0858c43292177acaec29991ffe84a207ffb34f517168c9706cb21b3119fc0682033f01b380d4206dc2e9722be8ba4c858003e9344be9a0d74a40fa4d12f0f7b14d06e934299dba4c89dfa2350f1f4f3944f0853323ff8b7ca8a1b0539029ccba1807ea03a881db00f0807be03e601f801f9607e62e5e83ea9ba204d041fad0a6647ff02898b2ac3c9a14cc8a6742e4a1959b9f48bb302ed018a40c540c570330819880ea80ede225aa28980f2889dface30a664533a1959b9c68664074b83a681d9c0768077f81f200fbc0fbe07e3133ddb97a0c97051303e990f2089df2917a2beab1ec299914ce85c84655b7040b8425cc645cf81740180e06040605018181d360e9e076901da80f7807ca03f434338144c0512050f83e9d0f2289df2917a2beaaeed72f4b9860edfb9790a664513172f11ce407612dd90ec782b3512f8240a299914ce86564224172910a3c0a3e051f81d100ec007b607bd141cd144c0512050f81e310f408f5644ef8180491e09f41a3510a666e4203f5c9a8e4f4f2d6703f481f3e07d003b81721d131e0a1e22f123d9d0b025b9c2e459039434d241ec07d72c57d7d20556aabad14c85f48155a8abac539a1e54dad0457d5abd85332299d144c0512050f971e51d4e076e03e703f3cb44a3c9e08008a6747ffb71a1101e085e039c03a2c0e9c073c44ef971a915f40afe2aee8e8fa9202159a9564299d0b92dc5542ec03a7c1dac079243d821e9913be060102c087d490e528e5646e90375c0dd00702266d0a676e1fa2be8b89a89df078d14b28160c1e3ab890854803a301d88a55a3c6aa5940580b8850e76075783bcca32e1dc6a46c07c42c54078e8533b70e0b8668e76075783bccb44a1dc614ce854803a301d88b44a3c6a14cedc2c45458277c13b60f1b073d582bae11142781e8cda0e2c5381e390ec806012945899528904159ab1ec100514cc8a6742e4a12a009520ef203c103c180f10dbfa451301dc913be0b060300949284cd4100514ce85c9464b833ec9a8e4f4f2d6710b35095004a904ab03ab80eb00ef203bd01e081e0c078605ff96fe9160d6fe6a13c3bde14cc8a6747ffb6fa915fc0ef76df5a2a2c13be07724288028781dd4bf6f0eed5ad5a8c940e521ada299d13be4fda0ee50a6647ffa12880800848047ff03ffdb73684080204811481154090a073903ab81d7c0761076703b481da60ed7476d03b6ca02a8c972dda22be883de8a676de283ac913bf689214ce8ab625fc16e70aad43e900f153152920308a2f0390a3add1ba406300713166e8aa661586a55c8b06b75f0a6747592277e92ad6e70aad452e35f480d120203085fa10dc01c850e448e4746e901ba80dd80de7071301c780e5c0e36a6315a2014cf0a6742e4232ad1ffc58252da9a17440ba40cb603a903a9c0edc078603e001f381f8c0fcf05cb032bc1fa6cd3c4fd2a36d91b6e86dc467f01a000d04067e06a5836a81a2e0d6a2db716dd1b6ec89dfb6eb52cb0d348f27adb794b2c1e4e8a664276304f84e92f7f85332299d1ffc0afa2dac83c9d34d25b5e44e90276c42ec0f3a43060c8a456e4853474e50fff457f03eadaa5e8beea57b0a6744ef83ffd4cbc0afe288d0fab82002299d0b908ffe07ffb6c090814094a04a581298129c0e73073b03abc1dde0ef303bf01e000f020f0745cb817389e9e8c972d9a01dc513be5197457d02bf8ac663bda131e5b29296503bd9b65c0b06ac670a67454582a1c5bd0101829d70afa2d8a0299914ce8fff427602bf80afc1ff4477b358f51a7e86a044ed833f80d000ee66d822352c1b54044aa2150a664533a3ffd09d80afe02bf02258112e0ef66b1ea276c1dccdb04467f035280da9442a1a9e06d65a450a6747ff168ec9a8e5ace2d7a01db00f0807be03e601f800fcc0fd6428d4d048200a299d0b92dad44254012a40eb00ef203bd03bfc0f040f0603c42fa04b5c00bff2d7122a1ed39c299d9a1f51920b005ada44c79519113a4433cb59b0a6743b92277c0c000a3317ea099ba839933dc0b020adfb59b4cf629178f2a839d43a58533369b4b5724d3b22d690e94859a4f502a3701f40b57a0f2a6d5f969587d74299db377150a14ce89df2965b4468a644100514ce85c94254012a412ac073a03ac01de80f040f0603c42fa04b4e6daa744ef81800a494266e14cc8a6742e4232ad1ffc07726a3227c18151609db0773a2ffc85fc9a69433f233fd0d028d06575f233f80d000682068382258112e0d4a06ad8359c0d5006b006d70351c1b7e0d5a2d3d813c81dd4bf7203bb214a812e410274505219ba135429990a444147608030bfd09c204de045da059877ba2ffcb4dc077262a2318ea7df0a678533a2a1cb4c6873a03ac01de80f040f0603c4228cea32429999a7645ad21d290b349ea0546e03e8169541f5c94c8296583ca909d93f6614cc8a67695ea2fb8b47807a94519028ac2ffe8f6742760d84934d2867e4340abaf919fc0682044b835281a8e052202561051d8c221346145e299e14ce85c84655a3ff8192e5a0f45cf8301c0c080c0a030303a6c1d3c076a03c101ef00f9407de07e5b43381f4eda2344efd1238519511a8533a1e45b43c8a8b0543c782a2a1a299914ce8a8a0515828bc1ebe8f4b431802c1809d85a1045f70a60208bd10f4329411e2d054100508200e9f2afc07488200212011ffc59b244078217810be0430021881ce00e740e86074583a5c0e9c0750440381210b3e2524042b310dd014ce873c44efd2ac8533a32ad1ffed9bd4519028ac145e073c43a0239f9a8b206302cdd0b4cd0d0406a906b501b281b5e0dbf080d02cc8b38e59d7465702d7d8e4c29991956865c463f0295c0ca08db6467f034781abe0d7e023804e5814168a0e44bbd9c682bf0fff853323ff81ffe8c2a1016a1708163689eb0276053c8533b66d115171e0a0d8286c2467f01a000d9c0db75a490fff62a19ef78200217211ffc597542a401524152c0a9703a301d880ef40f6b07c701f241f2ed98e6cbb2299d19568fff4543828ac145e0f5743d0a31f80c601a0245f7019491b6c8db7467f01a000dbc06c2a1f70a676cc2965880ca08651431802fb80f428a2fa57f0afa2cbb2299d1ffe8a87051781e850c60065046dba1a000d84058c45af158f47c3cb7a2692c3ff8b232075103b601e100f7c07cc03f001f98b2d08566269d324d273e4299d1ffc0faa6ca903c991465655a1b6c86dc467f01a081a554b360b908d964366233f80d0406ce036e34748f0d8b7a068a00aff29ad320c25f91632014cc8a6747ff14d9da96004ec0d348abf517dc0bef1483217e0414843784367236790da08682067f01a001a0e0d6a06d7836fc1b9c0d5b06b701b041b6c06da0360164a8272c0ab62abc03d39145eb46209008a664655a3ff81ffec81142e1016c016be048861db8197114b60650433922c38a88630aab0a4585e2c349631cb2268f96b14f58cc2c8603e981ede078e59061310ea97c1600090286566b0c228f80a40074403b001e3164184bf22a2c82999a6ced4b00276069a4aa5ed513179922fb817de05f80367236791b3e86d0608ba33f80d0006820683838994f300d4a06b701b041b6c0d1f0358036b80dcc0d4706df835680d800dd209cb0383c0e4258d80f3153b282e4a1824183653b245dba26ec5c128987026883d59546604f2ab2307925906154bd17dd17ce15f54d9e0b92865644c7962d10bb00c0e060783a7c1dac07d4458301804188c8729472b237481bae06e8038a56c78240a299db14e58ac051916295091c55b70e91058007d303dbc0e900764a24707b62c4d87c4832b36278a45ed89a457d01990ab6e3e9a0902891a03b221602b1ec12050cacd22f457d161a909140cbe07b7a18040890588b02682381d1bb60e2b822f5875208ba17251c4c8e274715b302c1ba406ea06ed81ba00e420ddf037f01c600e400e0705dba4ea4a9b20bcb04b52b1f8200a299d0b928ba7030b1045d97f0514553cc01070a28c18920c02bc56080285c94254012a41de40eff078303bddb0ba860129242fd6abf98fff8200a1725095004a90255025581cee0758077903bfc1e0d517614ce8fff44e902a2c150e09df04ed960f8afe6584643b93609c773d610c1e360e7ab073320c2c1f960e5b0741cfab0741e621d668eb6590611cb4a9614e5eb064583507993609c3c7534e9997ec3b35a6d0fff42b3160a9a6e08792479ba15fac13551429c5c2c18a716d3b2a8a154b0190653978533a17250cac8ffe05d9817681896062903150315818ae06600330819881d4c0754076f03c2c1f360fce05d501fa9896a8c972c0081e51641854592c01a1598afee89d204ed8c83a9ee41f59926934ea14ce898f04ef95ff10c035fda14ce8a322bfc11e583eb415980b015b8a1ffed7f203eb22bfa965415981ffed12c6aa4a15f8afd257472be6281d6b735559c85ec05c84f7589f64a81827d24348a33f81a540d3706e595f5c0ca08bd3031f153b10bbd56b20b908cab47ffa317818b6064c2a082197117a4559705b9867282e423ffdae1457470f75881d44086578d462f0316c0c98541045e902f58af2e57b2467f034a80dbc225a0f7222e2d0d249f464340034c99364100114cc8cab47ffa1a4411ec847a4f72222dc162c0b17022d02c3c08d20d2b440b22e2d474806800211011b016f486a807b3219c4a5d657681e770fff433f21a0519fc0682034881a5811ecad4a058b0b8b8240229990b908cab432822f4ca82085de2ba903d99aece867e467fa1a0519fc0680034101a440d380d3e035401b680d2c0dbf047b211e90c88845a02349565c0cdc04886975811a8125e0f3b44bd013a82735538daec086914349233f80d0006c2aeb90a66423d211a4a5d75ba21a540d3706bf01b783dc893961750216310880046a555b55a02a71a11b008f486914349233f80d000d7e036f01b0a88249975112c042c033f233fd0d028d064342233f80d0006820683834281adc06c106cb036981b6c069c036d01b980d2c0dbf036001b44272c5729032835c61a2095606090085c84655a3ff81ffe8c5e062d8193017e68551032e22f48ab2e067242de0170826fe1222090085c84655a194154ac0bd30322212213f188cdf066f01778126e88f20b1d05c8422e018c0adeca65d433f234190d088cfe0683834280d820db6036001b440ca0939605e9816390bbc7e320b90a0752174219410d22869245e9833f80d00206846bf01b080bbc13960b1d0f3b427531f88533a28b8a8b8b2810f510a664533b5a24ad908a8e02a20428d1bdc86f846e90375c1bf60700071301ca41bac062444eb95b3828ea3edead9841f80f29320c2a5814e5c18643ceead7e539a7d52100608028de746f5a37480dd806e807153ea985332299d0a800a2b0519028bc1ecc879469bba1ea1a96004ec239794f4034d22f2962102a41917de05f8034101b391b3c86d05052035a80d980dbf067f01a001a0e0d5b06b701b041b6c06da036015a5daa241396aaf10fb74a3aa38991c4e8e2a46e901ba80dd806e806f7038ec1bec071c06f5b5da85332299d17dc060103ca359e514560a2f07b321ea156708db6467f019f809d81a696c250a666a58013b0a7a0552f07dba2a982f2e681214cc8a1b051301448143e079443d423d9914ce86012b2d15915acae86e846e9a29fc150c0dd2037501c300e1c09fb60f68a168260023a87f324a1214ced64543742374d1bac8dd203750375c1bce070c070f81c380df010a315c1a29e814be1157578b0401499b2209d0e0288ca04b381ba81c3413faac708e76075783bcc0efd58ceac30854803a301d881f1c556a1f4814af50bf410185a2401c850e448e4750dc037480dd406ec06f3838980e3c072e071b152aa98c4299914ce8a2f051581e8534ce0f57429146118200a1725abf0854c054d01f2015be0a666b0595801ac0e860105130f1b8803a39991ba40e260ac30a666b00218041e3684ec29e8069a6affcbf2d68bd57e91ccc8dd20713152f42b04401ca97ad25a09028a66432b356dd14360a2602890287cabb2d5e345ab816b016b60e9a03b403d291ebc860128b5b23c18403531e080284816aeea10c810cc0434ab6b511a43ae23aed0c034dca1cf40eb303c845428200a120514ce8656480c2d1200e4287224723286e01ba406ea06eb8379c0df40e1f0717837e80e6855b90665229383e5a8a5f17380247d104e88c70475047c8240aae2c533d53450b0d55960b9286012979152e4ab5a0bb7460d82a9ea5bc1859828432ad1ffea7d92a0609f490cb8869245af81a00171686c202cd058c833f21a051a0c8cfe03410341c0d820dbf036051048240232ad1ffeaada03388fa482444299919568ffe07ffb560518b6064c032e2295c14168a0a44bb025c808e08c2a02de06728200232ad1ffe8650463f0197116be058c49d20b1b84f5018c00ca08c7a1b0f8299919568644629f2337c0970053c4265212b912e43769a2548ddb97d30db660f72b8faa94a2fb80c02101842fd01c850e448e464723a1c911ba406ea06eb81bb01bb60de7071301c780e5c06f8071b03768aa5c553403c803acc16163e906a2705c86a9da99750898067e4340a1a1159920cfe0341034281b6c0dbf0368d411903a881dc0ca2865250342316c0c60aeee641954be08028a9e02aa118282c7554ac533429991cf4b20c0276069a5949c1205aa4c891ea9630481432b352c50b580b5a05ad81da0197e4117455b038991ba40e32071d8396ca98e0b3f42d0211d864b50e0014cc8fff4276069a46526af3245f7817e0902286ce46cf353f00b840b5f067f01a00876e0db606b901b100ca08ab3a7e30480453323ffd09d81a691949abcc990228d9e42e1016c00d0004884ddf81a7055b4e3ce0b90d41005d321b391b3e8cfe0341036d81b7f3b0a0800a65d040b281a1116e0c5e047b2a9690d22b4a2272d040142e4a2a9c0aa80bb74413a25bc0984133a090286566a5e22d5c16b40b5b032f01f61a98c8601a2750ab7a2dd0790453323ffda70e857e027614f4034d2513a45f73295aa5b06f58a9543c7a1c64c1431c672b6815b754b145f70299909d854b0a9591e19a95d0fff42bf5367a9793492a9969018a9e8069a594ad4b052030872146e90389991542999192e547a44c794ddda8f08adf2396813b0a7a01a690d0122fb820308bfa02fd01c850e448e464392237480dd40dd706ed8379c0df40dfb0383038980e520dff0384038cc0e3c072e037c038281c5c073406ed0428ca8d435281e8d54774deb1ef48f8487d1a891d3778533a28ca40ac299909d8150154c30a4b53692359e859a1dc20b9285da896b06019bed0a674517928c9708e50250bcbad238200a1725095004a90255025581e1c05d6a62d0a6743ca228a87b3436590d988cfe034101b380dbc06dc21bc2a41a600c29991ffe8afe02bf1511d0f348790451314f429cbd4f840f281ef44759d4068200217211956d42a032e350c4174c8d9e46cfa1b450d0006820685035c80d880684059b2d1c29f841721184c067246e7350650d0405eea265048042e4236f91b7e86e1434001a081a1406a803620367c1a5e0b3645d3212210bd805ee7199048043732373d0d000d07069581aa87198122298022e9a0b908ffe05d327ab85f9c1b790dc28cfe068501a441a5eca1e8a1614e642fd040610e42872247232391d0e488dd203750375c0dd80ddb06f3838980e3c072e037c038d81bb54c62161c2cda0800848047ffa345c0d2c0d33069d01b301b7e38f242e1016c00910aada04433f8c853322898a7a01a6929edb4e5c79dd4f54a7a2b29345f714e5c1d6c539a652ad39705f703ad9789d4e5c799c120114cc85c84655a3ffd0cfc8cff4340a1a1164180cfe034001a081a140d6706cb01b601b6c06c906df81b44520c2cc9032921945174cb46b1a2c831ec54d018d214cc85c847ffa1e311e5c8a26057f015f8a72e867e4340a1a1119fc06820685034680d300db606df81b44520c32955664819490ca2885b042d2ccf8d348ca55578e2c56548322fbc41480682068b81a580d4c06a9653d538729c2b41cda6ce1e3299eed3670f2153772166933d90ee007ec217f3151034d28fae6072943b10fb8c5e242335343864b94d9c0f2853622759878ea9791492a4754299914ce89df29b2a1e49144d4b5614ce8a8e194f90a385332289a95e4299d13be43a10f2504014240a299914ced342450d828980a240a1f29a4222ac08ac0eb343ae23aed13be534c023e22a380c0241d52979478e86f3b387d1ba4072156bd0a6762a122a2c13be3e918bcd3e833fc75340a677533d14cf0a67695e03acd13be0601a62b0a6769972274815160a8704ef94af08a160f1e699822fb8a73543e87d221e2aa6594c56a62e1c866890101842fd086e07d20072143912391d0e488dd2037501bb01bb60de7071301c780e5c0e3606ed0c8a81616d44e1ba4681687ce1dca080285c96982a15200a980a9a077981ed81f1e07c8298493acc3e2416000ac48e26692307148240b4c05091c091e340504014240b4b8d08a408ab022b0246812360eaf03b103b3ca5780eb3697222c1a973c1c851c8c8dd206eb81ca40e6810074f350a67452f012f87f344a1214ce8a3215ce847ea71a8764a96e23af81dde0f6b03dd14af0a45e1e32340485a8076701df81f1c52cb295e0790833f21a050d088cfe0341034281b2c0db6a5630fff43662a4b84c7d1978200217210acc4eb35a2e07db45d122e5604a7cf9d8583078649b14299da2663e2a3c33045e14cc84ec286f90e850cfc86814342233f80d040d0a06cb036fc0da22906a20b4eb31d8f07c6a32f04804533a32ad1464527d451b814701474528a030082999a5180f3f44eb829990b908ffe029e27f750d688d6a431801a000d0406ae06d381b7013e48650432922ef817a62fce64e2cc1b200f0a6642890287c1e7e87aa42c00ae74a4c4ab5e472321c911bae0ddb5bc30400424022999a45e885f0218010c4a4c28a720535014d80a240a1f0227239f90e80868a468b233f80d000d4f06a58160055a825c40fce8ad78a49523c214cc8580292e949726a5c2fba88cc1a291a2e868c467f01a081a0e06dea4990a6747ff011481d7c0ece076983b5d1db60a32a23706dc06cd51058380267ed7ea41c010e048dd206eb839981cac100702c02bc1820021201101c090e27598e8f87ff03c1c0fc00fcb24c90faa842f039d81d0e074603a603a78a4381d2209028a66432b23ffda32e851e051f028fc1dde0f6b03de01f0009145073464b819e8a43a8601a4370f6f68394eb38533a3ffda4288b4b051903dc9160d2a6e0b0051f54374237691ba40ddb06fd81c001c4c072903920ad7814ce85c949b5a2a9c0aa80bb768fd14611151404d044cfa25bd17ce0c1f188d0a6742e4a28b8133e8beb158f0a674300828c8a35004014533a1120a35c07a068ef215500ac88e264715238ad1ba406ec06ed81c841bd60e0725ff3451c26841005104ed1d543802381d1ba40ddb0390838ada494100514cc85c942682267d337e322b04bf01300109e0f2e47ab214a8a3728dd2039090c14176e8c1b055389ec10a440e27547621ba80b5c0ddf038c2e508533a37981bce0dfb0713051d44f60046804b7a11f1151cbbfa981651ab136e8ac78380237480e42d24a08028a6642890287c0f408f564fab118a50e00870146e901ba81c360e1a27fe2130011d4142609028a66432b23ffda2468b5702d602d6816b6077e07c701f781f8c0917267ba325c0cf451370ea5d1708200a17250dd08dda507da37481bb60c1f060d837ec0e000e26039481c90176e862445f382f98099cab690ac50a674519516d830b0af3a89da2c1a8af429990b928512050f83d291ebcc8f04fab01c05176e86ea060d82a9d5e1c100514ce85c9608ba38991c4e8e2a4715a37480dd406ec06ed81ba00e42071806f58381c09a0899f49c822f2ca28acbfe420e02a3a600410050b928e264715a37481bb606e803908381c81f2209e9cf63e9a160c1475455330e687ffa2d2c3a964af00fb1284825050d8a166d0b061b12c363850dd09e8533a28ca85c4baf85d6144a63de0f3a61ffea65d0f7227bac5d5093eb171f0a6745190180578b429990a240a1f07a3336807ad42c180c021e1916940bc45200eb443073321cd11ba40dd706fd81c001c8c04d044cfa4ea5781432ad1ffc09b244d7a19a030650d90329544090c824e5a0b908cab47ffb219518bc05de063f041282c6429990a442bac0318019491b6c86dc467f01a080d9006de06b501b307cfa14f20cfc8cff4340b039419fc068003410359c0d8c0d96036481a581b7f0bf61b6c9b495eff33164533a2a280a8021b820a3240610e42872446e90376c1bce06fa071303769a60c299914ced0bb450d82a1ca17a898f0276028ac145e0f5f68608f4b9a2bad858d0122fb8565e885a3df90a6745190791853323ffd094542ce0c021e1b097c92a6d39ed1b5a09008a6747ffb42818db489d204ed83cd915fc152a5772a221834d2867e4340a33f80d040d4a034b2f7b8533a6f5c3c8c11e008028a664533a17251ffc5021683fa252809520956039d03ab80ef00ef203bd03bf81dfe0f0603c221e181e1c507203c42fa0487d289df03b9228780eec98018a230ffe283894191146c0e86075f03bbc1ed607ba03df21f00a0e442cd1f0d50661fff0ffe07ffa21781ce40e76074381d180e9807514753914fd192e05a497cf0ffe282d03b5c0ed80fbf03f001f98a0b64d1f1fad0c979ff30a6647ffb40d1192e0a2602890287c0b480b4b27c514100a09885a807c7d03aa822940e91d2e0ece03bf03dcc1f8d34ea1d160761077983da80f9d34ea08a40738075783afc1d9e076e9a7548a143a703b4c0f020f7707ddcffaa69e93d3c9f8e43a5225a916b49a7842cd076f83e7c0fa0077007e51346d131f34de14cebe83480c2d1226a1c100109008ffe2809210200812090b024303ab81dae8eda280a10b3476fc325c3e133ace14cc8a6747ff13ff90b50074c076783bf80f740f8f07dd83efd0fc44d3d451301448143e0f1f43d233d483d743ffd15fd3fb6104e89674dcb0fcf98050ffe07e981d400ea2076c078381e101ef607be07cb81f300fc1300a14cccfbd26a393d3c9f8e4fce428813f619fbe873a03bd01e185cac454442ed43a5269e10b345cf60f9f0d34c2fea2a241ec87ff01fa80ed8078403df01f300fc007e607eb2e1987a743ff89f96076c9a370a6767e310b340ee1346e1ffd352a1de40eff078303c380f1087725f408180013bf0d6e08008a664533a17211ffc0c97051301448143e4f9c44a50253c1ce60e76075783bb81dde0ef303bf01e041e0e8f0a078581dc50ee8932b0fb68d1705cac2e8904ef902709e961df214ce8ffe27b013dec9f144eb3462583a9c0edc078603e001f381f8c0fcf07e9a3c9d1f6ccf7c1e9f0a6747ff015200e8c076203bd03dac1f1c07c907cba3e6c1e3487a147c52277e75f41001090085c847ffa2d78171e8d97436621a000d040d1b06bb81b089ecc4eb342a482a58152e08060569a894058d4172119568626062702e5817344efa14ce8ffe051b03a1c1d7e077807b503dcc1eee0f7b47bf83c5d1e7e87aa44ef8180645fd0b347cfc3ff812940f0761668f0f8200217211ffc040a04a50252c094c094e0739839d81d5e0eef077981df80f020f0747858100810140b9702e702cc814cc8a6747ffa2d78171e8d9646cba1b311b368cfe034001a081a140d2a06a78357c1afc0db3036f0352c0d840d0f06d381ad8272c4f14450d828980a240a1f03b8a277c265722be14cccebd277d13bf09e068a6e2785a10b99886265a14cecf040f402160426560a321b12c38f84c79ff4824022999337e053c51ce81221087026be18b64c430ca504804533232ad9ddc8cae062d8194154ac064442442295811ac141214cc8a674655a3ff80cb8b45503b8b3b3d17e6132b0537014d0642e06524328a3bad0c600c7a0337028a80ee8cec85733323c1162e0a5e025f01c0111e68dd202349f968533232ad1ffc0bf30328a337c13ae14f20900ae4a0244221c88ec08887089d0cab43292194518b6c8720c03027214cc8a6744e90276c1dcc887204d7a11390a68088647a7040145332299d0b928ffe2743212a00952073a073b83ab80eb00ef2077f81e119b082e7b1a2e0b95899e49f3b63fb01dc91b2c8d9744ef8180419fc06800695034dc1ae60d7726d503be99d1c8a279af70a664533a28c85facb237423303ba90a25217e1ffc4e7b03a801d441dae076c03df01f300fc04d8426268f268200a299914ce8fff67212104010bc0e72074f81d509b081f17173d8d1705cac4cf24f9db1fd882068e7a46cb2365d0d0409df0300833f80d00069006bf836281a540d3706b9835dc1b8c4dc9450d829c814d40536051381448143e48ff073fa1d059c3e4dca02c201d2908cc1e324234816719b3e1f40456549048533a17250caccd8f44c78277c9b284e3545d9819840cc40ea6076f4c4d8200a29999c328412039c03b585cf6345c267927ced8fec060106cb233f81a544dc9450d81448143e075c475da5ca51bce8deb46e901bb00e420e068f1d05c9432b338490bb00cc6066381d3a626c100514cc85c947ffb37ad0a980a9a074581ed80f902e7b1a2e0b95899e49f3b63fb018041b2c8d97467f01a001a540d3706b9835dc9b500f8b66d9a29990a2407a24563238991c548dd20376037b81bd610a394650a6666e3a3a5c3a962e7b1a2e0b95899e49f3b63fb036591b2e8cfe0340034a81a6e0d7306bb9372514360a720535014d8144e0512050f83d291ebccc0b0fab1372c290c1f621ffe8b5e91d30fff66cb4db3a6a623a185cf6345c172b133c93e76c7f60300836591b2e8cfe0340034a81a6e0d7306bb936a81ee4cdb226bdc85f85332286c0a240a1f03d023d5998161f56290d0a6647ffa2d789b44480f4539029a80a6d23a614cc8a27983d34437f31040047ffa2dc83cd8c1271a3c21080089c888711bf0b5e260f480f875f01d841d9c0ed3076d9bd6a6c1b36189aa44d84422903af80ec20ece0769cd7d875303b6c923b33ca1d66079203c801e500f180f1b26a902cca6bd5073d943c299914cecd3a4759228988c180eca66b822a1c0b02cc5a0b020ab60533a680920308bfa0390a1c891c8cb31664f9837480dd40dd7053d8150014560a2f0565837ec0e0c0e260719838280e68346502b0a6a0109a40aab69c3040042402299910be043021ba873c8deb8a6784eb844e83bc03ded859a1f0a08028ffe040f914fc3a8c29f80a847cb61ffeccf242d207c2648ed0b343f250b347ebd0b343f4429991ffe867a99e50a664533a3ffd094404ec2695229f8151610a346f7237481c4c454f29b10a676343a27787f16c86f8a891a4b8f0d45444d34a2d3d0cfc8cfe1b170ffe03f501d440f99341214ce8ffe268723bc81dfe0f0603c223c380f10be8103b92180013bf0ee21ffc4d0303f501d440f7c07cc03f001f981faca5991bcfc2e4a67d04b78859a44b5267b03f480fa00f86206a9a02853323ffd86723f2a859a3f2a14cec2cd04ef8f2aa1720fd68200a299914ce85c947ffa325c97ce4c176668212a009520e7703ac03bc81dfe04a2057f11cb40ee489df03008299914ce8a3217eb2707d977cb23749a7211d8118e077647752287e310c100509028a676662a10481234091b076b03b788e5a1bd71d670a67665e22a1c13be4c1c239681e400f180f1b9325040145332172598d88a1b051301448143e4ca342a602a681d1c07b603e403c6d0f588476030082b191c4c8e2a46e901bb01bdc0deb347b0481664e21238123c0e9f03aa06f5873d41005090286566642216b016b40fbe07e381e413a960f4a47af211d83eac48f04c0801c013c648dd2046501ba01c760827455d85a08200a12050cacc992451f028fc1ef407c103c623d590f408601023b07d5891e098100380278c91ba408ca03740386c104e84c00a134c21096f1310814ce8fff457f11cb498c487b603e44b5d8533b31691d340fbe07e381e413a964c520fb10a676628a1d101ef407c107b921e310c020a3295394c4c6626a3a7c0ea86f5a97d0299e14ce879403c91307093248a2f230a21e298c1a8bee340505c847ffa2d7815fc472d172b07c5c3eda462b45c7a36591b2e8cfe0340034a81ae60d7b06bf01b781b960d3206bb81b08272c19bf1917907b1174cc94105651074437aa88723aa30a6647ffa128660cc3ffd15fd04de8e5a39ea0e6890ae68870fff457f41f487ff01fa80ea2076c03c201ef80f9807e003f3130088e5a4c041e4d0e264715a37481bb606e803908381e314c299d14651e2e1437264a3ec032ae14ce8a3211ff07144715a375c1bb60e56070392c186f3a37ad1ba406ec0390838aa3c3432ad0d2c8d2f434103428878aad3361bc21b84faf41c9080c428ca4c943ffd169c0b4b057f0299914ce85c9432b23ff81ffecbc145d78176017640cc6066383a7c1dac07e664c92286c150e0a320517828ac8be8879243d321ec117dc04a2259aa13b034d29e14433f225c80a55269614cc8fff42514bb78200a1725095004a903ac03be996e41dca08028a6642e4a3ff896d684a80254812a812ac0e7703ac03bc81dfe0784477d32dc80ee48a2602c081fc90ffc0ffb053332cd509d834520d34a215c10b4067e467fa1a051a0c8ab6067f01a000d040d070345034680d300d6706bb035c80d2c0d4706ad02ac88ca404f203f823ba908c20fdf43fe011981fb48ff607f323fcc1fce87f465bba1fe24fac3fb80fec0fea03f7213207edc299d13be0a3203008bf59646e8464269d04014533a17251ffc4b4442a602a681d1c0ec603db01f200f988f8b65ad03c6d146406013a8f0a664533a2898966a84ec1a29069a50cfc8581067f015851ace0d760713238a98ca40dd2037601e891bdc0deb0517c3c48533a3ff89668075103b601ef80fc04992450d828c8145e0f264533213b068a51a4692f2299a14cecb0e44e902a1c13be09db259512c6c964c4b2395770a66473d21cf9144d1a421dbc17294bfc468e8240a29990cacc90a451f814800f824a350f190481432b216b016b60fc723472160433c08722430e01ba8156c0e3315e704014240a195995848b5702d602d6816b60e9a03b403f1c122e0cbf03ec32bc10bf410184390a1c890e488dd203750376c1c6e071e0397037682e980827455da0388533b2b61151405810cf0010050b92a5c80b7ea31290c488e264713a37480dd406e8071d81c702e982d8d0413a2edd157605f2167f0a674cf012b4109480b0725179041d60ac5bf614ce85c942c08b61539a0167e52e40389d151c06ea0625218910e382d8d208d0a676546a28c8957acabc345f4abb4300cab987b901d2a48541005090285c9655121158115e0ede0b94a379d0de88deb46e901ba80dd80e3b0390868a11c0c0e2a0b7ea2aa8157c16f6133f0481654f212380ea8680a932487c102c08299d952a8a8e132a0996d34004f02303c16fd4713238a91ba406ec0374037ae083c100509028a66652f929550868048e03aa039e90e948a2605332299d68a4471e4276069a50cfc8581055b0680919fc0bfa080c2359c1aec07214391239191c8ec65206e901ba81bae06ec073fa379c0e180e33039a0385c145e04660f178d17d09e918da0802848144558115812340ede0f192379d1ba4072133ff0a664533a1959947a866203ca32649144c0a2f051581ea194803d9a08028dd6071d038f894820827455d823ac2d142aae2b8c29998b7284ec9349048145332195993da8a3f029001e311ee48a2694510a674515992a8533a28bc08cc23fe1bce8deb46e901bb00e420e2a080c348a85332d1488e3c84ec0d34a215c10b40581055b019f919fe8681468321fc919fc068003410341c0ffc068a068d01a601ace0d7606b901a581a8e06ba06ad1194815640aca027901e8108c207f047efa11981fb48fe647f3a1fd11fd6c9f3056581fc51ff40ff703fd03fc81fde0fde610784d1838b238b91ba40dd7071303919a28c299d93248a1b053d828bc145649a022de266fc938ac9af62fa240610e428e464392237481bae0ddb06f381be01bb41a7a238f269a50cfc8cff4683233f80d000d0706b3835d81a3e06b006ad117f88ca404f20bcd0f3e82002120114cc878a478b214a80a440872029e2b820113e8d67435a211393aa21bd5467f01a00110c082b0695034c992cc29991eb68f4744b9014a88e3c9a694d01219f917dc0cfe8c0f0a664291012b08b2118468be885fa080c21c891c8c86ea06eb837fc0e100e0a04d381348156c45b65c150a664533a17250cac8ffe07ffa11e092148c0e0607818200fccc9370f849251116960fb364bc2274813be09db025101e491e6e8a2662f90a268e3d040145332299d1ffe9a4b0e9a012888b648a2602760ccd48e3c9a6942c082ad80cfc868142b0a33f80d040aab03450359c1aec0d96034b0209d8ca408eb03d3211983c648de7437a237a91ba406ea06eb837b81c640df6072b0428c15e68af64623a16e010fe0a8602e32113910d47c163496472d236d879282e4232ad8c5699bf05e9817a817a41ef14328321b8faec3ffd0b480afe925b0fff45af10ecc871cad3343410371d6894299914ce8fff63fb124740f2489df02511247d16bc480f4539029a80a6d23f61f66979792370a664513481785332263c0c02485f42890287c0f4c87b042330c8dc133e9336426001ba11ba4072919240c46853331e5914e40a2602890287e47f410010b388b3a497501086390d219c2e45228646bc3ffd15fc2e56173d87ced1b2c8d97467f01a001a540d3706b9835de474c1005133e84d064752130012ce400a80ba17260800848047ffb07b1916a0aca20e8820593aa284380820412782e4a3ff80fb48466097c8721c646f017614ce8ffe246481fa81e4c8f4e43d8a11d839ec2de80d218d1405d9a8a8b8f030a67646021e511ecc847603008277c39ec1a4356f148a48db51f5623c721c010e048dd206eb81ba01ccc0e561a2190d5824023ffd83d8c1b2421c052a6093c73d85bd01fc044cfb18cd214686f846eb837584f6427ac1e7d0a6745458277e3c2c3ffd16960a6747ff1224d0fd4879447b321ea11f6e9cf604ef818043a684cda9110488f56f40692e370c3ff80fb48f2647a7273d85bd01d348c5304014533a3ff81516053e02a0921bc0fb48f2647a721ec5390e1e1b0e9a10e8d08cc047606f3acfcc1ba40ac6470d87d39155633f6104f42cf8d1d0a6647ffb045516ec053402bb21126096431fc90c82e9a68f417221956863e1a35819710c1509be14cc85c847ffa12883e2e1f6d1762a7ced0d040d9646cba35fc1b140da7067f01a000b080d2a069b835cc1aee0dc6241922b295c7e0b7205d33210968d6d1e614cc85c84655a3ffd0ca08652431f02ee80bbc065c6137a16c414dc0534056bb049cf78c172119568fff6412819410ca4863e063f81971174c85b1030501778569412010b908cab47ff03ffd68d6065145dd82fcd68e685ea033302cd9541441028f3c11f58f411797097c84e4d630899528f3c47b3520d05c84655a3ffd8fec47f80f8b87db45d8a9f3b6315a1a081b2c8d8a067f034a88ff6b46b05dd8316c8f9a2e9a0ca0863e063fc7ef853331fa87ffc1b790dc28cfe0685036581a5e11f53e770a664655a3ffd0cb8c7df4250029bc23ea8d2a434b233f80d040d9606db01b881b3f1f26080085c84f8b87db45d8a9f3b6315a2e990d040d9745dd017780d1c0d86034002c791aee0dc664bb065c45e9017a816e71efe1ffe8b5e23e2ac84c2e24172119568650432922f4c0c7d037609008fff45c5a2cd91b2c8d974587833f80d00202d469908e76103c120114cc8cab47ffa1b391b3e8cfe0341036581b6c0dbf05c5a16e816e60488432e2292c18b644c10ca12a481483439e834b234bd0d040d0a06cf8b4cd878a86e168d70ffe059911c808f1687ea639681e510c0276c60b929284602d84d08533b1d7913a40a8b23c0c785880c14d887ff11cb41e4cade88cd304004200a299914ce8ffe07ffa263c13be09da03ce2128815fc346d04390b95842ec9d5102272205910fe0444020a01058156c476003ed27d393a6843a34413a379d11d604c24fc10fff45af41ce8533217210b928fff63952263c39ec1a4b16f40d1403f80899f425102bf868da1f17172b07db48e768b5e2315a2e3d1b2c8d97467f01a001afc06c209cb0c8bc174c85e805dba2f38156c2b1a0800840147ff053600fb49d340cdf821c83aa208164fa72105099fc1a595660bca214cc8fff425143bc853323ff81ffeade8025102bf868da43a10cff8f26a0e8881687ffa2d2e38cc299909d80a6647ffa1289a1b4100509028a6742e4a3ff839ec1a4b022411b505bd046e103f501f691e4c9c870b7ea74d0860a1f4e455b02e9c158c8aab0413a23ac0984099f44cf22a2c0a7c05410b7c90e8d1bce86f446f5237480dd40dd706ef01c281c360e3b037f038680854b3f604b7a11180af004f402330247d0b4089fb42c82e728533b1b7513be07948d1d46da43ca21804a6c4299d8d0e8a7e22a79a028ed82232d92c429991ffe898f23260128814ce8fff6346a27481516054121678a11815fc04804240a32ad0cac8ffe07ffb1a380fb4b33521d1a5be40de88dea43750375c1c34071c038491a4508cc1ef8442b869a50cfc8cff4340a33f80d0006820345035281b2c068906a3836fc134e04f144dd821c809a2044e4d54822290934065c44970171919b6091f42d7033295ce48c735b330ffe8cb533350439317a880c16f087ff119a0859e2846234301f690b03152a14cc8ffe0b7c87c2433fe04ec199a9196909028a67432b2119868709ef845270149810ae1a6946652247d0cfc8cff44390336c125c0cfe03400513d0d922dea2030539a14ce8fff4547029f80a841f2d057f029991ffc464d03ed213b0666a465307a72d8f934d2867e467f0359c1aed194a08cccc4a14cc89ea21a7a78510a5904028a9e4eb2080285c9432b23ff80c540c5603f523edd3a680ab602c081585155608274475816891c76871e46e901ba81bce0def27850a674527031cc4fdcad788c5a04d044cfa3cf908ed18568c509eca15f516861ffe8b5e645934505d9b06e84d21a374811d6047406f38455c47fc3ffd1696063005af0a8683eda065045c7a36591b2e8cfe0340459c8d21a7ac8533a28c814563c5a14cc89720295093984cb47db559c43ffd16970e8a104e845804759e328533234fc1ace0db604cb214f1148e09ee22c98c9f8200a120508d21e3242320232c123e88274497020f8238468090b023f8e3ea5040042402299910be04300218839f90e78844e4291012b0aa4c29998bc4078a42890f2a8533228980a201ea609008a664655a3ffd0b5205aa074b01d981df607c607dd01f840fc88f1f4f3901e910f5c867a02e3236590d988cfe0341019fa21f429991ffe875e077701ed00f84b43b433d069a52a0299330cfd0ee603cf316c03c4c3c2c896ac5b00f290581061906809111c6f360f248601382d0a66427606f421ddd0b347e9434fd0d40ae89467f01a001abe06de03570141938fa0c9a13e50a6647ffb1669169c04ec8b2f06de06e343b087ff02bfc87763eaa1ffe8b4b22c74570850309968655a31f888aa197214ccc58b19570a664291012b22c0ca419530c86ce46cfa295c19fc06820371036fc5d00197214cc993e1b26269a510b4067e4342266753c8a8cfe0685029581b6c06d10cdb2a41927b4232c597c29990b90852202560d93134d2885a033f21a051a0c8684467f01a081a0e0d0a068d034fc1a940d5b06b38351c1b7e0d5a036890bfd13cc2906045fad1f0132c886f05d3212e8d0d4299d2030b4480f96a150a167d0b3c8a8e90186c4b1a4b216784060b844d1b4d34c2c187d201e2a61679018a1668eab8533a3ff88a08453503f501d440ed80784229687b18533b14848a4a44b5216683aac0ee00f674515811d886068dd206f38299d89108a7e11fd41006284a359d19fcba0a08028a6742e4a25581cee075803bb228ac08ec0a17470da1c391ba406ea06f3837bcd1ec299d17fe065461ada39790a7cb4d225f21018385b0a664291012b08200a52e5af10a664655a14a40a680cdf2267a18b01956c4ef464d018b85d04865c467f036fd1a7e0db6034101a041b3e1a695fbd04014533a172589c4895603bb21e217d020a2b02852386d1ba40e5e194f0a6747ff113500fd4075103b601f300fcc07b147eb228ac3f0a8dd206f3c4b4a25a90b341d560770225c0f6782e4312d917a644c00643236cd0db48cfe03400356c1aae0d9e04f30baf05d3512e47ffca4190d9c86d0467f0341c1ab60d5a26550b5f8955448d14cf067e34d34486893542cd0fd942e44533a2a385674873447352375c1bb60dd606f9b5208200217211ffe8d6e0360836580dc42eca45c5a33490b34058c458da20bc177e05680aa30b3202e42321d1b6686da467f01a001a7e0cff06cf1121517b61a69132f0a2b023b07e151ba40de71730a4bdc47f5120a23bc191188c099b71b670fff43672367919fc0680069f836d80db4065242d2111603225119d19fc0d5606d98279888e0c46888b105c847ffa2e990c88895e02d2027c95dee194a095865161ffe8d3f06ad836d80ca485a4222c01721174c864444af01b6913e4868006ab89e682e422f6c0958265a888036fe14cc8a674545029ec145e0a2b077521dd909d80cab42c09110919360c7e03200326888184410882f4436220ea1a080d021a6988410db646dd233f81a0e067e0351069a533bc120114cc8fff4665818b8148e43ec434101a581ad40dc7029e3040414ac0ee742442d23518640b66154e237480c12ac420d420d9f148326778533232ad1ad40dbf032e2295e080432ad19360c7e0320032688818426b5c21065c46dfa1a080d0269a614cc85c84523910010d0406a106af0367c174c895e1a3e214084cb4120114cc85c847ffa1a581a8e0d6a06e3814f182020a5602808134409108b66154e2b448182c04ac0d1540f786cf81b70520c327e0f10be81877343e502c0c3dd85332299d1ffe8678033d01e2117fe051a86b70a664533b0f0d150c0a8a05470fa0519f610074513039991ba4070c16e990f1c5a1aad364316027e81dd4863008568efa885690cf077d4367e1c14428e13d429991ffe8adf21dd2325c144c2d0d457f0d1b61d0c1e2117fe259986b705c84655a31fc0c7c91321ffe8b5e062dc38e85332172119568fff5a2c8190018fc0ba6432e216c4148ed1fa1ffc43730ea116f984f50b5e87310a664276069a5888c7db45a4c9f3b4328a365922b6d1ae1ffe8b8f46cb21b3119fc0682036701b70520cc8b24d6c9d921956c380032e23ffd0c7c0b7305c5a36590d988cfe034101b380db829060ca306de46dfa33f80d040db606cf90de1520cad860b908d9f18fe2d33851310dc853350b34755413b0089c868a468ba1a3119fc0682068381b380dbc06dc1699a3668520c344d0ca3040154b20a60083aa05644563a267d0aa89b66192e05810200a29990b928fff425110b35104c040c02eb10ce219f4120114cc8cab4d34a1a050d040696035d036fc09108aca05230a8290870199d460b880a4d9acb5855f9653621ffe857e207342d7825142cda19b04b7a166c100514cc85c947ffa2528095004a904ab01ce81cee0eae03ac01de00ef40efe03c101e1809440bff05332299d862089d2029f0277c13b6431243b923b9d143c42fe4295069a5333abf5002910eea8c008d2843bb509d8215a2ecb472f21cc91ba40ddb06f701bda13d42a9815fe4fb614ce84ee8601070a070d8279c50bc4ea04cfd0b5053350810533429991ffeae7b05c7af9f40a78852429dd265d444b0225c0cfc8cff4340a33f80d000682034c036580d38069606dfc1e38533211700a2223da17b430aa14ce851a216b10b4514fc05420851ab81c3e5a0df346ed839a87094a8d684f3079214ce8a8b85a341120291012b0fbb4e1d9709487214b7b911a8200a299d0b928cfb2124a15200a980a9a054d83a2c1d1c0761077983da80f6c0f8f03e401f281f2c07ce07cf0206817564269213da274815160a8704ef0277c13b604f0078da1e6183cc9a69442b819f90d02947405ff82b1919fc068209a9838991c4e8e2a434501a601a940d5b06b381a581a8e0dd2037501bb01ccc0ddf038c039681bd60731047fa7bed08b02b60214003e2d81cac20f03e222c1834e01fd54307063c9a518d2040f58adaa208a07a282c0c26e8e9c04818533214e814ed04fe14ce8a7e02a10428d5c0e0df34f232ecb8f428fff8533a2ffc0a3500be22b834fe17ae185215f40bff0240a299d0cac8fff42e0014680ac0c02f4713a38a9151609de027801ba80dd80ddf038c01c801bd60731057f07bed0f8888ff55b007f5515b48cd60495016505b74195984868cc6066383a7c17fede5e09028a67432b22ffc840085a802d602d6c1d2e0e9a076701da00efc0f7307c701f781f8c0fc7048b81468840c421c0533308881f4cb46d2113a13b2112d088d34d2079042c0c203a0f642058200a1725160c27981e03a9cddf584299d13a40a8b04ef0277c13b604f003c82fe5534d2b46d07d322c18b3f412011ffe8872057f0113928c0888602e08b86c2444160587041605792413b20f34299d146706a6275a1c020b92865660e5a18a40cc40754076f016060f94299d13be04d04fdfc00c972b0b9eda3dc299d0a3437073df70afe1d8f19304cbb08e722af0fff457f0d2c86434ae5609a9c1e584d3bf95a071889f9793321282402299919568fff49a99075c171685ba05b9812210cb8845a68fb048060e98fff83802680174b416c03f20aab60800882a8367346d4cbb0fff45c7a7c948c94120514ce865658b2a28d8147c0a3f029003a180e880ebe03b003bbc1ed607ba03de01f0082ce99bf12cc9066c0f1889df02c0c1a9820b0ad386cb2365d1b348cfe03400341c1a540d320346412c82e4b03bc4e6e414a42682397d0e6299be037501bb00dfc0e2a200622f382b24160414cc8a6760be22a2c13b60f2e4d34a19f919fe868146832e3f44d6e0cfe034001a081a0e0f56432a2359c0d600dbf06ad028780a540972063d04d4c820004f214150a66539b8b5f81ee4b8fd07ab2216834d28a1e20b803dbd61c0d1b662d8a7981fca0c37c189487a06072a1824112e661a14cc8a67428d0e3f41eac89d720af8fe5606dc299914ce8fff44ef105300f188a1e02c089cdc5afc0f7260a883dbd15fd05424f307efe823e14d8586f8b9ed793c66f80b0240684d00271182c0b682825609af94c0147583a0b045073fc37480dd4072907339f5a8533229ac0a7013534cce8b8200dc2938881f50fff42d30b9ec4cba411f07ffa2d780b4c0b8f573d8b959935c1201089c9d5104438fa80deac100109008449021c021b809109bd542100937853323ffd19e40cf30535814e014ec2e085c4d14d74800b16c973f0fff85332275814cc8cab4291104010958410104fb2295c09a2065c43332a338200a23fd11fc88cb79db0dbf81f1199d34d317d814cd0a6642882b0982402ac68091088862e3532d90801322b176f13535d8b0cab47ff035281ab606d40f83a27c90ccc18320e0087024703237481bae06ec0390839580e62a94e34d28681550c2ebe87ffa2d782744086e05c7aac6da44c19715c822e9a1ffc409b457d1035481a285810fcd0ffe0c0d03ca90c023f5a1ffc40cb02c081fa80f0807e081930ffe02c087cc85332299d1ffc40a94545015180b02075103b601ef81fac8f26559d239990e688dd206eb81c001bac0e4616cb8bb3409a0899f43ce23d394f58052203d8a14a80a1c199d5deb0ffe204f302950b021efa14ce8ffe02c081d440ed80f264519b87687ff016047eb44be59204299d1ffc407903c401f401f940eab079523f591f0c0fd203b801fb00c0209df0bff901e84ca805c9603f21c851ba40dfb0380038980e5204d0462522f2e00644a751ba40e661a2b97429b118a678533a3ff83034405a03f501d440ed8078403df01f300fc007e60793228cc64488a8e0ff3ab3a8200a1c001c4c26a042682267d0ac88ac74392220ec08524c5e09a0899f425a2eba8200a299d0b928cfb201e212a009520ef2077f83c181e1c05d603b92277c1466099b4380a1c091c0c86ea06eb81bb00e500e560398831295fa806564308233586554100514ce85c9601221530153407b603e403e581f3c0f1b44ef828cc0cac8560471321c511c548dd206eb81bb01ccc0e560398a6cf8533a17250cacc00846070303c1d3e0ed602ea01e490c4289df051981ca50e548e5646e901ba81bae06e8037f01c080e2804d04200a2b1d0ac8a6dd56d30a6742e4a19597fca8629031501d501dbc0baa065d81e5113be0a3315bf239791cbe87304398a37480dd40dd7037601ba00dfc0728072b038181c540c4a426821841158e8564536e815504b7c12054b323fd11ff022479fcfc299d7fb489df03c603acc0f20e1da1ffebfd75fea0f6f87ffa9b611f4ca176457f0c38172b4299d0b9286565fdf23a680ed0065e03c82277c780ea73716c509e6018948c1b1fd5a37480e422d834e230a6742e4a19597f3e3fa443b0032f80f1889df1e03a9cdc5afc279806252306c0c2c0bb74390a37480e000e26039603978158e9efb536e863c8533a9b61151609df0759b0518240a299d091c0e7a44efa6d88e0885098e088a17932a09f383eac9f6a131efe2e1c4c8e2a46e901bb00e4207315bf10e5646ebb4979c79b8e78200a17251ffc04781c1c0fa087e9e8956073b81d601de40eff03c223ba90f10be81053322ffc7cde8a1e03bb2299d71fa8a7a029f28dd87ffa2bf81dee8a67432b2fd750a7c05411fb28f9180a14be5343232b29832b2386d0e1c8dd2037501c301cbc0e677c670a67432b2ba503df68654431b0191819948e6a46ed837cc7ca68a5f7c9f04665ab70a6742e4a19591ffc3e9f5fa0a2ecc0cc2066203aa03b780fd48cfb05ffb8859c39a299d19f605811f888120514cc865645ff8f9bd143c3f181f988fcb5147c0a3f72230481432b216b016b4fac67e568e9f6cad04014240a299d7e403f1c44330219c0e7c874144ed8297978fc299d0eb88eb644edbadf8533ab56153cc09db1e57040142e4a1530153407b603e403e59f64412050cac89bb1f83a28f8147e0a6645ff8f9bd143ce4460b9286565f8021760198c0e9f05ffb65685ff810050902beda1f6721040123c081b073fae2a014cc8a675f37a28780e82bee24545814f820508e5e46e901c681c763ee742332a5e85858192008ec05a2455d1f7a82e4a9d504ea4908e031221858176e8bca618704014240a299914ce88ae048d81d717cec8a7e1f37a287871fa3aee080285c95f5ca1530153407c803d1229990cacbe6f450f015810f588e264715237480dd80e660398819517c6232aa09028a66432b2e1d90b580b5a1f37a28787d4c3d7a0c2c0c4a460d82edd0e428dd2071302b1d0ac8855c27230648023b0a97c2d0c299d151632d721472e4209110a6747ff01f401f940eab03d4a3f591f0c0fd203b801fb07d1a8a8b7d2305b017173e8329cd0a674547086e0851c160414cebe844547029f80a8410a34f9684061698c6809708e40623008299e14ce8ffe03c2233ec3c44120119568fff57278a84c171c867154c904014240a1044082408ab022b0e2a047dc100514ce85c95c39af7b9095004a90255025581cee0758077903bfc1e0c0f0e077521e21145e0cfb05ff8f8ed14fc054205458428d5c0e0df346edbdf48240a299d123e85267c8b0a6744738f9191c368dd206f38387c1cbc3e0711f708e70a130481448fa231c09f8870c470d237480dd40e66072f9a708533af7cc7c0a3e2344ed83b9d78be3e307bf709fa432a218d8c95c120114cc892e1ef801dd90a5409721c8da149009108d2a467f034fdc6f4120514cc86565f06237481bdc0e66048fa24b87be007765f0803329691a0cdb0773a56b478be052a72370a674527018d85c0e7bee14ce8de7070f8397811fe8a8f44fb8caa8240af7ed127408fe46f3a1bd91ba40ddb073301cc8d3841205123e8dee46f9a37481bb60e5e07351a708533a231c0a4cb43e11ce1c9b11fd04014533a17257acc854c054d02a6c1d1c0ec603db01f201f2c0f9e040d02eac0fa087a2428d033ec17fe06565ee3885d80f888b0602b0238991c548dd20376038c81ccc0731032a232a90c6c0cca4675019d0579c10010900848142e421a291a2c8d17467f01a000d04067e0343034a81a8c0d5606af81b380dbc0d3206a581a8449f684f209a98f6305c10b2610fc7a688d17ac0bd305e9017a812b408165ec6812210920086f02c08b5b00ac08f8b4713238a944b40dd203760249d1bdc0deb022c0428c123e88fb4473811a40a0c1eb2553c1202090084814533232ad0cac85210292029280910865c44970336c7ae48e5e472fa37480dd40dee073301bf81c34091f4665212d8118e063613fd065646552d2040c6c0f8b46652e6b81ccc87c446e902c181c4c15820900848145332299d78ae0fca075581ea51f0c0fd203b801fb0145e3d22433c01518151c34480803a39990e688e6a46e90375c1bb60de706eb037cc7a4a868a468b2345d0d188cfe034001a081a0e067e0695035180d9c0d4b0350893ed1ad63d32029e214900910892e048fa231c47fc100108028a6642e4214d064c20ba64d11a2568102c883e0413a232847fc85d81f5c8b066c4b3c5c1e3c8f3b078fe84804533232ad0d14ae08467f014840a7005240525034a80dbc065c42442336c125c3d0902c08bffd430a39ae1f5d04014240a299d0cac8a7e02c08bffd5a622d281cd70247d1f5c88c713cd21ca50e548e5646e901ba81bae0e6606fb01c601bd40cca423e2183856cc08eb104f0a664294814d1e7442c194b241001090085c85e4181e79796a868a468b2345d19fc06800341019f80d0c0d2a06a301b381a9606a1127dac98409a20ba653ef02f580bd40816441f0aa7d09202eed43048160408028481507d83129104e8729472b223281ba40dd706f701c101bd410a3048fa134808f8849c5e3f04004200a120109028a6742e4285d81f5c8b0610dc0a590430a8526048fa24b8790e886a021b021bc09108d2a434b234b919fc06820683834fc1a94068106cf893ed0d4808165930820f8174ca0234413a17a012ae08ca02aa0953c083cb16b4cf286ee844d221fc33b08c3253250a664296014a878f6217607d722c184370bc520800bc770b910a67454594e68345234591a2e8cfe034001a080cfc0686068f035180d9c0d4b0350893ed64c238e505d3213290bd4095a040b2110410968b3208e30a664535814e1c93440611c8c8dd7037c0428dc23c299d0cac851a067d8ed110cc80e9a03b403ef81f8e0f4a45ff8ed780fb08a665e23229addadc120114cc8a6742e4a32ad1ffebbe7433f233fd0d028d064342233f80d0006820683834280d140698069f835281ace069c035401ac00d2c0dbf06ad01b4442ec0fa645830f014333a85240525012210cb885bc1e0301e694a08b8de44430955c0970089a449bac8891ebc84d6023481770139686111e03a2a2c0a7c2a3a464782edd0e428dd2215327980c493b4514cf0a664533a14d0768c848045332299d4a08852c052d0e394091093b71c65a21bc645285e80493a18244fd80458062522a2c0b9288ff535b8379d19548dd20637a95b85332ef6c77c0079a5def214d00a58ea1a14ce89db76bb0a665c8da1491d3b4299914ce868a468b2345d0d188cfe034001a081a0e06860695035181a9e06ce036f034c81a960dc60350893ed1b343b9f45458276c0f34bbb317042e9ed0a480a4a06f3a37ad735c0dd2037603e990e420e2a0583349282002120114cc85c8429a0c9840a580a5a1c7282e99091093b7026522f480bd4086f04ad0249d102c845876ff040045332172176e28534193082e9934468bd605e982f480bd4225a04ad02059107c05810200a32ad1ffea7370413a232876fe079a42688e67c1f4c8afe043906aa454c6171a14cc8cab452d011040cb889ca4425a26ac08d20cd2423f218b00decb2da3df70a6642e4ab8210a480a4a1cd707d181f4c8b0613cc0189118948611030b0306c405a8bb7463d04bd4390c11996b9485d873563e9a14cc8a6747ffa14e026a6ae5f4cce893980dbc8dbe46dfa2be815fc0cfe034001a081f4c8d4a0354093ed71f8079a44edb99f8200a120514cc8a6747ffae7ed103c08660433812381d3e0754073fa2ffc71503a521d90229ac0a701353572fa2e1c49cc06de46df236fd15f40cfe034001a0861388d4a0354093ed13b638fc0e7d3ab41d8d885d80e908b064ea7040042402299914ce85c84655a1a291a2c8d174346233f80d000682068381a181a540d3706a30353c1aac0d5f036701b781b960d1b06990352c1b8c06a1127da35ac75ba053c4292029280910865c4fa30eb8574f688861c712955c14fc0937425c012e812e604c903a0a11a45474a05d440b231e81774043616b18672839f216044ea4908e33b104004240229990b908534193082e9934468bd605e9017a812b408165d6501344553eaeed4304816053a94120114cc8cab47ffa14b014b404410244219711394886f05b3026ac124e8cd24230a18b00b141efb56ab016045d281d220800848045332299d0b908cab47ffa2a2c13b6073e5d3da14d00a580a5a1d4321a291a2c8d17467f01a000d0406860695035180d9c06de06990352c0d4224fb42442197171ca3261043782d9809948ba64493a25680bd40458040b223ed088204691097040042402e9f11a7e86a0467f01a001a540d4b160684889c88250485332e46d0a480a4a1d370e9c919fc0d3f1c9aa5048200212011a540d4f731904004240217210d148d16468ba33f80d00068206950353c3e8c0d0b0350893ed0910b8e24443012e812e604c9158ba8175102c846902ef010d86c3220ce09008a664533a32ad1ffe867e467fa1a051a0c8684467f01a000d040d07068501a281a7e0d4a06b381a700d5006b0034b036fc1ab406d110bb04d4c0e908b061d0b866750a480a4a0244219710b780cdb1d1481cf913b69d4e14cea5045c6f222184aae04b8049ba22690e828469026b09d4d1396853e03088a8e9191e27ec564304804533232ad0cac8529029a0e7f40e7ca5044296029686d60205d4244219710bd03229466589fb00c120621501e07f851994a7c4575d8e668533a276d78fc12050cacb8c8451f028fc0ec00f7a03e082ffc2ff80f7245332299d733c0f2e44ed8e6a8738685340535812010b908cab47ffae6dd0d148d16468ba1a3119fc068003410341c1a540d46036401b781a9624fb46cd0c98440ba8bd305e90896873560f6f457f021c85e38ae3e42e325fc0168e048203388b7a853323ffd737639ba429c0b97d170e0afa4eed39b90cfd39b6467f01a2842ece6be14cc8d2a1cd1ab8210a480a4a1cd70e6ac7b7c3ffd16bc0afe5c930b06733f0d3f4350a33f80d04067e06950345c42ec2eec47b7a2be84f306762080084804533226ec72528538029a0149014943987469fa1a8519fc0682033f034a81a9e0d1702442221811348436026b17938240232ad1ffea5045cb2219f919fe86815518a33f80d000682057d02bf871bc869c034b036fc1ede84b804b9012210cb88f564443016f0126e84690284a386d0e1c8dd20375038980e44d24a0800848042e42e4fd0d148d16467f01a001a540d3706a7835581abe06ce0fa30342c0910b8e252ab82218097004ba04b9813241eac8937502ea205908d205de021b020cd0a128458070da37481bce11fa080084805c9aa33f81a540d4f02442e389110c097371cf040042e42352871bc84ba04b98132440ba881645dd010d84036226a14ccb91c453584d4d49cc199d036f236f94a7a8cfe0340035280d50e3f272260a66429e29398333a0d675282233f81a9ee3be14cc852a1c7e8f568200212010b90b8ff040b2110412e6089a4265221bc12b609aa0244281751a568bd20340205a84ad010d96b141921b9c410010b90b8e2425d025cc0992205d440b22ee93e0c11b849bc100156102912420304004533214f171c4ae0814d6a25cc137c0816421b089a825d013784fc881760800b1b3426521104a52ce3690994844104adb2228200229990b908d3f06b3894110994853c44ad825680a48205d440b22f4902cc2218273434fc4f8a205d4a090bff1bcb8e3111dbce2160802848145332299d1ffeb8764455811580eb8b8a8047da150815162d760765ae2bd14d60538172fa2e1c15f4c2721ffe85811c50a9d4915fc108e13cd076486f3a1bd91ba40ddb0390839980e649a9214ceb89c03b229d4d1516c31214ce8fff50bb2d2c810e40b5e034521a315e388cfe068382d1c1a540d9a16fa07b742fe005c6447daa8a06c420a8b0cec0eb68200a12050b928656431481ea13df68e5e4399237481bb606e806f701bd82146e0f214ceb2304545ae4b8533a3ff80fd4075103b601e100f7c07cc03f001f981e9c8fd6428c0e15d080284814533a2a3856748e66439a239a91ba40dd706ed8379c1bac0df3707938541725ae11dc254299d14fc054205458428d3e5a2e0706f9ae1283c8c9a920b928bf702ff0bb78200a12050e428e464392237481bae0ddb06f381be01bb408fe447fa231c11944a7e14cc8a6742e4a32ad1ffc09ea028801488095837fc45f7093ed099886820350293991b7e0680053581ab8700607ea03a881db00f0807be03e601f800fcc0fd6428d02fdc0bfc0bb74390a39190e488dd206eb8376c1bce06f806ed0428c25f208ff5a9001f6908b007b144fb2295c0c64197270028bff0f110bff03e803f281d560f866c2504814533a19591ffc37da45ab816b016b40b5b074d01da01dfe07c807df01f811f8e0916032f03f2919f6051a18ba8da8c0b020fff42240df7515fc0fa658770db2d7c9cd9f86db831171f4d0a6747ff0dec50e880760077901ed81ef407be43e083e1919f6051a18ba8da8c0b0237c0139b8b5f81ee4b6ba4350a1a081a2e21761bdc0f6f8533a2a2c13b60f2e4c350ddb90c5826b73df7273716bf09e601ee499d80797261a9b664299d1ffc379c03f501d440ed8078403e601f981fac851a1bcf8c8911ffc0afa1b3f0db7015fe3eaa14ce8a8e14232b3a82e4ade590bb00bb2074f81605b2b4100514ce85c95b9b8dc51095204aa04ab03c380f108cfb028d0c5d46d460581020023ffd6e9a8afe077badda85d280caa43160ddb930d40ee74cec21ca51ba40e0f1704a80790a52087f0c2c2b820313a889a44bb2e2896bc265140d041f826e9f0a67432b214f80a8209db0773a61a86d980776477d2dd510c581efb472f2397d1ba406ea070d839980e6c050a56d0192b96bc265cd328a0682025d013316d60817614ceb2bd5b3f0db701deeb74544ed8da40773cba505fb88caa468b2345d5c10862c034001a080d5c06a116bc2d869b0a4d2816eec100514ce85c942a602a681f3c07d0467d814680b020a67432b2c5d46d460560471321c511c548dd206eb81bb01ccc0e560398832a96e30079844ed831290c488cd63477186a1b6601eb169463e2e0b020a6742e4a19596e068629031501d501dbc07ec467d8146854ba8e5e46e9037b821469ade080284814533a3ffd6dc688ab022b022bc0918048903b8233ec0a3431751b518da0915fc07645b7322a2c13b608fb475b2379d30d40dd21b6601c8425a83b2e617c26081b658ecb8533adb511d568cfb028d0c5d46d46db6e6964d8da14cea6d844ed81cf930d436cc0cb6874a9b422db3c6da01e2a2991368314cf0a67454582a1ca734daadb5d412016d748d3f435021a8549cc8cfe034001a081a540d37036f034c80d982ada0244221bdb0c4100109949f8202662817518cc36b04341035784d2ab5e214cc8d470353035a864c214f214cc8cab469fa9399328a8cfe052d018c8d0e4299914d61353527301b791b7e86e04fc10133119fc06820683881751a940d5b035601a903d4ea69213cd2dd24345234591a2eae08467f01a000d040d4606a581a8464c2d2625cbeda0a19f6b562089036461b260d959b36c29990a4404ac195eac5d45ef4868a468b2345d5c108cfe034001a081aac06ae035087e09b2dc299d6cc4876443b82c57d19f6051a0f9aac2f913b62a311d6d0a675b128d9681f5c851a16ac22a2d828c7aad02ec29990a4404ac18bab15f8533a17250cac8c0e060783b581fa48cfb028d0d910310c12b058aca01a03410345c0d2cbbb269640adf6c6d0729472b237481bae0dee08519fe487ffa169016961b894437010e03d8829066c2f3628053321488095821764f7ca21c83436ae084270014b0284c150e0afc973e8655a3ffd0b62d2e214ce8a8a054707f9c803c21c82b0257e614cc852202560d851530c85000995045811f708bb692b1bd056a5a649d942c29990a444ca617dc0bfa02fd02ffc0b9286565ad9a312c0c52062a062b03b78197607ec594983edd0b0235ce0533ad7d10a8810a34bcb837bd0dd4071e1ae803d995c2099276b710a6747ffad7581eccae105794a1a850b480682068b8d6e11c4c8e2747152692d1ba406ea0376015001bdc0e3b06fb01c701bd635da1a5987d68200a2a983c761e2d165f0a6745158605d1bce8dd2071d811d8156c168a09028a6747ffa17000dd08dd20713038dc1c7e1d34451583d995c2086a143410345c6b708abf058302cad165e892a16df0fff591501f5915fc1e6c656504014240ad6a511560456076b040610e428dd206f39e3282e4a19596aa28c0e060783f3c1fa4b29307d9ad5d80b020a675ab80428c6b2a86e846e901ca43a688a8a188f0a6742c08d5f40f60ae104350a1a081a2e35800d1ba2a280a800c474395239590dd40dd706fb01c50698221760fa90deb4376038a9abd4299d1456179707ffacaf515fc322a0fa90a664533a32ad13b60f37529eb4d98533a37b91ba40de703948d59115160a8704ed8605c1e6e986a0f610a675aafa2a38188e8afa657b0a675aad81ec11456605e14ce8fff57082bca50b4816f945450311d15f432b1659b05c84655a40610e428722472321c911ba406ea06eb8376c1bce06fa06fd81c181c4c072906ff81c201c66071e039701be01c140e2e039a037686a508626062703f5d193e90a31a90036d91b7487b2467f0341c0cfc06a24cef34da0533ad41c2146352007b3ad47513b6967a09028a6745159f5c87b3a269c09a4186a16d1a1e790a520c321704a66282634100514ce9a37455b028ac0ac285540413a23ac0b4485a045bd8c9687ffaca4c214634e01a80a2bf995ec1f45160c04014533ad3d1183e1f9d555da30c8149e09a6026e2cb6cbcdc299909a405220256093ed0998868212732345c0d2c06a606b5036fc156c05291948815851e668554061919948240a299d150e09db047f27d6d8b141619a69414880958186a12822b6c914b41f73328b0a67485184be50a800a2b195ea2be869820acb032b23ffd15fc0ab61a2fa158519740c96354d0b060200a2a983c7625890ac30a8761970a6745ff814688994197114cc85220f7cad2390bb42bf9958c1001090086de46dfa1b8519fc0682068501a280d020d2f044f24e88113eb2a10911192e0cad0cfe1afd050a4f84065482e4a4fb53cb20e264312237480c2ca56e3f0481760e2853625f964fb614cc8fff45232ab782e4a1591158e8aa7286d0a5a5c1106564707839996d242c1cb7ec100109008fff4fa0012210b8c84400c988d968533a18e00a3032aa0c14334a1496249e18be27ca4cba85da0ca08bbb0ca30fff45c72365919fc7fb64aa0194a0b9086ce1745346f82108ab386bf01610833c3ffd15fcb9ee0b908cab431f031fc0cb88c5a174d040142c082ad834241f9d4619345a832b233293fc2681e0d22ae871a4d09a665bb05c855cf8cab8713268009bec299910b604ec0995343c14cd1018158f05c942fe02ff85dbc32ad1ffe8b8f495d0b8e85fd344685fd01880186e0c3b02fd203a8803a39990e688dd206eb81c001c8c9eca09d8ccd614cc8f1742762a0799f9874d1a1a42bf8666a7be2080284814533a195925f216f9047fa5cc8215a0de7437a237a91ba406ea06eb81c281c360e3b06fb038680e38071019faa29fc680a340b06652339c19cc3408459fa23ac08e804760413a247d09e804fc44fda20d80b20b9320cac8cd303350598832b2339c19cc2d1a080285c9432b22aa815560bb74413a23ac67ec04f404fda31cc0b240cca467385a083252b2099f78b69d9e9474d025f208ff517e3391998b2100514ce8b06097c874d02df208ff4bcb842b420300de7437a237a9158c8dd203750375c1556070a071d837d81c34071c039b01c40104e8a8f4475b3a08200a120514ce85c9432b23ff80fcc3375497c874d02df208ff4bcb842b41bce86f446f5237480dd40dd70385038ec1bec0e1a038e01cd80e200a8f59c50ce44674088eb023a011d8104e891f427a09b9c09f889fb4563220d812d60c73172622edd1994859002f8833b859fc12050cacb3800665231cc55f009fe45a321278123e8b6b0a54216085c98ad99666d040142e4a2ae815760bb74413a18e8bb1c17250cac8aa619be8ce081994ad9e4a81b3808639816d02cc4195919dc0ceb168d04014240a23ac08e80827448fa2da810f6b93214ce85c9497c874d02df208ff4bcb842b427268de7437a237a91bd69c8746e901ba81bae06ec04c781c581c640e3b06fb01bf81c340736037901c401c9c0a8f59948cd3d154c0561455d030190c740bc713fd04014240a17250cac8acb055b0158515540aab05dba209d0be005f1047582bd9340e05a2449d833290b240b1f048fab9d113fcae4c44db2e728db00ccb134d2867e573da33f82f0c068a0d41844e8f78a5e183506c5da0802848142e4a114508a0893b048fa10f010f408274475821380ac28aaa05dba12d80be209fe42c905a2897c874d02f2e101827270a67453f02518128e10a34f96837b91bde86f846f9a37480dd40dd706ed8379c0e180e26039481c781cde0e160735011f90b92865647ff023ac08ec2d1a427a09b9c09f889fb44b5831cc65d48c0e060781f990b02311e0b92865645dba33290c9232e2055d02dec59fc17251676059e0677a17c0563426e909b8883612dd0ddb0e65089e55111e8186f721be11be68dd206eb8376c0e520e4642ef0a674545179e853323ffd1a7e86a04350ab73419fc06800341093991b1c06cc05230291c16ce1f460b8d048045332148849f684ac03410133135d48d17034b0b6d52734ca4cf7c4100109008a66469fa1a855b9a0cfe0341093990cfc0d2a068b829180910889f444f2110010dc205a575a37ba09008a665608214d00a480488444302269086cc846579a2bc758850fff45a5a4e382402299919568a5a02960197109108ccb1914a1824fb943ffd1694b93a0b9084cc44cba2579595c17210c60045c0328223d90c8006410348a1a4940d08cfe0340017781afc06c20fde858e82c009e690e528dd20390a7ba8437b1fb82002365d0d9893d40f7581a000d042ea8068d8349972c41721177c27e4571184ca8f3a8aa7015ae882e117d1f7f0911040142e4ac8dc09a0899f49670c9211ba406e806ff0b65c4f58082744c7220ec17d62b1a14ce8de7071b838fc11fe894704a305bd568d41198646e27b24374237591ba40dd706f381be1918c1c011c0c8dd20376037b81bd610a311ff2e0014cf05c8454f82eec2c647da9127c130894242a98d02429990a48086f1776ac87429e42ad861802b1e14cc868a06b38808d5ef8226a09c0226a0c7c19723c324fb61ffe8afe172b089e8655a19490ca28c5b38f10c5b5635250c1fff0400440b225cd8d9c3ffd0afcbb0a0b908cab433f21a050d088cfe0341034281b6c0dbf03688a4180ca48651462f0316d5bd431785d3429991ffe845a55710400424022999631631ae0f758810c6388081642208c7201134886f18eca14d0149404d618ee812211a548d2b467f01a000d2206a8023d2211c4e3c11a827b8047a49bf2b1785332c74d0a58046a029e2ae7823d4120114cc8fff4244234a919fc0d67029e22968276e0b7a1717068a468ba33f80d047b9a09008a6647ffa10d8116e08f64348a1a491a4c8cfe034001a081a540d32068b82269110caae6099489c744d5013505c10226a09008a664655a3ffd0cfc8cff4340a33f80d000682034501a441b2c0db6035401a581b7e08f656a5011681716848845af82c580a580886032e21941333a889a4337013584e5c3ffd42ec8afe5cad0fff42bf011105418227a154c0ab6186905608533a2a28200e8e66439a237481bae0dd64cb708720d3a85604089c9b894da4868a976e2c56833f23419333a8cfe0683834fc1ab6202346ad1eab98b404019082218910c30bae2158e8564455d93918d012299d150ec3061e668f5b4c350f478533ac4cd14360a8705450c5344b32314813cd29e6114cc8fff43b501dc10cf42ef4176d0bdfd7e94299d0a34314814c00c2ed3cd4120514ce865642d602d6c0fbc0fc603c823f295f34868a468ba33f80d040a2b051781b380d420f5e47a52a4197084120514ce865647ffac36116ae05ac05ad02d6c0ed007de07e301978197e0790588ba19e00a8c0a8e067d83f2962348b4b03ec22ad98744bbd05db42f7f609d0a6647ffac3b862180fca433d0bbd05db42f7f1827a1a097ef4299914ce8fff464b8c3d113b6079a56e92b97c156c068a468b21a315e382a62067f01a001a0e0f5e4695036381b340a1e15e02ef985332be155f348a6b029c014e970443ffd156c30e007e522d2c0fb08aa602b02389d0dd40718038e039683cfa15b229b08e264715237480dd80721039885bc1388c299d615cb0b9185f22a2c6182c32e1c4c8e27438a237480dd40dd7039094cc8200a120529cc88ab022b0c2e9206823ee5be823ee156c30c00ac114d8471326800a6949e695300298b13cc26818d17c100509028a6745470401d1ccc8dd206f387f9d1156045611f70a6647ffac26d0cf0067a0535814e00a7430a3584e2c240533c299d61388a8b184eab97d0edcc1461faeb97e4d189e9e5de82eda17bf8c13d0d040a67583e0c2006102308f578aa276d836c299d60b4089e444fa21fc10d4308417e2a2a3819ee0cfa5ffb0a6745458151983acbf2453341da80edc0eb357ef07708533a33ec60e4876a03b70bdd91516053e02a08276d8344299d60a28a7e02a102a2d0c2c1721195686040605018197774c1811d668eb657ef0b7490ee0af1c182a8ecb98288c16860b6afde16e9079e96e90789978e0bffd5fbc2f131e3d19de0dd10aa6055b0bb6029a415824d6c51ba156e2bda0d2cb8561ffeb02d468ba1a310d040d0706cd02e390b70304117f023f295fbc1e420cacb03306652b4a01ccc8e67439a237480dd40dd70380038981c660e4626d50481432b22d6c122e1cd544dd967e844f2227d10fe086a17fea1959602e0cca5694039990e688dd206eb837ec0e000e26072301341250893a913d809ec9780c10050902865645ab816b016b6300246e901c001c5e128442b722b690c340554057bab7481c66879a4375025f9058c38c815ee8c325f010fca178987dc832b2bfdd5fbe8a6647e52bf183c8410050902865657f4237480dd00e3207330401d0b580b5b03ec215e93fc6855c25d70481432b238bc5fc08b5705ad81f61154c2b6a0cac9fe719950a6645132e22844f221fc5ba40ee74cec27bc900f4299d1464266e0e00ae920e05040142e4abf150a980a9a03e4015811c4cae920e290f2747eba2898fd2c2899799412055eec2fb2448f03a9c5300279a574a01ca50e548e5646e901ba81bae0e320390839980e3007025eeb04814533a19595efa8b5702d602d6816b60fc6048b0be485f3e079057cd2345d0d042e2207e5214697c2c299d14642654177f0be50113cadd2043f81e6918642f2533b12f1c0b4507d885332172514362f8545130287c0a24079047af23d293eac265413e716f387e52bc914f302f1c0cec0b7483cd436d95c301b724f309e6a135c14f25dda12220800889e444fa11096e741db97aa4100509028a6753cc210c810cc043417ae03aad5ec2074a578e0bd8d1464128449da216e05d50bbb21cf4af5a5e6505c94553015813ca08ab721090a67428d26ca85332286c144c05100755a9a9073fc1005090288ab04578246c4f34ae940394a1ca91cac8dd203750375c0e420e66038e037a81ffeaf2b0759abcc45e6c8aa6152d81659165e877042d7018b033a2b4ce14ce8ecb551a01dc1520c938e14cc8a1b0513014400ee0a7530eb90a674519172995a3ae1094832bac978e2f238f6f2ec289f60af792bb87d8844f221fc5e3e2dd21e5d0c32027427bc831243ffd0d14868c467f0341c1b347e9e0b022d31085194e68bcb89ad8a434bbf85300279a4394a1ca91caca7ce06e901ba81bae0721037f01c08250884d053d804d6412de85540ac51fbf4394a39591ba40dd7332d0b8f57670b8e835721a006dbcb6b16e941b391b3e8cfe0341036580d2caf3a5dca3cda2948299a0900889f498aa1001113c889f42202dce85332a8c45ba4868a468b233f80d00203546a594a483410345c44f434fd5c301a860cac87214391239191ba406ea06eb839ac1cde07345c1713135c6704d052af099f884e865687ffa2e3d171c8b5f02d82b1a834b01b301b7eb93e1ffe8b8f45c722dd975cc1a052010a946177c27ca1ba4392a09822ede16ee4ede0cac87214723237481bae0729039a040a462543ffd0d228d26467f01a080dbc06cc09a99fa787ffa34a91a5e8cfe0685036580dc21353171d04804348a1a4919fc06800695035f80d84048845852a56838024e14381439790e608dd206eb839981cacaf060cac8e3b0733068f0665417a85d3434fd0d428cfe0341034a80dbc06cc543d0c5f03172cce87ffa16c573ec2dd83394305c0c5c334a0cfc8681467f01a081b2c069606dfaa1e8533a14a0a5441bc01bee529a09028a67432b229e814fc0530052f83329123e860e56cd040042e421298129c04e41dcd0e16070f1ce9853323ffd19e40cf30535814e00a74b89e3f721fad102d068a4346233f81a0e0d2a036f2d46821f1e4f95208fff823d2b85047b4233824b4b7d16f6c149053343ffd0d14868c467f0341c3e8c0d9a0b8d043a3429060a03188cd2863f9f59824023ffd0d14868c5704233f81a0e0d2a06cd01221126c171a09008fff434521a315c108cfe0683834a81b340488449b0b8e8417081697042744844fa4e8810dc7a8e09bc13460b90a9060f482b4cd0ca2899742f12b2a8533221dc0a48249e19fc0682069501b315e7410010900a584128d848882e421331132ea67744af2dca96d02ddb8263030c84e74b7645334299d1cbc873046e90375c1bdc07103e4d2df416fea15096f6cb7b514ce8a7e0851a7cb4b8741725195486544637908586f3a1bd91ba40ddb0390839980e64454e220008fe44758446822a2454e0e428e464392237481bae0ddb06f381be01bb4691249cc199d4cef0648023b0a1686652322d5e141a290d188cfe068381b781ad6613a13ac299a0800889f444f21104086c205a14cc8a57052b2dc68342225dc1a1406d1174d048047ffa34fd0d428cfe0341034a80d900d17036601221113c889f42490b6450b8c844216f5086f044f224cc24441001333a24e602662265d095c9f6e14cc99a21fff0a66450f0144079f418e008cc2af8194f24e719950a66429109399278416d018d68bae09028a674299014c0f42416f02e3469d0119e1662080285c944cfa134112fe097e26ab04004240219f81a549d260b9285e405e519ab92e4018914c7c8dd20713015911556b47a176e873145f381bb01c0c267e0802a5c312bca1c851ba40e264b1906ac06af193f8200a1205115c160b0eb90481432b22d5c16b40f4a431c2a398200a17250a980a9a03d1215810c700e2a4b1c8caa84df89b291f304ca855b053615a8a8e27455721ba8389418e01954960709fd0a67428d26d896a9236691a0e068c5a970fff56a702bf8324aa87a1a548cfe034507c24ceec120111ec847a422d132886cd2a1e832b215811c4c87144715237481bae06ec0733039580e620c4a431227bed185e41c21ffe8afe5a4d1c100a150d9f036e2d2486f721be11be68dd206eb8376c0e520e4607351f5a86eb27bbc99047db43e2e29060ca514ec27270a6647ff0271d5a26272a08028ac74a4321570801410052162120634962b1e080285c942a602a682b14296830a4299914940c1719a508ff517e04fc877ba7c1859548a6647ffa128859ca2cca0240229990b908cab47ffab38434d2867e467fa1a050d088cfe034001a081a140d6706cb036d80d640dbf0368819490ca28ba6463d819000cb8a2904667833380a788936171729064368a34280d0869a6599405c8423c069a510b4067e4340a1a1119fc06820685034680d300db606df81b440ca48651565b8ba682e4232ad0d9c06de56f51a694655a3ffd0cfc8681467f01a081ace06c606cb036d81b7e06524328a316818bc065c554d833785c5c1721195684ba063d82f5c2662a05946678316c0c5c0cce043781184493c100109008a664533a3ffd591689d204ed83b9d09442c5655e38af350d04290645f78345c0d2c06a60368a82901a14068416082149009108886044d226b8086c27db09950a6644eb0b1590d04069606a381a981ad411f515e38b1fc579ab10a14ce8bee148322fbc0da2a0a4068501a1058da2c5a45470428d1bdc8df346e90376c0e520e6a5783040042402299914ce8a2f051583ba90eec85220256061a80a7884ca42688295812ec09af4244221cc40b4b0981dce8c3216232c5486cf8a41927dc299d578e2c4245f70a41933b08d9f4394a1a081ba4069607078af9114f4273a14ce8a7f0803a79784e74120114cc85c84655a93ed484a2a7a127808a6c0d04223506b3035a81b1e0dbf05d32ae540d9c8d9e429e233f80d000db612a1819490cb8a290449b252c95e6a2fb8520c86ce46cfa1b410da28cfe03410341c1a14068a06a50356c0d8c069606df835680d0811f5160821485604c1001530caac3443782269088204e051610a6755faa33e8200e8e6646e901c301c4c072c15ff0681877d429990b0c0c7604fd03ba90a4404ac0318061a8c9fc299914ceabe446e901c301c3e0729039602a3d1894852914c321488572a8eea42c307c884fd4120109028a664533a37b81ccc2bc143952395d0dd406ec070d01c44151e852914c3214900a4404884775224b8206213f2541a3ffe49f68682034b047d4578e2b0b4a0905f8104e2ad1823e2283c4fdc1c602b6430bcf7ec9d7032b429991ffe8a4a029202d9d01cc1721195685ca063d819714a1686de46dfa1b8519fc0682068501a440d027bba245e311e0b908cab469521a591a5e8cfe0341034281b6c0d9f0370819450ca4862e56f714a71ad50de746f5237481bae072107330395856bc7d6a14cc8cab4525014900cb88b6755990dbb55c62342834a49611293c14c0151e8526048fa239c562c847c44652b5c8240a299d151e8a164293103d8533a33ec0c00329a18be065c463d8ba685332287c0a240f66499b07a8847710608240229991b6c86dc467f01a081a540d6a08fa90ba841d896f8717aad4838c4100510f605b6024b220e8f27c31fc328c1205092810fa0b928bf6569104014240a39190e488dd706ed81be01bb408274223091f86e901ba80e54072107330401c0b928c474625217c017f62ede19568d3f4351233f81a0e06de06dd019490ca28c7e03200197118b4829214ceaaff0cad05c84655a19490ca28c5f0317031f80c8091320d04367e0b908cab430201819587c12e85d342f6c5d3437b91be68dd206ed81c301cd409fa431b0cca956806218262050c87ffa170016dc043e15bd1b991b2d04804655aac487ffcac542404239d55d434a81a6e093709110b7302dd12e283948c4787a5a67545466a1cb0999242554f50a5a09a305220a79048047ffa2e2d0b740b730244256b411740873124f067c067b0cca82c30827055e8228b504a22408533a2a3d13f6850809e904804533217211ffe8522127da12b00d0404cc434b034e81ad406cc06df834fd0d40a4e6556d033f80d000488436701ab80b600ba6555a8b8b824023ffd09300933049b0aab45c5c1844186409cb1cf72a944a5b05c9432b2306c0c1c797209008fff43672367d19fc068206cb01a5854282e2e09008a6643672367d19fc068206b381a5885d47f8501d42dfc49f412210a4805b0124f0c1b18950a664655a29181176053c44fb219c40c644cc609008a664655a3ffd0b8405b005af8675c244429991956865c45b3a295c148c14f209108933024c084b89cb8a668240229991956865c45b3a337c124c14f209008a664655a3ffd1a7e86a04350a1a8919fc068003410341c0dbc0d8e06b501b301b7406524328a31680cb88cde066f82e2d0a78892616cf04804533232ad1ffe8d3f4350a1a8941488cfe03410341c446286c806b5036e8195c0652528d0333c199c053c45c5a24d85bd419c432e4192008ec0b464f5b0654823b08fb8533a14686534a8c8533c22dc11ec858e48ac869287ffa16c008b42c6e1954a7380ca90fff433f21a0519fc068206cb036fc171eaa17171d0fff43672367d19fc068206cb036fc171e8b8e4240232ad1ffe8b7302dd1322897a9f96865522cb91cbe86ea0e390a67428d115382561f07828d29918240219f90d028cfe034101a280d2c089f498b089e8394a39591ba40dd7073301cc08a9c1201113e889e4435a7dc8240232ad1ffe93533e1b0d9f4f8ba1a08d0ac1201195691f91fff05bc09110fff49a982e3d1ffe935309938b8e8fd80b8f834526768fe443ffd087005b215ad048045332299d1956890f051b028dc0a380a3a051d83a1c0ebc0ebf077701ed01ee60f7607bb83df81efe0906032c01968520e856614f2a286c144c051003e123cfd19f60580135b26b28533a172152f8a98603e1233ec531a8a8704ed81e5953a0867e467fa33f80d000d3f06a501aa04fc8205d45eb27ed853323ffd533aa9ad029e22e1c170c29c053ef225681a96868003500132912e428260f550400440b225cc088209c746a7a33f81a340d6e036081b60526e202342a8812b018ce047813f7a22f858f410010b908d67435a235a919fc068003410353c1a9606a113ef09f90102ca05d44b9a7ed82002a658102ca7de421b0352d208e227e12e60441044f267404e3c7e24394c95684ea8062453f7137585830966452fe8e6652a7a3748191c4bd214cc8fff433d0a4190a7899330d9d1e341c4d275408a9a60010824299914ce85c854908a4b40f848cfb12cc82c18529a2962433f21a1119fc0d0a069f8359c0da20997429e22e990974079644eda92e86ed240313e04299952b2295a1272a1b3919fc0d67525f0721176f293214cd04004533a276c0f2ca4fb434101a980d5227de040b225cc0882271e14ce85c847ff03ffd0b942938549ba33f81a9e06d6149aa276c0f2c857e127da256c0c28068204e5a1a98089426be5240a4d61a7e0d4a4fc90a6644ad813310d42868206b5014f14d189cae14cc8fff433d014f11ace8d6a467f01a080d9c06a1036e0a414f4842c19488c100114ce89db03cb293ed4a088682069fa345c0d4c0cfe044f29f780cfc0441102d0a67548501f0919f6051a136c29ad8b78429991ffe867a4a7d28e81edd178e0b9105c85042217883294299914ce85c847ffa19e80a788d67435a235a9145e0a2b067f01a000d040f3f43d5219f80d9c06ae035087a9c2b5c99de14cc8fff429e279b85c7c299914ce8fff457f0a32d14360a1e051301ea90f848cfb504d04814533a192008ec0654472f21cc10e648dd206eb8376c1bdc0710037b0428c11f68a8f44639fd78533a3ffd166428915460a33ec151407c245a585e783dc4a2e542ec8d16468ba1a000d040d4b0350a7e49457885d90800868a468b233f80d00067e06a589f7840b4299914ce85c847ffa85d90d148d174346233f80d040d0706a78357c0d9c06a106b582e990a7884bc033d0265d0f848bd205e9813901414079643d52276c0a2ca1ea14ce85c854250a0f550e621764345233f81a9e0d5f036702e9917de0bd605e902f4c0f8484e40505096640f2c87aa44ed819200ca88e5e4398237481bae07214e7b040042e423ffd177c0bba05dd817e00bbc07c252cc8a16850ba089f4437020590cfc8d06467f0341c0d8206c009cb27f1868b21a001a9680a214cea176468b2345d0d000682035701a843d4e04ca479fa12e012ec097303d52a01c3cb4299d15140a8e0803a39990e688e6a46e90375c1bb60de706eb037ccd1bca09042ec8a664533a17211ffe868a468ba1a3119fc0682068381b380d420d6b05d32265d0a788977033d01ea90f8485160324068b032a4100114cc8a6747ffaa010500c081650bb234591a2e868c434001a081a0e06ae0350835ac3d4e0997429e23cfd0970097604b9819e80f54879643e1214580c90843a12be086e35d50a6642e423ffd0cfc8d06467f0341c1a7e0d67036081b000998853c49cb01788178c067a03e1296644fde8b5e0b19196f0f7119e233910bd209c905c94394a1ca91ba406ea03908392c4f882ede0b90895b026622ee826c437481bbc10aa12b40436135f088709110973102d186c253b0480433f21a0519fc0682034881a593e4c100111ec847a445b93778394a39591ba40dd70390a7b3847b211e911ae045a0911095b09950aa7060d831bd3d5410d826d41ba11bac8dd206eb81ca40e684dd64ca8129d46e90399826ea8e5646eb81c082508a55e09a104014553825a84db2158a080298060b9305dc05e7a255d011c299d4eeca7a213d02146876fc299d0a343aaa4f3ca5990f850a6753c8a3c3d14669cee0c48a5601895040142e4a1ca51cac8dd206eb81ba13bf4299d0a3417ff4517828ac1fae07e803d4a3d9d49cc199d09a9a99dd0dbc86e0467f0341c1a9406a44d250721038a01591158e8aa702aa02edd0abc209e4e560eab03ee21f081d540f8603b803b7c1fae07e809a9a1b790dc28cfe068501a281b2c0d2f4ec71a4b2e11065653a083eb9437010a30ff389d680c48902a18950729472b237481bae0721038a1742936b065693a4031290e528e564900037481bae1f9d073301cc135247ee840b442381836060e0ff08624844fa10d810de7a8e1ffe8b5e057f07d005c5439981cac43560f000f0a12731e80938505c982e4a1ba11bb4a0fb46e90376c0e520e5e0392018911954a7080ca9048142e4a19594db08a36028f028f8147e0e8603a203af80ec00eef03de01f00197c13534cce836f91b7e8680034101ac00d58270713628172519548654535d21c511bae0e560312231290be47b5e080285c94390a1c890e488dd203750376c0e00070c071301cb01cbc070e06ed01591158e8caa432a2179818f4063c44f5013c84dba078c537203d594dce08274214810a0284c1005107608ca09f904004200a282912ec0abb040b21050413c1005250884d044b3810a4413c19594d9487214723237481bae0729072f01cd00c488c4a46552195119ac41e20b92a6a046e9039984d7e87304398a375c0dd80e5607151268865521951213c26ba4cc5862482e4a15914d322b1e4d561006080287214723249e4929410054d408dd206f703998214626a44398a1cc9242086ec06ed838a80dec480a0b928656465529a5c32a417251c4c0e5e02b222b1d1954865442f3017d05dbc31bc0c6c436613ec8976022f081682e4212b030d42023426882ee8f83c299d1ffc268503b601f801fac851a3079268147b583e384be03e7e4cfa8a3607b9897c03e14299d4ce487bc03ef01fa10a3497be080089974266225d8095c205a14cea66b422903af81d9c0edf428d196f9309a993c1d560eaa07c303f280ee00f0f07eb86674385aa65e0d348f2a85190a6782002215930a410050e000e2604cfa1591158e8429270106e846ed237481bb60724253b0656531d23a5c1d34076803bf03f180cbc25c80cce818911894a599131f237484c421a690f2106e803908432927f84e4e4c62885e039c01d484b901353436f233f81a94971614ce86564cf0a1d100ec00eef03e0032f8333a25c8028d0989034d21e320c488c4a52f2010050b92870007130393c09a0899f4a3a82b1d17960be7021484040308410b040b4100509028a6752faa22ac115e091a048d812240ee0851a032b23ffd0b80255a03122312933908e5e472fa37480dd40721073301c700e4013750ce602cb90cd82dbe4bc48ea703e003f184bce3f5e4b32255a0312267211cbc873146e901bb00e42958614ce851a0c8f981b86e901c852bcc120526a686de4370233f81a0e068a06a501a904b9a848e048f03aad4b32255a0312267211cbc8dd203908399881fc10010900a5be442f810c044d41ca51ba406e84b870c4a4304a5478394a39591ba40dd70390a5858533a96554b74851a1f950a6752cc83e181e1e0a2f051585ffd0f528f6752ce896a51ba4072109c9a969c0e28978a189504014713259889c9a38990e288dd206eb839981cac06244812061a83cf483ed0c1204ac0c351e8e828d0a6782b222b1d15567fde4af025884390a1c911ba40ddb071303768080285644563a2aac1576209e4af80f8612c12583838a1393846b847a89be93938374237591ba40dd7039481cd081fc95e51cac8dd732eb25640c490fca4cbd018914ac884014390a1c911ba40ddb06f3838981cbc0dda065521591158e8aab05950209d085011fa219487314376038a8a3b4183818367f86080285c944b3812d09a0442382e2892003f3b05c844b9061a8099484f205df0282917a62e9a0b928e66439a237481bae0729072304210625410010900885f021889b38533232ad0d680db711ff053c92988f1782e421b791b7e8cfe0341034fc1b3e24fb44cba13311cf684ba29db07420a80a93ed0d0435aa12b613320b908cab47ffa333818b481ae0800848046db236ed19fc0d0a033f034a80d280488447b211e911644dde0b908cab469fa1a8919fc0d07036701b781b74065c43292194518b40c7f174d057e3f930cab432e21b7919fc06d806db018d03294133112b6040042e421331132e895a025d025cd27441a040d420d9f02662256d272c172119568c16033302e990c80327e080085c842662265d12b4095b04bb825d8412e2e9a0c30273a30a8299a0b90a098174d04004240229990b908cab47ff03ffd134e209c1134092b91296094e073981d5810141e80423c034fd0d4086a14351233f80d0006820683834781a540d37036f0352c1b540d6a0366036e80ca28652462d819710c7c0c7e066f8337808e4053c45c5a2e390a480b5e024421830126e844a136504004240229990b908fff52112102408a4090a073903ab81d7c0761076703b4c1db6040404838909448b22480467f01a200d6206ce036f0372c174ca23a02662265d17b6097705ed012e80ca286dc43410345c1ad4053c5148226b80ce48b760445089a85332299d0b908cab47ffa34fc1ace0db602662265d0a78865143292255c095804b802908292818f40bdb031603add174ca24f45178367d16bc06820763a36fc0cb88c7e066f03ae9171c8476057d01205468e299e0b908cab42948912119fc0d3f06db0265d0ca2865245ed8337c18b60ba6432e2367d0d0436fe14ce85c84655a3ffd0d6206ce05d3288e83f040997475ba12e012ee04ba075d214b90eb4851403388276c17168b8e45af02be81d8e847606190840d1ba40de7121388615151c23fa14ce854211fd05c846cb281f8366410010b908cab47ffa8a6d0a900549054b83a280e8c076203bd03dac1f1c07c907cd8201810160b9b115fa18b018b6063003d0a8e58479423e551fe82e2d1b2c86cc467f01a080dbc06dc032e2337c328c120119568671032e21b791b7c86e1467f01a001a14068a069f81b041b6c0d3e06978265d163486514244228180922097b4271089a8533232ad1ffea3d305c5a8f680ca28cde032e256b432681b7a14cc8db6436e233f80d041f4646b5156a8240229991b2c8d9b467f034281a5406b60ab5048882402299919568fff424108e7447488cfe034f0353c0dbc1f46032e22e2d1b2e86cc46cda1a000d040d0a068d81b081a4c06a1036e01ad8163484cc44cba19450a7888be4337031f809a8047a44bda24bc4e5c3ffd1a3406c106cb02c69171693dc117d04804533232ad1ffe8936052d8627c5c5c299914ce8cab47ffa16c016bc0b1607c3a8d9c0cb893b7436f236f9125c0cfe034001a281a7e0d6706db01a701a7c04cc44cba194512ae04b8051788ddd140c052c12f70a6647ffa14f10a4209ae11b82170844fc120514cea01d44b90281c1e5e893744ed821fd09ac120109028a664533a32ad1ffea2ea0328a31e819bc0cdf031f019b818fc0f57428a08d0809108d2a467f034fc1ace0d9602662265d0a788b8e44ab812e00a420afa023b084350a7c0a7e053f8297d180c299914ce8fff449708c80132e8d3f4350a1a8919fc06820683834781a6e0d6a03660349c0a788b8e447b0148415f40472023b024dd110c0f2f44ed82978421aa18544c30401d22ae7c7a097023130266234fd0d448cfe0683834781a6e069e06e58349c45e025ee09028a664533a3ffd12ae22fb467f0359c1b2c053c45c72148415f404761086a14f814fc0a7f10dc0247d118e09fe447da5e3470d429991a3c0d37034f0372c12f6a2ec029e235a90d040d26047b011c8458e89be126f04d4406b060e19b504804533236d90db88dba46dda33f80d040d070685034781a540d37034f035581abe0dcb0fd08345c1ad406a2034a0122109e404cc44cba23d814b6053c426a026b8458e8c7e0505a24bc44d432ad12f6a2c3433720359012819c908e409c6126f04804533232ad1ffe865246db236dd0db88dba46dda33f80d0006820683834281a5406de068d81b081a2e0d6a035101a500b1884cc42d802d7c09580488432e282a114b6047a429e224bc135c226a0800848042e428a2d44740997511aa2f6c10be0430112f06518533232ad0cb8852e0525053c8200212010b908cab505202e99099889974367236791b3e84ac067f01a000d04069106db034f80d500dbf0328a1949449e8c5b058b0197111ec0cdf0337031f841e8843002188201c139625ee0b9085d102e901d481db40b9a1052081a0099884ac41e906dc4341205b82a8813d82c74120114cc8fff42d802d7c3f4204884998a296d016c401d0824124445f4172119568fff4328a194918bc0c5b05d321b391b3e8cfe0341036581b7e12b9171705c844d3888a10b980b9a111aa1a8944628d07062d836e832941721132ea09845ed9f388655a34fd0d448cfe068381b781b74065c463d86518533a172119568ffe107a22e78180e060406050302c0c0c0e9e03b501e080f7807ca03ef03f2d1f9c0cb307a5a28bc42c88cfe033f01a201a540d5606af81ac41b0e0db30279085d04406a18302c00fa782002100514cea18307d3a873c102c883e10f3a2a18200e8e66439a237481bae070c071301cb01bac0e460413a23282030055402b12802d3e441ff613fd04804240a299d434c21b810e5214a443b004884248021bc123e889a42988110479b4120114ce8482101a83cd914bc0f5f44bb0236c28242568086c04cc44d92551c3504120514cea1854290814983dfc04804244221bc1366889a46a5a1a000d4006b406cb8265d423286da1bdc922f43590400424023ffd091085b0043782e3d1134857e0423088a837c237cd1bae0ddb0723039a90824100114cc8a6747ffa345d0d188682068381a840db80d6b06cd01331132e8651432922568102c884a0423825cc12ec0f3647afa191114bc21854290814f10a5c85ba05c5a2c3859bc7cb4203085fa1ffe8b5e043902bf83dda85da424690a346f7237cd1ba40ddb0394839a89bac3ffd15fc4e9e14cc8a6744ed83cd9406a85240437826cd1a968680068b01a800d68089a44cba138829e4100109008a664533a1a281a7e0d4a06b3836d8099889974328a194912ae095a025c031e80c582113040b233fd0d0286800341034f80d50069610a12276c1e6ca12a429a014904228272e090084814533284a90a42052404d7012211134892e043f822181e6c8c320f468247d118e09fe4386238691ba406ea037401bd0d364120114cc853c44d9a281810de10b912f70a674f9682a3d20300e1f4388a37480dd80e66072b937582402299909c4053c4292022182444299d12e60976079b23d7d14bc04760fcb214311ba4070e46f381ba81ba60def34d9101826eb070407079e20824023ffd171685ba0244221bc44d41ba11bb48dd206ed81ca40e481018189504004240229990b908cab47ffa82900998899744ad0833119fc0d6706cb036d83f4a0651432922e9918b60d9e46cfa1b450d000682068501a700d2c0dbf034201971102c8cdf066f0211c108c053c45c5a24dc124c1222080085c84655a19f81b0e06c8036702059174c884a042381898189c0c4f065907e9516740db7436e21a000d040d1b06b781b080d9820a85058055186e98827824023ffd16bc0b8f45c5a805115f6048216f50fff42c6216390b6022fa0b908d3f4351233f81a0e06ce06dd07e945d34317812b606524feb04cc904404008368a20591a141a120b90a06f467f019f81a541ee44693a1a511a0e0d0a0351036ed03c41331132e895a025e081682e423dd81efc150146b3a35a919fc0682036701a840db80ba650360997862f019491b6c8dbb467f034280cfc0d2a405d05c846db07dc117b6194617168ba64fbb8d9682e42813119fc069106db07e94174c8d9f4368a1a081a14813a0b908ffe3d610d17113506a8139504804533233fd0d028680034101aa00d2c04884443014b027341a580d087b920b90867e069501b383dc88ba6434a27e951a1436ee0d9086c9467f01a000d220cff06959ee482c0030bc310c7e782e4c7d185c5c80d8192c2cfe11de168209008a6646950353c0910852c044309cb834a1ee48655a1b781b9606720cb90a5a0cb904804655a28ec26c41001404417221ffc7ad20a940a9703da01f18833c30c84e7c2269110c25ee137c26ca0cfc8684467f034281a7e06d13fe70db646dba33f80d000d7e068d81b083f7a08be163705c9473321cd11ba40dd70717838fc1c94072907230311917cc0bb744b582f3d15e4048142b622b6d12567fc60ab8209e0b92896b3fd51e703d010a6642761e90832b23ffd0b800cd716dd0d7e06c3816102ce42edd156e158a33bc37ba0e688dd7090292478902925b8a3aa40d047fc17250cac8c2f030b1e5c8240232ad1ffe890f048301960fe8c297c48fc4568351410050b92854c054d8adb8a80a1ad10d6c86800685036381b360b67171f089e47ffa1a290d188cfe0683834a81b34133e171d1cf609a10c1f05830c4a82e4232ad189e2c2a10d61222080088f64fda820b844dc120111ec847a4459024bc24443ffd1a2e06cc260b04004240223d908f49f7502111e8785c7a7e845c741721195686260627065087ffa16c016be7d1a176e87214723237481bae0729039a0401c623c299d0e140e1b0286228690a28279e11ae12220b9087ca03e70ba682e42312c1f9c2e9a1ba4070407078134827441c281c3609e70a150a6644eb012b0d11c29991ffe8a4602d9010e8493c37f81c36098b0a190cfe0d9d09e609f108f64f4b047a8317065c832b2401ccf2429991a7e09d6132f0fff46db27d3436e432ad1ffe8b5e05c7a36590d988cfe034101b780db806514329231ec18b6197211fc9747207b1007207f0fff45b902abc59b41c850e488dd206ed97d682e4a1959181c0c0f188d1c8739d10cfe034101b30171e8b8e42d9016c409008cab47ffa34a80dbc47de382e1ba20900889f444f210e0093412221ffe8b8f49750b8e8328a19f919fc36da1ffe867e4340a33f80d04068a06cb01a589834299d0e428e4646e90375c1c3e06f808518a8f85652365919fc35ce0b92865642f20335863b439991cd48dd206ed8379c1be610a311f704804655a3ffd0d9c8d9f467f01a081b2c069606df82e3d171c85b202d891f7857f0fff8f5a8e1b8f560a6682760a668240212051ffe85ae02d9012580910892e123f0b7b19df0872330d0a67428d0caa84391b3584391b89857f0e8f87ffa2bf83e943ffd15fc1e3a385e1ca63dac5e461bac99c0200f0d2f3dc90d1648248ad686cb21b3119fc0682033f034a81a4c04004240223d908f4845a045b9e9284439e638390a39191ba40dd7072f01cd0d38417905dbc100109008d9646cd233f81a0e067e069501a30113e889e4437010e0110e0442024423bb80f68205a0800848043672367d0da28cfe0341034280d14069603420227909108440102d0e3b46e90e5e869f8369834460bf209990ba645f921b3919fc369a0a44136212bc1ea74265214004f34172112bc09f245dd84cc8200212011956865c4cce81b790dc28816467f034280d140d2f0e44089e820021201116c08b3040b211a82444172136b4133209a213621bde8df2437501bb00e100e0b2107089b4248846282d88cd2848fa13d0119c27ee0884205a080085c842531e6a82e4a2cad0b2c85e402330c77832b219b019ac2cae14cc862e05238cd28533213b078fc299909d81dc61b368d0a0d6d089e42211a0e820021721129604ca0ee3056c456da2da821f41108cf9c30c80b00311a15b68dd21c5f070843750e67866522edd30041cd20b928729472b237481bae0721038a02edd1574158233ce2b6e0b002b7a080284814455811580ec88ecb4f19240d0a3ac376c7354120114cc9986443786ecd08921a694a130667514ac1222090288cb0f19211d0123e887b05b5049686e901c849c3c299d08fc854411f50a6745159974847b8209d1576168a08028b060f108535d0ac88ac743922155015764c5e3c3e299e09a4273a1c4c9a4b46e902a28d01c299d1464692e1c4c8dd2039083998200e4e1e14cc85660de8078390a241be13beb0a6742e4a3ff80f4c07a807a721e881dd407a0073f81d701e8e8f2b43c523d2813be0a32030084be42f2e1cf60ed824a1109a0896a3a2f0ffe0eb5210503b481def4e6a87e08533a3ff83bc0075103b601e100f7c07cc079321e71146409da0e7b0267d12fe73a209028a6742e4a19593a5c1d5244ef828c83b788a3e029001d101de407b607bd01f041ee48f2e4ee0a25f81576128443802381d1ba40ddb070781c841c5609ce4d098ac68200a209d0dd08dd2071314d88ea3810050b929db54254039dc38ee707e3b641a02474f9c1683aa0692ca6c4100525f212ce3a6b04814713238a91ba406ec06f7037ac123e846411f504014240a299d0b9286564ea58721d0c020bfa02fd01e301e36079203ca01dc834748789473d03acc176e87214391239190e488dd203750375c1bb60de70713039ac1bf4071e039701be00e680dda08518401c104e92f9447582aec0a800a2b047d21190123e888b087503258199485a2459382c980b220561430f0cda82002759c37aa673e3a9c862e02402299919568fff4439014883aa2868a4346233f81a0e0d2a036f035ac1b34065c429e219c414b6427e0f18723e0800889f441f844e8200273b5107e75221ffc07e043008790856f9d168200a12050b92854c054d03a381f168ac64713238a91ba406ec06f7037ac214608ff447f211908524209d0dd08dd646e90375c1bce06f8278504014533a172508220412076b03b781d968eb3475b228c82e528de7437a237ad1ba406ea037601c8434508e06055504a1112fe2ede09008a664655a3ffd10e40522022721a291a2c868c4d11233f80d000d070258034a81a8c0d73036f0352c1ade0d7706b58134415941aa902a9014f115a6865c42d90296c2444299d0e008e0649a7237480dd809470374037b8e7541721390085ca39990deb346f09e70a130a6742e4a3ff80fd4075103b601e100f7c07cc03f001f981e4c87da451902ad825f21a4b25930e2b46ed8e078240a19590b580b5b03cd2160418640ab60ba714d8853323ffd39321cb5043901488274e868a468b233f80d000d5606b98346c0d5c0d6f06bb827981594055204f9a2b4d0b6422fe14cc8fff422101560113c868a468b21a3119fc06800683835181af606de06a5835bc1aee0dc606cd0134410e405220a7e026cd0b8c8ace15d505094e080de7853323ffd0a4413a7468b2619d0d0005b1060b837186694299d1e36079203ca01dc80f1289db3405044009110ffe03a881db00f7c07e0079322ff8e15c718919fc068a274f0a664655a14d0148e0a0e463f065c823a01005090285c94a6c238991c548e2b46e901bb01bb60dee06f58381c2146091f4942223fd0952046407c594e68240217211ffe8d2a069b835581ae60d7b036701b78174c9c4c4221011001594048842d9010e0113e8d164340035dce1bc17211ffe889e468b2345d0d18868003410341c1a3606ae06bb837180db80d6b06cd0701c15941c3542d9010e015a68bbf15ad04804244222fc381e09e6025804fa86e90e0f82c085e5c25f251da14ce85c947ff01fa80f0807cc03f303c990fb48a3202fe04be45dbc299d146404d049a723819128e06ec06f588fe86e907008533a3ecd0f248a320bcb94d883802374870dc299919568fff452b0236c0a788937452391f68240232ad1ffe9bf2064fa6fe409108b7702e3216c40cb8866e063f02798de54299919568fff42d9029180b8c939b23d305c847ffa2ef8177405de0de60120114cc8fff4244222fc16ee04fa44fb227990a6808db126f0a6747ff0312c0f0c07c003e703f181f9e0fd34793a277c0c02680a080088164217219f919fc343a14cc898f05131b5e8cfd101882d9010e056bc100109008a6647ffa1221117e0b7704f9a15d90a6804242f410400424021721108c04400244234a90d2c8cfe0341034fc1b3e5e32080085c84dcc02279373c0816433f233fd0d088cfe0340034281a340d3f06ad836d81a7c06d1045f8688c37242e9a09009a5b4220034fd09108cfe1a55068a468ba33f80d041a5743509ae882e42172812bc05f8062f8265909f48c9f4281097b820021721113e868a468b2345d19fc06800341019f81ae606ce06bb836c80d4206dc056506d7136e00ba645f78265d0978081642571b6e82e421780cc3c10010b908cab47ffa257c08300ba645f78265d17b60c9f431a219980b622b5e0800886e36311b560d739b5982e426ba934466ad210e41b3507751b4885332172119568626031403d3d33a6087202910688813e493a746ada64c0d34c6d110f4488720d739b358200a299d1ffc1ae7043906cd40f4c07a807a721e801cfe075c07a3a3cad1e946c9e09008a664291012b0344413a742272215c34d28cff4ccea1a001266068911150581055b030c813b61a02480c21c850e4899fa46e90376c111c0e2606ed04e002b0c10e035f41b12422102059339a683a080084804655a3ffd2a1c1426044f212210d148b77067f017190cfc0d3706bd81b78159e05b1040b22bad15d4865c4212019c0bd0412010b908fff442b869a508920cff4a87050980d00048846b901af816ee05c64567951a844fa649c266417e02664100109008a6642e4232ad1ffe88720d4185438284c044e4345234591a2e868c467f01a000d040d07033f034781a8c0d7b036701b781a160d1b06a581a841ad61a69026886aa40cb88b7602e3216c809108a5b0cd3214f10a4404600d59a27fc08e484240423815d9132e861202fc0ba6820021721353a8f3e43090236c174c881642a80256c419c2999182e0a4a1367040143a401d900fa28aab0413a23ac11f48b260b450a664655a3ffd3506150e022721a291a2c8cfe0340035181af606de06e58352c09a2065c45bb02bad0b8c8ace080f026cd1e7c8534063f06728200212012ab0299a08008480445383ac91d6e84ac34cd0a664d3a81e391e8c998c1eb5178634e30401441d020ec4ff41110d344195919548654431b10868533a28bc2e526912283c10022f6a5f5209581e860800848045332229808a8075a475ba3ae92f3485220cdc04f882002215c09948846113d04004240217210cfc0d2a03670205909108ba6442b81100097864a61c4c8e2a46e901bb00dd00dee06f58428cd1bc1ba11bac8dd206eb8379c0df010a311fd1a170cad061819950fff478f22d2c79541005090288fe447fa11d011d6091f4463082787ffa3b2d16961dc21cbc90cc22010cfe03670ba68200a1205115608af024493ba8d0c85c883452345919fc068006a30352cd0d41b7832e421c8aa5413444d7c133117ac132a0ce80676167f0dbf26a708ba124f0aaa20370656461983078340e332a08008480444fa227910dc04380443900b85bd8af3855313ed871302ad82b0c1c84b804536133f867861ba41c86203014d849d6238992236401e0e448e4643750375c1c660e2e05658af68200212011b2c8d9a467f0341c0cfc0d2a0346020590910886b113f0c4a438c21ba839543329185e311e2236397a275894d84390a37487134227d113c886e2eb70cfe036f13538619173b849ba296c32e41e4509583d2e1e4e84ac1e9f1158171f10481a9f13a7440b264c0345417250cac8c6e06359015832b232a90ca890ca4635819d01c8c8cca46eb873484eb8a66872f21cc51ba406ec037401c84cd3c357d19fc356e09008a664655a1a050d04069606df812210cb88a46052b999d8240a195916ae0b5a16570e06275304804695034dc2f4012220d1898674683833cc1ad614f214cc867e4340a33f80d040d6706df984e839081c089d4c10050e44872443750376c0e100dda0cc508278291193e89bb0e568200a13a1084c273a178c15aa080084ac080f235291a968cfe0340019f80d400816442b825d826541ca51cac8dd206eb81c840e60439e08ec11fa14cc8522025606514265465b50ea85fde14cc8a6742e4a19591ffe9932460383038181e074e074f83b4c0f020f7703e483eec1f9e17320655212880c7007a64ca6818890c4289d204ed8277c1e6e8792429101440ca3c1ca51cac8dd206eb837b81bd44f0a15f4193e2fe70d3f4350233f80d000d560357027984f94100114cc852a0c352215c10b41474040b24d4c0cfc853c467f0d678c979768840b233f833f443c032b432a90ca88c6b03230cca823b08fe844f213291a2e86820d4306de4a23233f810dc068a0bad889e8200a120514ce85c9453f015081516184d42190219810ce0e9f03aa0205c1036187f073d262542e2818f6472f21cc51ba406ec03850386c1ccc0e06026824a1131f284c105dba12d013ce0476050b21918c67c62e831d818da0c4505c946552195121be8c6e073322edd1ba40bea03801284832b239791cbe873146e901ba80dd8070a073301bf81c1c0e06027a0332909a0960b0bcd830684b7c172521948e5e4398a37480dd80dfe070304a1117ce0c32131d05c9432b25d291cbc873146e901bb01c760e66070303329250884c105dba30680c448c4a457702bbc0c900476168d10df472f2397d0e628dd2037501bb01bfc0e0f0385039b80dfc0e06027a013412508960b0c53218601856263a0b928622427402f2c131c896f45bd9719832e2456c6cb4299913ec8d5b4357233f80d0006de035a184e82e4a19590e4287224723237480dd40dd70380039781bfe0708039a04a111954865445f5031ac19948646033a013a04c74263c30de8721484d237481bf6070607130393c1cbc0caa431c031b818d6185c0a3a86108b8a0439d1cbc8dd2073310d58533225c80a54616214cc8cab434521a3119fc0d07036f035ac26a6065c452b853c82e4a26dd13748bcb12dd0a664291012b009948d3f4350a33f80d0406de06b504d4c29e417250cac97f70b990428d1bdc86f846f9a37481bae0ddb0394839181cd410df46070303c31143ff80fd4075103df01f982e6418330c0da608c851c100514ce86564547033d80cf80cca473321cd11cd48dd206eb8376c1bce0dd606f9942d837c237cd1bae0ddb072316fe8390a4a691ba44a26255c50721ffc060205ff8f268240a23f911fe88ea04738119025e6247e080285c946f3a37ad1ba406ec037403818250884d04260013049aac1468145e1ea61bae391a0c901dda2f141cc214ce851a05190f2a8240a19590a3c0a3f2c4510450e4305c9432b218a42e6432aa1fa487b04b9910288240232ad1ffe8b5e02e322ddc16ec0488432e256b4182e17db468381af015ae858902c40249d19a48d3646850dca834d01b9029b2249e143c052a0a79070006ed13368200212010b908cab47ffa21c8089c868a468b233f80d000d2a069b8353c0d700d7b036f0372c1a640d3b06a5835dc1b8c141002e3216c40b641584032e21221184e505a08008480453323ffd1b2c8d9a467f0341c0cfc0d2a069b81a30113c844e4437010e0102c8488421002ddc0a5824de1ffe8b77126f0a674547042b4803c5e54533c299912e4052a0a090e2648661435860f0293c4dd4205912e6271e1ffe8b8e45bb978982fc15ae837506f485d322fbc4cbc375c72b43ffd171e9314171d0fff422205438284c176f442b822790d148d16467f01a001a3c0d3706a781b782ec48d1b06990352c0b820b7705bb056a0a79410012e701762467f01a28113c885a2a2f10e74398a1bb01c5405812dfb096b13fd0d3706a781ae01af606de06e584d4cae041001090088860220820590cfc8681467f01a080d140696044fa10e024442bcd275a389a155608cb0b2d05c9432a25ce86554100511fe88fe4463023a8413c160421aa8ac742ae125b8240229992e4a3ffe0b02189218dc0c8f176f0fff42e082dd816ee15a80a3a15e48200a39790e648dd206ed81ba01bdc06f60851942d8200a12051156045608fd04884b90a16c819e4171a09008fff424424b9c087005c64a231353846f0937832b21889183c0cca46450cef8394a39591ba40dd7073301cc086fc37b91be68dd206ed839781cd4454e0b9285644563a2aec1574125b05dba2f2862542c18270e535e1cd4437e0b9285644563a2aa89d1c37b925e68dd2256113b80b4508cb0964047e8625218911836411a0802848145332299d0b92865647ffa274813b609df027802a2c0a8c053e02a082a1c2d20885e0219021980868048e048f039c81cec0e7a474381d180e980e9e07538206c0e7c84a20b4981d292d620748458302a9828ea8e264713a38a91ba406ea0376037f80e4c0e66038c037ac15b68c36060d8183811fc8bb74665211d81574064904c505f6853323ffd15fc08720a2304d4c2bc805810a3b238991c54942c06e901bb01d568e3206f581690144c1581055b023f9089c8af6423b01a290c220741467f0353c813c3ffd169614da1d570481432b259d90b580b5b048b967f8200a2a9828ea8e2743750377c0e30071c056d21659083410fa0b021104055b053611c4c8dd20378838c8111e15ea09028a66432b23ffd283295b0451b028fc1d0c0ebe03b003bbc1ed607ba03de01f0009140cbe0797212882cbe0f6f457f16388200a17251ffe85c00583059101ee48b4b07c32535d22080e264713a48401ba406ea032a21ba00e30072006470209d16dc0bb7481c8155018362b7a080294754713238a91ba406ec0374037ac11fe88cb0882082783760731824023ffd10e4144609a9857902c4214600a8701139284c05c64345216c82b080cfe0244234dc126e84690a6c240d047f4582c3d0432ad1ffe85c10afca5815168e05a405b983dc91f0c865c460b8582c0f40901e46a52353919fc0d0a06b9835e815942b5a0c7004660655227ed1cbe86ea1c350a664ac0a5361144c0a1e071323e191eac8dd20324011d81c36285a0b908cab422721a291a2c8cfe03400353c1ae606ce06bb82b2815a68ad645df8305c174c865c425d030980ce2139a090085c84655a3ffd0888150e0227250980d148d16467f01a001a6e0d4f035c035ec1b960d3206a5835bc1aee0dc60ae02170416ec0b770ad68197109108927460b8334909b48ad742c501784a73c120119568fff42e3216c80b621584024421971126e8c270339213990aec8b3305ef15af8a5114e684b9855a85f78ba682402299919568524052512e282002120114cc85c84655a21dc10ec04884695234ad0d2c8d2f467f01a000d040d0a06b7035d80dc406d203408367c0dc20816432e225cc14940c1709b9a33492736057002b8832680c9c0bdf174d0a66429602968973c100109008a664655a2218088214604ab4a33f80d140d6709d3a2168102c8cff4340a1a000d0406c9034b02de9091086710292053c82002120114cc8cab433f034a80d900816424422de910b40524033884e9d0a78868c46838d6b82210221c2a8c144f467f019f81a540d46040b2122109a2085a04ad01490274e89af468b21a006a5c100119568fff42e082dd815ce0ae602b9054d40cb891ee46dfa33f80d04068a0340850749d3c299914940c17056b235d91af48cfe0685035181a9c04d113670a6642e4232ad0c080c0a0303021c8089c868a468b233f80d000d4f06a58272d0a6826ce15d68aea42f6055a840b233fd0d02868003410347c0d3806a806df94858200236591b348cfe0683819f80d18044e444f221b810ae205a1574063a176f04804533232ad146e051c0a790a664655a3ffd0b820b76032e22928182e139b02a90ad7824022999195694b51fff0a4a16cf095b174d10450dd104014240a2c1829c4535e12b4154a0802848142c08536122080e264715237480dd806e806f7037ac8a045348a6c41628669416049d542c180b9285644563a2a9c9d1c38991c548dd20376039980e62454e1ccc0e6e039b03958a6343ffd15fc3eba0b9286564a5e018850c2c0c2f05dba332918e405b419b505c9432b2306c0c1c0bb7466522dec9ccc52150b820b7705bb012210cb885240493a305c09b4901e04ad046185bb848885b58cda83410d26843f049684ad08168292021bc4d9c1005090288ab0457812240b928fff447fa1bd11bd686f6437501bb01bb6071c0390038a80e64114603b822d2c1d969475096222aa8176e8aba02c08ac782c0947682402299919568fff42e3216c40b64065c424422968184e04e6449ba409c12e611ca28721726160c4d8a08008dbf4a2321a08086c0681102d065642c08519424b612470908032a9213c10710c43055c0563a38a90dd80deb255f0400424023ffd110c04410a27a33f80cfc0d2a040b2122110b405b209d3a17190d188d071b350400424023ffd0d140d96044fa171910b405b220170400436f236fd19fc0682034501a04089c889f4220941d82e4a1604286a05644563a2aa8156e2ede08028e264715237480dd806e806f7037ac25684bb21c4c8e2a46e901bb01ccc073121bf0400469521a5919fc0682034501a04113c8857042d0816898084b5027f610060f180eb302c093fe8273215d90ce48937442382f6c2ad4120114cc8cab47ffa170416ee0b7602442197114960927460b84e6c09b48ad74669220c813de12c627f013fa1e5510330e6312dc25d91146488210c387ffa2d2c1e3c9104085c2379d1bd68dd2037601ba01c544e4e156c1582275a1ca609008cab47ffa2d7c0b6013dc024424edd1a548cde067f01a441b6c08f6458b06508240232ad1ffe893202de011e90cb8915b0d2304004240236590d988d9a467f01a081a0e067e0695034980d18047a447b224c8091088b20248932d885184ad085c4172527424e4e1ffc0da7036e02fcc64f41c700e404b1217d42ede09008cab49c50fff82e4a15e915ee8beb082202edd154e2b6e1ba438ca0b02137d055b0ac7894224d102684299910e409d7113f082f0aa30aba176f0438113f07144715a375c1bb60e560703928f83050316866941924185633be1496334a080085c8454b8b0a82b224e04200c1550413c10050b92856e42b6220dc179c4d0216be05b025c50d0a1a5f0e26438a237481bae0e66072b1375895c02aac413c116858d433f8348c38990e288dd206eb839981cac40fe11b4205a1bae1c52189490440c4905c8460b8334915ac8ad2462d8178410ec154a156c158a0b929284426824d8526b20be702b122f385dbc2a982b241005250884d049ac815890af8883b021308278200a1725156e055c05dba25a8413c299919568fff4679033cc32e412050e008e0646e901bb01bdc0deb08518247d08e823fa080285c944b3012c8176e84c2104f0fff434521a3119fc0d07036f03668264e2e3e0802928442682130012ce209e0b908cab42e602e6832e420590844226e0c021dc613cc04ac13e50932091104804655a3ffd16ee0b76024422d9832e41ba11bac8dda46e90375c1bb60729039a01c9081fc4000413c221810de122216ec4b9e14cc8cab47ffa4c1116cc068a4346233f81a0e06de06b5819710ce214f2171e8b8e42402227925f6227e0dd08dd646e90375c1cbc073421bf049a02490488872324ab91bae06f821470dd2072f06548200a37b90df08dd206eb8379c1bac08ff4465882787ffa16e816e604804655a3ffd0b6405b10244219711a5e8d0a0dc30a6642510fff896a023f9256888e606f7242081ba40e5e21bf0de7437b237481bb60e66039910df8200a17252508842902610438056342c1815560ac642cf019591ffe85c0218d0a6742e4a277c250884d04312225a89454333819bc19720b928ac742b2215788704120511fc88ff4473107b86f3823ac47f4100509028721472321c911ba40dd706ed8379c0df00dda047f223fd08c808cb048fa2398413c17250e000729251f04014390a1c911ba40ddb06f381c001bb408ff426821070413c31290c489284426822f2c17ce2ede08028de70380023f9109e0a6744ef899f853323ffd094411d60200a498924e287214723237481bae0de7071301be0158e90a3021408fe8533a172523e08a8b0851a37b91ba40e26039482b1d0ac88624462522f9817942ede14ce92470929048e424b60624454591f08200a1ca51cac8dd206eb81ba01bdc0dea038a123c8200a1c851c8c872446e90375c1bb60de7071301be01bb448f208028e66439a239a91ba40dd706ed8379c1c4c0dd606f981591104e90a3240d123543048411022c23e1e14ce922e45458428d18948dee46e907298200a17250cac8c2f030b03329176e921346e901ba0104e903902ab015911c4e8e2a437501bb00e300e4b06f5823fd2340041c07c3a2f3d19ae2b7a1c4c0564455391aa8200a39790e62873246e901bb01bb606e8071501bd881e420e847fc10051bd40714047f210a0563c1ca51cac8dd206eb81c841ccc0730213d05b005af812210b78197209008a6647ffa24fc0940122223d0858122090cab47ffa35ec0dbc057445bb065c853323ffd223410c308a88454c1f3e867a08d4846b123b6904408cf0f87853323ffd23a80c4a425102c1823243e1e080284814533219591ffe91a0061d03e1d09440c2f0665246f0104e86e846eb237481bae0de7037c023f911fe8474022c0417c48fc12052072055402b2238991c4e8e2a46e901ba80dd80dee038c037ac15bc88fe42db10a488c68467423403e1e080284814394a39591ba40dd70374037b81bd4450214cc8fff425111928200a2c180c428729472b237481bae06e8038a0209d0aa815921ffe8b5e043902e3d22ba2b4e14cc8a6742e4a19591ffe860908b7a276c13be0c3f0251045841f0e860e060d83329176e8649055d02b1d1c4c8e2a46e901bb01bfc072606f5817d911fc847613150a6642e4a3ffd0944116107c3a2c181836062445dba395915740dd7038a0ac787ffa2d78171e8ad248248d97832e233f836f4341c6dd41a0036141a0836641005090288ca046390b182e4a439832b4100509028e66439a239a91ba40dd706ed8379c1bac0df3228105c946552195119160c8e089e8bb7847f223fd214a209e0b92865642f3031a819948e6646e90379c1c4c08fe459f0ac682e4a19591ffe90d4087e044401f148b4b07cfa44000b020caa432a2441019160c8e088d02edd0bcc0c6a02b2233291c4c8dd21ccd04014390a39190e488dd206eb8376c1bce06f806ed10bb8200a1604220810b846f3a37ad1ba406ec0374038a8104e8aab0ac908eb055d823f920682b1e0e6490c346ed823ac8194299d151610a346f721be11be68dd206eb8376c0e520e46073510d58390a39191ba40dd7072f01cd084ec299d0a640b7e127d10d80b930caa432a2322c191c0cca46350bb785550bb782e4a1959195486544635831b820d6332a195486544637108582c0903f8533a3ffd19f60a8e0803a3e7d169610ad1f150dd206f710a382e4a32a90ca88c6e20e705964597a335c5b7c10051cbc873246e90376c0dd00dee037b042a0413c14f10a58122208028481447f223fd08e8046404658247d104e86f846eb8dd68733242091ba4047406f388fe8240a23f911fe88c6023a091f8240a299d128c0947123f10680b8d107a0cad0caa432a231ac843419590e428e4646e90375c0e520e5e039a018891954865446359078832b21ca51cac8dd206eb81c841ccc073020e50c8b19950c8e176f0c1b176f04d2139f04814733239a91ba40ddb06f3837cc8354119048fc195120ee0674199505c946552195118d405f2176f0caa483783358665417251954865442f2032285dbc247d08c823fe0b64122219568fff46c381b78166c8b730cb9044602df093e8240232ad1ffe84900463811900f428f8a4318016390d8286c2467f01a001a5406de06cb81221171c8b8f42de02d7c32e41a006bbc33f834541a0068b418585dbc37486f3c17250cac8c1b0307101582dd04888625240c03124239c48fc209d11fe883a0ac90401420d020dc11fe856446f5a1bb071541bd847f4231c48fc18580b92865645dba3068185e332a185e060e199506480ca90a664295025c8273417250cac8c2e030c02edd1834332a14cc8522025604da86170bb785332274c809c172517f405fa176f0bb746158cca8533214a812e4271e080285c9425902598801c376c3924205909108681434106968533a195919ee0cfa19950bb74413a1c911bb6376a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21900 25995 == neg 8 ||| neg 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| neg 100 ||| neg 103 ||| neg 107 ||| pos 108 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| neg 100 ||| neg 103 ||| neg 107 ||| pos 108) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21900 25995 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [58, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 3 (by decide)), (sz.holeEC 5 (by decide))⟩⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 8 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.scStep1C 3 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scIncC 5 1 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩, ⟨(sz.scIncC 6 1 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scIncC 7 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 7 2 (by decide)), ⟨(sz.scIncC 8 2 (by decide)), (sz.scIncC 8 3 (by decide))⟩⟩, ⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scPropC 9 3 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 10 4 (by decide)), ⟨(sz.scIncC 11 4 (by decide)), (sz.scPropC 11 4 (by decide))⟩⟩, ⟨(sz.scCapC 12 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| neg 100 ||| neg 103 ||| neg 107 ||| pos 108)) (b8 : f 8 = true) (b22 : f 22 = true) (b36 : f 36 = false) (b68 : f 68 = false) (b76 : f 76 = true) (b100 : f 100 = true) (b103 : f 103 = true) (b107 : f 107 = true) (b108 : f 108 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 72, 136, 153, 201, 207, 215, 216] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| neg 100 ||| neg 103 ||| neg 107 ||| pos 108).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 216/2=108 by decide, show 216%2=0 by decide] at ek; simp [b108] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b108 : CertH5.Sinz.extAssign p w 108 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (108 : Nat) = CertH5.slot 43 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, false, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b36 b68 b76 b100 b103 b107 b108
