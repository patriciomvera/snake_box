import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 11545744547843)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 78624276406403) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 79791760533807327459983364)) (.fork (leaf 110511187370119) (.fork (leaf 110511187370117) (leaf 118480929112868742923075716)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 81000834017453136196747268) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 25840603766799) (leaf 43433863553039)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 96217938911367))))) (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 9346855575561)))) (.fork (.fork (leaf 18143082831881) (.fork (leaf 44531361898505) (leaf 44531361882121))) (.fork (leaf 44532435656713) (.fork (leaf 82209907429036952849072140) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 1220629)) (.fork (leaf 46731190542357) (.fork (leaf 46732801155093) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (leaf 99516339626117) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 30238650343447) (.fork (leaf 47832447000599) (leaf 47832447049751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (leaf 18143619751945)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 119307280507017) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33537051025421) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 18144022454287)) (.fork (leaf 52229017165851) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528894341157) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274414894044026257412)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 22542605918217))))) (.fork (.fork (.fork (leaf 31338833158153) (leaf 89464347826477860678582308)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898317))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 130304812884139) (.fork (leaf 130304007577765) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 61027123585039)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131404458746027))) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))) (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 29140480991253) (leaf 64324987412517))) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)))) (.fork (.fork (leaf 134702322573477) (leaf 134702859460757)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680279) (leaf 65425170161715)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))) (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322675) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 55531042021381)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973)))) (.fork (.fork (leaf 136617030286625992909299906) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630687948871))))) (.fork (.fork (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 127007486173319) (.fork (leaf 127008023044231) (leaf 137826103698209809360273604)))))) (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 51132727140421) (leaf 59928820162629))))) (.fork (.fork (.fork (leaf 59929625501773) (leaf 59929625468997)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 121509793849541))) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121509793849485) (leaf 114912724033677)) (.fork (leaf 130306155323533) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 52232238784583) (leaf 61028331806791))))) (.fork (.fork (.fork (leaf 61029271347279) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 131406606508239) (leaf 122609573945487)))) (.fork (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 131406606491851))) (.fork (leaf 122609439694991) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))))) (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (leaf 62127843434513)) (.fork (leaf 62127843418129) (.fork (leaf 101553310987325458780586000) (leaf 114912858317001))))) (.fork (.fork (.fork (leaf 123709085573325) (leaf 123709085573321)) (.fork (leaf 123709085556937) (.fork (leaf 140848787191137255437123730) (leaf 64327403610195)))) (.fork (.fork (leaf 46734814781461) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 1761367)) (.fork (leaf 65426915254355) (.fork (leaf 52232775720983) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614))))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804653068439)) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 66526426882073) (leaf 66526426865689)))))) (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726983244)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 105181121531399715726917660) (leaf 139103322218701))) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053652125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601378972) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418591) (leaf 105785658228184424664121374)))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 123710025212113)) (.fork (leaf 141302345490653) (.fork (leaf 141302345490649) (leaf 141302345474265)))) (.fork (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))))) (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133))))) (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))))) (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642281) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520))))) (.fork (.fork (.fork (leaf 147498100659037338227769512) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))))) (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))) (.fork (.fork (leaf 70926084202605) (leaf 62129856946257)) (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941)))) (.fork (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393857718) (leaf 151729341059218685667492022))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554793) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084797) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4309257) (leaf 4227341)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4227369) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389))))) (.fork (.fork (.fork (leaf 4243773) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4211019) (leaf 4227405)))))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227409)))) (.fork (.fork (leaf 4292945) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4260199)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4260207)))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4473225))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))))) (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4555173) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4489649) (leaf 4506033))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4538821) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4407775)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4473319)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4489711) (leaf 4424181)))))) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4407807) (.fork (leaf 4489727) (leaf 9663807499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))))) (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 1794059) (leaf 1794187))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))) (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))))) (.fork (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 136349106503696) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11677319187) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 1794067) (leaf 1794195))))) (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))))) (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 1794083)))))) (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 136350985551916) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 15772008494)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 109963242962996)))))) (.fork (.fork (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107))))) (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))))) (.fork (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))))) (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112163608428616) (leaf 116561655005256)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 116561923440716))))) (.fork (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412)))) (.fork (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14698578004))) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))))) (.fork (.fork (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x14891ffe58d6424e01c980eac0f0e03c8a3c9c1e5d5fd211be852247ff9632d113e08ee039101d540ed08ed6076dd7f487ff962b50a08072c072d83aec0f100f7f03e003e3c0f9087ca07cb03e681f360f864291362b90cb805e4027f162cd163c55b40f8d0a4643bb22c98126e55b2961555631f3f05226c2f362a50e4b60e208e08fff2c4f223ec0e600739439e157211ccc859202f207408238214891ffe588b423e01c840ec00769476b81db81d8c8592059301dc11d4e865c04ff013580bc95ad60a448fff2c34162150c1857f40ff3052247ff961dc1fde073807d781358aee48fc642f2051d51fec85941961077c829135ff8b0da0522488e15f5d0fcc8efe42c915b547ff42c9c164c0fc703f30448aaebc3ffc0bd207da03fe01fe10a4484d62bb921f910b25302a0a448a4642d9218e91ffe57fc2c1e217040b840b8602f483218190e073c03b601f680ff807f86bf783bed126e0e9f44d715dc9148ccf1b02f201f9192de0fd66b3c357d567fc8cbf843b583a43c857f38291360d91e2c0f2fafe10a4647ff960910ec00769476b81db8afde0ea7449b83b190e84911c278d95dc90bc80770465fbd2087ff960541fde07f9039c83ebc0fb057ef03a7214891ffe09ae2bb921790acde3f1a0a44d8052bff014890c74d7fd4306019081fee075144d715dc9148c87e642f215baaa51c1005082407302ae4239990bc855630e810fbaafe9111cafaf052247ff810d00e420725039c239d81cf604d6afaf052243fa0135abee4135abf6c4470afd88794a45f57e942f4931cebb955f70afcc84300ea304016bf12209caaaa3b1a1ffe57df03ec571c8200b5f5d082556ce1ffe0e6f076783f990fec57cd473703b381e3e07d607d703f9c0fea05226b8587e2820035f11102c078a079301e581e2ed77242f2567b82d8a18e5af608b6f0306818381cf40eda07dd81f950a44d56303ff21970aaaa8b1a059301df913fc3f020c6304006bd3a10201cbe073a2bb921cc9aac605e41cff0a4642d8b5e4d0b6c076a07cb83ed8af380efa449b959dc7e3c29191f8ed795465f816481d3c8579a2b105226b6a8ffa820035e2d08140ebf03b135dc90bc855631dbf05226bc2214e40fa4d66007dfa1972b5ed5dddaefc07d12971331cc255c448aaef052e26acc02c9898e605e41dff5563654f577243e8b5dccaac63efaae26148a0802847047ff95b34aea48827044f811f00e42075603b4a1db01dbc0742476322919acf2076442bd15d5caeb08c5e065f9591d28c656c6acbf4cb40ee1052242c902c980ee0d7261d4f052247ff95ce50ea80f0f03c503c7c0f228f27079703c5dae848592059301e65adaa1dc60a448a466aa2b558c0f32865c2b4f01dc5126f59d60b648fff2b92217040b840e76076b01fe11d3ed5d74291359e492de0fd66b92a1648164c0ffb477da1972b644215e64643ffcae24073803b401f601fcc074e6b8d9555540cca0651ffe571642ca010c03be414891ffe0ff6427f56cf829135c251cdc0ece07d701fd8abaed5fb432e56c582002237d0a44d6f74228011441d7e07416b7d03b7d0cb807626aaaa2c68164d198eadf085920ec555550ec556de2b73818e9ad9455f06af7a19080ea2d6ec07ff25f22b604291918bc04302b362281c77f4397c1cf648ce471fa2b9c0aec0e6743992215e7c641489163456d4473d9575d0b240b26073fa39190cb95a7aabde8592059307824acbe8522432e56c18238223ec0e4d5782aab087deabe1052244ff56c182c7076683f135a81ab30569eabf70c5e2b5f359e83a555ae11ffe07d847db81f49ad3d59fead6a87f42b4f56a087ff95ac50ed2876c96650fff2b5601f901f8cd69e9ddf4b6c2b5423a7d90d43f7e9d7e85e42b51957c192a01d46164c486964350e8683fb15a083f14148908d009fe2b4b239b81e3e0fe7296d8fdb82d8b5a4116dc073a02f2108d88fcd26301ffe568c039c505d82f212db11cb40e5f073d81cc9919c8ae7071fb2bbe5b5c39b81d9c0f8face50539039881d840fbd59d2aac61e6618bd2b9a0aed573e92df3b7e164c55456ad933fea939a2c983bc43ffc1d9e55841fcd0fff03b481f26afc429190b64d5f5465f81648acc08b87210e23bf9aa8a87144810b3feaafe559887ff959590e4a0e5f073701ce11cec07326ab18e7f8238229191ffe560b2917957bdac86847c03b4a1db00ee08cbf02c91591d08615772148c8ea7449b94fd9e9043ffcac7c87d847db81f7aafec29190b64863a47ff958950b820c86064381fe11ff68cbf02c9158c10861577e1df6d62c02bc9553276fccff91d3e8d6e678d835bc1facc96f92e50fff2b0f03fb81fec87d02927b57a1e6c429190c748fff2b08219040ff48cbf02c915515abd00efe45038cff9a2bd08721ffe55fb2acc01f24abd157e2148c8fff044f81d541d740ebf076701da11dac0edb03b123b7d0b2453ae8dc10fbf42c9527387ff83f99ab303fba1ffe55f407fb2f362927c3ffcaaaad55602c9077ca939d2f487ff83f190fa407e403f103b180fcd57421ffe043020f895784abc44b6c1fed4b6cabb90c5eabbd073cab910e9f07ff81d390e84075103a923a58ab30052243e901f900fc4078c0399095bcab9d4b8a784556be1f8e52c4029124ab81f9c865c9ddf040147ff8104408240434039101ce51cee073e2ad9a2c680a448e6642c902c980e808e47439b2197013fc4979658955551ccd0d6e46b781c6a92dc11c1aade40662ad2a11f00ed80ec6596203a9d164d55560c74d5926acfa32180fc88592ab0104706acda23ecaac6399aab2e87f603f12164a97a5564caa9252cb6aaa87e6858d5553aac5039980fc807e603f103f39a5e8d5779ddf55766abc155fcab0487f403fb03bdd164d4bd2ab008b1aaaa1554caaab0470447d81cf01cfc0e4745930215ea88d555029142c6aaa941d001ff60fee07ff01f40a596b2c479b10522432e155a00ee007402aac307c5e6c411c1aac4847c03b603b190b255556aaba0e662aac24ab992ca3a5e08e085922aac223ec0e795556aa92554ba4af0594042bd54584ff4b6c996255508291227f98f744ab879b0c8694be43eeca78d8e9f83fa01fda97a43ffc0f9287cc07cf53c08291216c90c748fff2a88a18300c2006110321039ec1cfc0edb076f03cb81f360fba07fb816f016fc07fa43a8a26b8a4ae0579029122919aa408a6f029a024dc81208efe46b781c588438c8c104ff4b6e829133c6c0fd8d51507ff213f80bc85516677892db877f4301e635c291908600efe4503c95787ff94c6caa04850403960396c1d760f0e07bf81f21aa080a46681147fc8523224de157c29190b628fff2a7822dbc0b700e7a039f01db80f9c07f96a7aa24de14542919a04407fe465f94552145414890b628fff2a6a216d816dc073a073b81da81dae0f9707f7b3e300fd484d60291353650cb850174523224dc1df4d25d1d3d0a4647fd232fc8feacde2148d052247ff951450cb40cb6065b819700a4c0529052b814b024d48d5b4357235790cc20cc60332033d81a0e06a803430331c1a7654b7472d01cb80ebc53c00f93040042d8b515da8ee547c2a54220581274093b039301e65a2a80771425ca10c1959d5224a91614752a48152840e800edfa49f0400446fa2919a91a84500228811480e4451524280828181d6c875957d2213b96990331e0c330434246733e329d2548d57861519e0e6047f51f7d0a46429a024dc7ed0547e5e6a235bca4a2843403910c610390439fc1dbe839e113e072103ab01d8063081d0a148c8536053395168a8dc889f039081d8065894c86a8d6873023bb8fbeaa31a10d00e4407405e6a235bc0e40cf1ba2cd4f8c298d3517ca71d495e11be84760763a3b7d8b5f45920e4c075623bb879987ff81ce00e72076803b481e469b4c1489a74404d60200a11c1148c8fff2a10a1040086808fa039101c980e6007396a17213e0a6c685562a1d0391da86ed3290e410a46450394d743a041d010a020a06072ba1ca974a61139039b222baa02550b108601c82148c8e47449b94d8d0e40d42403a0232fde88c148909fc05e4965f0fff29dc9506c0ed0076903c8d36a823822919a7e8889f047b81d580ec053f503b23500909f00534029a81d99a7f0bd204280828181d6e875a5d29822b82272058e045f48c2852334fe8a7ee0ea768aea24dc2bf04c96a6430a46465f932583b8410c03a153c6c3a1545883a1410019f1853c029e194f95102c0754052334fa88ff61e660a448c5e02f2013f830493bca080085b169e5a14e814ec0a77029e03af8080c53d228a9213e0148cd31a69ea03ef9140ef16618bc05e495a105224523232fc1f7cb2a7027f12b3e98d42919a58cd3c6465f9405c76fd454909f0525f92f50a46449b94ef698d43ae81e1e07c1a5e9499d1e2c94b19a2c83b1e08008a4647ff8203c08100721072d01ce19f180e6769d6a24de98a42919a74e8cbf073fa1790a747233aa74848ce42f2538e8733a15da98d410010a448a4647ff8269c0a6c0a6e053394e35101c0408021a01c841cb40738471fb1fd41cfe84fe02f24b3aa3fa8e7f8238214891ffe537a444f823d811ee075603b001da5a6fe8c5e027f017925c441dc179a88d6f03a132bee8b4410010b628fff29a414db51274093b039303c3c0f22d36e23fa879982f24bc487ff94da00e7207c907d7d303823834d6d11f4073029b081cd19e361c82a6be3d110e810522427f01790965e1c82080085b1697a214e814ec0a77029e01f04080c535026f40fa6829121d290aec3c9b63bb82958654e4acf1f7d0400446fa14891ffe0409020501140114c0722075d01da1a02e0edf5a188f3512bca0ea646b7827ec2178c97a459781d950bc0147542c702a990d38853e033081a5457dc148913fc5324439b325a6598c3ffca5e807c99da3047047ff823dc0ed2c9874afc077082bcd311874381d281c7e074103a803a7a97a4cdbc85143b83a5e9052247ff83fbc0ff2073803b401e440f900faf03a7226b81ffe4f1b057787e9829123ffca5fc52f7432e52fb829123ffc09fc0ff643a733c6c9d7c1fa61ffe4ed1678d874ea97121f89a5da05792977137383f453c6c74dd4ba50af40e9b678d87e8a92aa1c090d680d6719ff03bdd08603a6ea5968f87696d22b9ca5b852ae0f8b05760e9305e4966b52d44935235790cc80cc70b240749829134b3918bc05e4027f1046c7c741f4199904f550e9352572963215e41d2ecf1b4e3b52b56961810c074bc1489148c89fb02180215ca56e8a6f029a149451ade3cd419534ede85233405e92c42919a55a893728b4a1de5a2c0077a442bcdcea93e14a040fc087795e630f95d1ade06c10363036f81b8e0e0f038b02919a4ea524f465f8281c10ae08de423721f851d2ed2921b50851d4a0c71b82912648a350de8f2fc878e85e00a3aaad2c1ebe86384637a34ed63060612030f019909e21427e10ae501726e71491992fe1dea148ccf1b074bb49d8a02e47fba48d3cad1d0d0c5e02f24eef8200a29191ffe07c207d701f61081c081f293281de1126e0e96678d8215e49ac11a01d2ccf1b138e9098184b749460bc0523f84c70576292c94678807015e5e5acfb9835251fee927c14890cb948f208e0863a42ca8165a5f04291914df02421ffc0fbf07fd82919a4928937a47b052247e7213580ea4cf1b02bc83f69798c4ddd665ac5f49e5a835be7fd532d477fc196824d48d5e43320331c41cea20c249b0cb102c905169074b1417d817410050b648fff020a024fc094004a10251039381d5c078903c801e490f2a0798040f017000a44d20d69081485909fc09fb03cd22c9c3b941489a41c079a432e01e31164d41720bc8079a42c9078c8523348050bc8147543cd21a79199e0cce288b947d5140e32c40ee542b90523347d509f0053428fc31b81140e51050ee5052243cd2197277ac1489148cd1ed465f81e690f1884d6288b505b829133bf10a44d1e844d707448523345a992e08d6f036301b841b8e071628ef224de12442919a22abd05052f814c810ae0a466090907ad0e048e06438221ad00d6c06b9038c01b641b7651a128d381e05135e0f0643a231528848e8522423722379117651ae03c321460095c4df64b8a813b9a36804d94683259210ccc19960c72b1831b72049a82414101f86010470431d34438118c0644447f22fbc99a4301c12f451a3426404d88783346783a24148913f643a90ee54247446fa11c10a448639431d211b911bc845528b98273c0f08850c18c18db908a94126a09050296da30407866887023180c8888fe4322823fc395431ea11be84704291218e50c74851a028c831e908f08645047f8191111fc860202253d47831d218489c4c07844b22a30d80894064443013d47a88b0f1ba8b28a46821813c6deca4f96839a424dc74353c6d08603a9a0ec00ed79e370efa0777cf1b9a648d678200a11c1114e0454046d8ea7876b81e501f6c428645232281e4bdd417918bc514b43a821f9508604efd0efd040042d8b44c0a2528539029d029d814ee053c072f03af81e2c0f7f03ec810180a4484d603a5344d81f4cd12a0fa3052242bb0f26d125e0eef677e87d1824e01e281e2e8e8742bc8f0e64cec215e17644470a0c4512343e9215e48b890a72080285b2686121280094204a2039281d540f28081e02e010ae688ad0aed9e361d1285388d6f06c381b180dc20dc72885d1048523218a40a3c13d665888cce466781a7828ea46e042c70f1e83b921e31a19888df4238218e50c74874442bb03c6d824241eb686581c090e0a86b406bb01c600dd408570b2422268089c085e042d011b911bccf5e03312331d0b0208bb0783233180cc8454a067781a000ce80cfb06af049a8a1a408fe4467a23fc41cc0478432231152118c1489121e439e0842a1e190a3107de9eaa1d1208e08522427d013f00f0c878461cf023f9116d0e56a1148ae7214e235bc1adc06c606ef1429c1c7e0e975a4483a197856052243b103f1c13f6085719622331d199c86640667835780d3c126a0a3ad0389e15810c008e08779442b811b99dee84795f1b0522431ca1818181c1475434e234e91a7686610663019900d1206b006b3019d084ae0a5b480f8143418f4a649656f0400446fb41b1a0fa8435021b01ce8919c8e3f683f0eff09dfa391a2c1c335ea0f28741421813bf4753541d51d3c843027bc0efaa838941c99e36f81a9dfa3a1a086032c20a3a91b810b1c3a6a0e64076207e383a5d08600779442b8f9149eee1ea28a0521960f1007c007c32215e3fac215e82d417925b652db03b95368078dc1489a0a2849c039281d540f100f1603ca03cbe77e410010a4485b16822a24e812760f0e079301e580f32865c1e6ccbc4a81b01f481d2e852244d703f390a44865c281ba27f80fa207320891121a237053bd03bcc14899fbe500b2813214e41cbe0ebf03e003ed81f760f4f649aa3efd1d2c84d402bb4960a81001d280ea48e3f02912197280bc1489135c5016432e140690bc8eea6a02e8eef5953bc17a4c1052287df039fc1dbe0ffa03ff03e7c1dfebc1742f00f34c9e363f6a08d04cb542002237d0a44865c04ff13ff508100435021b0397c0e740e7a9f474ff8074b01d2a7ca437781c1f092a0a4489ae27f7a14e41d7e07c007db03eec9f7924d6080085b167f113e510a740a76053b814f01d7c07d903ee01018654f2b3e1efe07ca07cd4fd6829133f3d0e580f7f03e003e7d0cb84fae27bc87768291227f8125e497a615a27565222e1a26080088df429133f1508140476075f81da81dbecf829f2b4fb8429c8397c1f6c0fbb249aa3efd9f728e964291226b80aed25b69efe1de20a4485b167d6a16d40b6c073a07fd219709f5c4f7f1df504689f290400446fb3e089f164f994204010d4086c0e46473fa38fd0a4489ae27ce22b9c0aec4de81ccf48ce5dfe3262ceacc14899f260eff4777819703c133e360860074a029121d490cb809fe02f2498082ab4de88291216c516de0e7a03ff21df90cb809fe1954c97a82340f05d65533dde9eee879407db03fdc9ef00ffa42f23c17a77e8fc782d9218e99edc8b870308018441cf60edb07974ef38200a14890b64cf24420a01270094004a1039281d541e2c081e02e001d11135c078c67ac01e690bc84af0078db0aee65a53d210bc04f54278dbe3d85739098d0aec48ab06b783c6d0d8c0dde0713907ad08dc909b9e5b0470452332bc01e36be06615d9098d83d6bd051a83835bc0e0a86c606bb011b90dd44f34047f228f8123e267a08e08a46423c88a900a708a3a051fba7f831d218e118de85524eb1816280c88862e464bc809829133c690a720e5f075f81e281d2c89ae249ab23b657853c3c782ebcd91953851d50bc832a6434f239fc1dbeda820ce8482a9dfa0f17278001f440a448e97439901d88135c4f0242ab09c748a22291a0fc0ceff95e13059439901d8a4c5415e64bdc1e6909ac065c02f2013fa5b2cf35064d0ca660bc92d962244f05e1f752586966c3a1e148c853592c30522452321d880ef287e4076301f981f0e0e6607c3024dc1d2e89ae0b6d0148909fd2cda99183f5a148ccecd2768b37a092f4893703bd229bc0a68409046b78f35096d83f6a1ffe07e9675f13afc7fb429199d82c97a449b829bc0a68409046b78f35095e00e8665b6075287ff92bc03a74179243741489148ccea01e6613acc9d6c8534026b4e998291213589be53a220a448fff027c1221479a8c87806b781b28846484014238214891ffe492f1e5f811b911bc8f66427cce3c838c21c690d680d6f06ed835b81c1f07ba0a448fff2746213e009f809fb24428f3511ecc877c643c035bc0d94f2fe148c8fff27442281e6f55221479a8c87806b781b281b3e06dc037481bd00e02071a26fa139350bc01475431c231bd0d388d3a469da18480c3c06610663019900d1206b006b3019d01abc126a26398237d0a44863947ff81df1797e046e446f23d99924c874e46edb24ad241406b40303030380e0c32bd03f721ef184ae101f052da31e90a1a4a8d0ca90401423823ffc9bea077c5e5f811b911bc8f66445d811544128074e6495ac60c24d44e3b108007bc831ca18e91ffe4e220637231bd0c2432ec42f301c190d680e1f061da31ec0c8a0c7a4312937d81eacce2503d028dba0a4c2919135e4235392f0fff030f123a09bec0f564200a11c1148c863a47ff811382c90889b03302331d0cc20664033b019f80d120674067d825d886c207a044d78c164846a08fe64660725d0a70890f02310247c0caa0a1708262105509a28481454301308165e15962e2b1dfe1fff37a60e28c8761c5d0a4647ff829bc0a683cd446b781b28925e077c4218074e85233375c9bc24ddd465f932b90a6925f61cb40eba03e0844726e74148909ac4da0076f83ef81cff373a1e1e0f1f26e9936803ccc2919197e4cae64b8214d23b8c1489148cccca26ce1370909f004fe26e2a32fe6cfc29193c1289377e2f0a46664f136e49b6687f503bf224dc8b5e4da00ffd0a4647c781dd9126e45af26d00f9f8523336b10a684cae26d003fb81ff53696148ccd9f26d003fb81ff40eff449b8f9590bc046e043a92c612402d32bc2914f4c879a88d6f92e104014238229190b64863a4603811f80a080508028481428142c0f9703e7011e818fc06400777224dc998e8cbf05039221479dc3cd4643c014e11ade046e446f21b680db80dba037a037bc1c0e070e070f022ec08aa05b045afa2cbc0b440f8e6668134fc80f68ddb43772377d0d6806b6035c81b080e2407100717018e118de858926a821190992a09e7020aa30ed150c083b041f82e78158e911502b702b6c7a8e1362080285b24603934b9449408cf45bb02eec0bb80428061da15c17a8e04e602b002afc131c13620bc032ec42f3017940e0c8e0e435a01ad81bb60e1f038a036180da80dc6071301d25630934b60b1218ba08028a4646039079c99fc07a644d783ce90bf24d1c07b7a1190082a8a86041d815410ad82b1e09d448cf4467a184818768a97026e015410a7c164842d8a19810cc48665466721984198c0666066781a541a7c0686068301a780b008aff59c8813640b0430670b750c0702640301809b0ccf442750233d152e3ee4455d85508200a3dbd08c80415425b02a181076083f045b813d50aa0898e43d721878151c0bde0b2428db80cc086624332a33390cc20cc603330333c0d480698068301a780c108b0e4587a744c20da8af7587d04014291213e809f80f6f5a5607ae8a319330d08601d260a4487d0432e017925dbc2919993c4cb2429a102411ade0d6e06ef0383c0e2c32f41e5e21780996804300ea50522432e4c018291332b89944865c992d0470431d30b890b2a05b043812381d0d680d6f06b381c181bbd07ba1fdc3e5642f011dca370429190cb40a6f065f932581fdc3e5642f0497a82f24c0182d92376d1bbe86b4035c81c181c5c06385e500c6f8523216c90c748fff02f4817b017b40bdb06430321c1cec0ed6079383e580fb407fc05bb816f80c7c0c7f03fc331d5126f31d298e24c721df732c228eb04301d3f0a4646039303098ca85350503925c9843a0d6f06ef03858179d23a6148c8fdf662fb08bd197e421d98bb4c1e2622a1005148c8cbf2455925c944900d6f036301c441c4e046e446f2fb747dc6bef3435b01b211bdc06b41f7203798082a8a86041d8ac7829123fed0cb8494f0200a11b911bc8455058d9083538c00d56466301a101a3406962617810557dc8846206f721ad9f71c1005150c08b7041d811680f688ac74617037991bce86f5435a01ad80d7206c80703037fa45f411c11ace86b546b721ad00d6c0d6f0362037981bdc06ca023722379981a08fe42488247c2b8cfb7c23841780981205e41ff70a46465f8281c79d0bcfa26010f909ef6d25cc6ef411c10a448a46431d32f550b2a05960597039b81d9c0ecf078f81e401f1e07d607d703f9c0fea4be065ee83f6d09ac04fe259a83bdd126e0e9b4523323910a040b1b03d9308ecb244291916b68a6f16b50702435a0359c67fc111c0be403a6d96dc3bde0b62cbcc42dc83dfc0fb207dc088e01d292f912b9a080085b165dba24e812760f0e079301e580a4484d6027f012e519ec867c4330819981ab606ac03c722c6c38b218e611be8522431cb2e690a080505028301cb00eb80ebb03c401f009748874844d712e940eec89fe8cc34b34148d0522452332e7c0eec89379303052244ff12601124e111c855b4b89472f83afc0ec207c207db03eec0a44cb8d03bc227f809ac4b350fab05224523224dc09fd2c622f900a4665ba239e81db4076e079781f385d0486aa43308198096f64b7593014b7623702f2b40efc8b1f0fe10a46449bc238a5b5a39681d740f97088e12db43a4c2c7a17fd21a87c742c7a11e4447096bc872503aa83ab80f280f1e65b102c6e37042919126e074465988772842b92d69113e0ed796650a46659f1260114de093725a8a1da823f2c2361df50400446fb2d0596848450022881148114c08060202811c808e80765475322c7da45c10c259841d041d0ccb351d350400440701ce81c7e8a46659ba24de575cbadc95d52a26163f08f2126e3cc667fd4b090e850b1f85ff4b2e643507368200a29190b64cb1e2592229e814f60778449b913e22dec15e4148ccb1f449b8215e38accac61d6c291915ce0576258c224dc65630b8e8dc0b2b1658823e9d7cb48d6f06ef0385a1db52c341e363cad93013cc6258522c6c78f4cffa4c04100508e088a7022a023dc0e420756076f10b8d16340b1e052323a9d126f2be615ce0576930746e4242f22b9c0aec07645f2d2215c1ade06c608d9057689f10b1a0593108202c9084301c8d0a46429b029b814cf2ae608008a4642d8a3ffc0a72053a053b029dc0a780e5e039803af80ec00f1603e081f581f5e87da07dd0101895a0893778b307d15e400291995128a6e05338f165164c085725600f29424144ac01e53215580af4fdde15ce05762131b13c81f4c8d6f03633f66820022919951e880f03928397c919c8ae702bb01cc91cce8430072322c98795a497060908f3180e6a8d6f03630f300841abcbf0237223791cac86aa46ab21ca511760455062301984198c0c2e034281a108292477f0727a26bc394410c095190b8e168c11e2080085b1424e49a5821812a0109380725075703c580ee4c6e04593078c82002237d0a448a46431cb27c5101e0408021a810d810dc0721072f923391c8c8ae702bb015d40e648e6745930f96982423cad1e63035bc7cacc17c06c381b181bbc0e0f070b0389c79800729472b21cd539ac0c2e0633a1aa91aac8d574330833180cc806850697834d80d380cfe068b1288c18f4864502870cc841c9eca3e429a811b911760c4623bf92824394429190b64863a60f5b1cd8782e87024703229780a6206b4035b01b380dac0718038f01b640c8885a6087e8171518b605ce05f7076110988c8cc09790a4642d9218e50c748c9e063b018803a7207286504907ad7a0a3c1743812381914bc0531035a01ad88cce0718071d017150c8885f505cd119d85232301c0a600a66029a832f8201cc76a046f211b90e308719471b222ec0d6806b6035c91a2c0db0070c06db837b81b5e35d4179d04004523216c5935842e3429c829d80a7807600777a1f45164c49dd07af3274c0f70850024eb2e5e193aa403a148c850224eb214c01976397864cab3fe9e513c17838d2466d9ff4237d0a4486394b8d231180d548d5646aba1984198c06640673034bc1ab6068403588345824140b0742c321688122e08bb023c2143414b6851a24638275818f48fa643e8a18500af408571e23013812080045508d9040042d8a24e81276049e049f01d5a4d0c24e81276049e049f01e28100e05b424ce0771821807718523271390a0005021e14a1e1539923c1e148c863a46b3a35b90d680d6f06e781c68201c69ea38c41dc6222e335e0fa20fc724768e978200a11c1114e08de1d4f3e5a0ec905e4027f11dc237042919197f16be79a88d6f81213c3a148d48058dc10660466721984199e06aa034f32e186b7811c10d9525ae8120f95e0fc8857a1fad49670eacc9688703902408245259ceaccf088890c1a79199ecaaa24d48d5e43320331c890c11a24afc179227c41489928e8ae724ab83ff90ea289ae24aa07518523232fc915631ba0a44865c02f2013f890d41fc6180e06c446c721ad00d720d6706ef8385e4564148909ac493f03f621d450fcc857a1f1ec4fc8523324e01ffc8cbf0637322ad0af21f9a0bc83c220b2407518200a16c914f40a7b07d703ede2eec11c1148c8498024d08fe852323ffc140e0fc6647bc9228200a2a990aa484203d150fff2476924787c8a3d5a2c9084014238229190c748fff1e11078e13c6087e945ef0181017ec0aef22870f351910a07a046b792230135e06ca06cf81b700de806fe02372237960b24235047f2725d34660491063d810559198042002d005659e6621c610e3486b406b78376c1adc0e0f1976123b16d4251d61ffe48e9227c07e98577c07b8238218e90cac04910b51040142bc02d6d0e048e064703a1ad00d6c0d6f06b381bd81bce06c602372237991a40415441d9d7d8200a10a008542b7e569a768a0e740e7a782d04014238221fc10fc179e11fd0522431ca14940a3441e618f541e808d505e002f2018d47ff4237d08e0852242d8a23f990e4890f02488105808f08b5b428682cbc0b4289c642c021558172c1502179d01ee08e087164717a779d1ade0d7607038363cec5c148984c68d6f03608361c0d8c0dbe03708371c1bbc0e0f038b03a5d83bec3c7427d48928e2ac1df874ba15d80ec4073222632c612433c1b111b1c86b4035c81c181bbe32ec849505b246b3a1ae9404286b406bb0376c0e1032ec0553215490a840bbb0b8b06c446c721ad00d72070606efc1ee8200a11c11ace06c8691b0fff03a723ffc0fdc8b1b85c7120b1ded0762240303e180fca0a4647e381de590be8cbf5df116da90a33e452287859214096866043312f0883c708661066301a880d540d477cdb0a4647e72281c904807a8474bb212515cf16d289e40a464b2421981198e86610332019f80d120674067d835782414097624153098d83be8d6f19d99144d6a0e06c10363036f81b8e071604d78f2fc878e8f3e61b08f5f85233143c78440f3e43f0226be289c18e509900e975f22b077d15ce426359d98f3181ade3507036081b181b7c0dc7038881c58797e3cc0023730f1d117631831952a18780c4a42315dfd0a464280828e9d4fc16383f0c29198ee0480163fd87fe852331ff98ff63fea148cc7fa47cfa32fe3fac14898ef889ae23dc91fd10af31dde1dbe477e42ab015e87cacbcc61e828cecc7cae8d6f0363037780fe4c772077fafe9986ba41eb5e600f2fc1c0c8f7e43db21ad8630606d923e8a59210cc08cce43308333c10b40cf6034f43e4846f211b908aa08bb0b24219810cc48cc7466721984198c06640667811380cfc0d07034481a1819f6069e197591dfc12ec4361869d0a464298014d414dc100e465f81c610e32871a471ba3b7c0d6806b606b7835d80d880ddb06db835b81c1e0d9723bf215580af43e5663b9016c91dfebfa65cef2f30011bc846e43f92c60c1efc8455045d859210cc086624663a33390cc20cc603320333c10b40cf6068381ac00d0c06a1033a01a78879e32eb21f885c5a0a5052287ed2c5f627c429198ef28cbf0ea5057903a93098d796a0d6f06ef0383e121c16383f9435bde6a4317822382e9423b582c6c74d415e63b4429190a6ae942148cb2b1423411ca90a6a050002810ba488e7e85762131a35bc0d8c4718238082c6c8e008f7643d8a22ec117e0c460230011b108aa052247ff8592110bc089b022701981210a86610286819d80d3206aa0240a18c10c282cde11be8639639ba14140a0c0a0e07cd0fe4c3e3519c238ac16c90b480b5f43812381d0d680d6f037c037d80e0c0dde057b44ce823411b885d24471a43642365d0d680d760381038dc201c4718238091c55163641eb62b9470f238ba2c6c3e351c0484d91c528dca59220d8c3cc002372f2fc11771c02148c8a6e0807305f00e30871a435a035bc0d883cc00237319a411764700458d87f08b24214890b628639433021989198e8cce4330833180cc80ccf035501a181abc069e058d81ec51eec8c460318218500c2c0c7a42dd21468096013c67844fe9a0aea45bb2c910d6e5e1344f282002237d0a448a4662eda19680a600535053704039197e0718438ca1c691c6e86b4035b035bc1aec06c406ed836dc1adc0e0f06cb9190d15ce466044d7015d40aec0857212791ac508a00451047701d540ed40eda076fb18ac1d4c97c803b2af2fc83a01d668cfe07fe07fd01e681f3e0fda47e72fc5c7cac87f25954216c911bc846e51038e77908aa08bb07bf2c60c2c90885a033021989199c866106630333c19ec0d07034481a180d300d37034f10f3c65d605c54291216c50b8c054202dd316e909600a8e0278a2c39148e051a3a21467343ca047e50d4c86640be403f791aae42360633a3be9185d08de8ccc17c82337b04bd7414148985c6c66903bb224bc7ef10ad211bcbcbf8beb06017f5b052243c403cbe331518ac753413fa171c24be156c3a580e82111c03a2119511d3c075003a921d208c0a0e8659ff0e9783a801d490e900e9e2323014891d0ca2071e5f83a3d1d348e8e427c9076874bc148913fc0748847905b1431cb18ed0c1a060e076d01ff97ea2317e080088df6314a114008a204520453023b80eaa0ebf03b502018080a0472023a0215da6141489125f0a8e0b628639630a217a817ac079407db03fe9181e86a44353219840cc8066006ab83a791f8e9121077d2cff8440e78fa2238460303a403a580e8808572303af2fc0a448752474723a6913f5046e1d0c87524291227fa11e414898be4878803e003e7d8bf207764497827f885f50ad210ae08de5e5f914e008aac1b21dfeb3fe1f9d0857227c11784086045eb5f2d89c75f69c14890f18077947e72881c797e07b947afa1f8509f3046e080285b2453d029ec1f4ec5ba0fa504014291216c9865a846821a4113a08b9045b94250012840eaa078803ca01d11135c44f8078db0aedeb4c10050b648a7a053dc5c186b78377810af093e0fa4885702bc909e02a843e9d10af16ea857016c60af4f9328b62a6eb088e0ad4023e4271d5e110592161bc447010af16ba79de291a148c85b1431cb159909f00a670503814000a0445300291316580e90074103a923a390cb826b9603301d317cae8e9746b783779ff0c14898b22865c07cf83b7d8c24100111bec58942280114408a408a604774211a2c1a15588b0abfa5875b0f9f1fd30fcea2c003e7c89f03f6a11be8522431cb0eb50a0a050605070239c1edcbf930b242216810bc06604663a19840cc8066e068381a240d540674022c8296d18cc8622586d44f2046fa1489148c86396299a283c0eb807ca03a4315250aac0f865d700eb1d1f3eb06644d7819700f4a84fe22a510ad12c90844c03302eee40cc2ac4246da1a260a4487c45f2ba35bc1bbc453f229da19701f3eb4891f0d0522629c013e809f908b61f0cbae01ff38f9f8291227dc13f40f6e480e0f5b82d8a18e58a5a85ea05eb01da9f9ac148989ee4520074baeb80758e8752474d3140c0e98c27044fb827ea27ad140889f00a465f22914100fc087a861d683f398a2689af079f2c612287c291960b2329942971c7a8b2421981198e8cce4f1c219840cc80ccf0352035780d3cf71675c0fe9a0aacfcd20a4484fa027e113e089f6be111f2dbed387afa1ee584501f82784459220800c4ec11bf063a4747b0778747411c11ace96a448e1a1ad00922ba1208a0045102290229a168c2b9c84c68d6f06b701b041b0e06c606df01b841b8e0dde070781c58223844ca03a403a580e880e9e074ba148967fc3ae003a9219708693132e7da8bffb42ed1ebba0ed0e9a82bb112e4898c8755893b44c2624ea3afc67fc1d8a849e44bb427c112750ec49f0e1d703e62a24ea1daa10cc237d0a4486394283028380f1007c007c321f11824233fe1e600f2fc75c02b4b07b723d6d1f3e87c6432e095f1185c04550633a11b10d548c46045d9d508200a16c910ae089b044d01138849e444c4250012880f28040d040f03c6d824241eb438121ad00e304488427c43a9829130e5111be84704523218e5140e08de42372592108aa08bb033021989198e86654330833180cc80666033b0341c19de0686033a035781a0c0f1e622f813640f0888b621cd823f90f0c890f023c31184750031ea0a448510223b08df4291218e509b808ba447f811e188a204da222a083a463d414890a380b46123d04ea0238222e908f20581119f05224523310ad140e43c95a4490f1d11bc846e47e381f8509d40455045d904843d243cbf07afa13e42c90b18303302331d199c926a033081990199e067e068381a2419f6069e86d34349221321fa98758c121798105b142d9221682c90b184033021989198e8cce610401984198c0664066783f391fb4c35d067b0341c0d120d3e035801a180d42067406af01a7880f6c1eb5e828f300797e07f2470323df90f6c86b6036c90c4887c8046e445d90fc40b8a8ba60b6f216e95628053e030c0ce44399684ae869d05b142e3015080b748550425802a38097285d84278a7ba10c0a09bb84af04014523216c50b648a67052f014c4879e05c542e3017300a8405ce02dd2154109600a97025ca1055128e43ae1e8d05b245d30176456283fad1d279ccba0efa3e9de1ccd2240f72c12120f5af3010e048e064382a1ad00d6c0d76036701c601b34070d071d01baa1c8c10050b648c07053d029ec16f40b7f20f607d2843f098f98c242e3829123fe90cb8c24208e08522427f013e809f8079a43c321e11873c439b21ca88fe852322318147613d208e08a46445b048d011fc8a3b29094392148d079a432e42e3851312798200a11c1870c841c041b820e886b808da610d82318208af322080285b2420aa1190109e084e046d30de8136c437455df042282e2c11c1148c88b621b5a23f914be4392148c863a44db10cd913dc851e195e819113a9e22ea08e0c352148d32eb1952a132012ec4361079f226bc60b2d5360a44863942860251e1a8504847ed4100508e08a46441b8107011b488c6047f216780a28243a116c102224530a5b4aec15e6852323f390f588f4644d7bac78be43e6282d8a18e50c1a060e076d03cbc1f760750619da13e00a448857219cc239842b90cc619c4d2b43f2c1f95695b0cbe080284154813a1190109e13d2148c8a0703ff304bc31950b8109f0428a088e10bf515ce426346b7835b81bbc0e0f218803a190ee40776075303be80ef0057603bd21de5630808570b242f34d841032ec1dff06394ffac300846fb0bf8861488ee03aa83afe10cc10c00e900e9603a2107c410ae32c4610403a5d84861d4a0c4a31ea8410448608603a7a85f6876a859542af85f33ee60d13336f217503a580e880e8660f890bc484781d4a10ae32c4474baf0880e98bcd342bd42e182180c61085c60eff4b2421de57844f81a8410592279a6b3b365d90400446fb0ac515ce08572166a114008a204520453023b80eaa0ebf03b503b68100c04050239011d1a6150b2823e42b708583052242d8a18e50bd40bd6074f23be9135c41f822430522561ba26b8856a91215e11271d83c6215e878dc15e43c6433393c60bc24843f05790ef308df431ca1418b2ad092085588748421807769fbc0a5b829130a811d7e076a076d01d051d4c89ae04fdc2198291227f884d611aa8516946303bc10a48f03c1ba41c0e10bc45afa11c1148c863a5e1da43790cb06e9e0a448779427d013f00eea877461363d3ea14421d4108601dfa850a8e9e42180efa8291309e81d0c877804d70c61010ae1648610401de584da3bfe10ae043084ef426c1bbd0522474b109c40ea4865c088e423ca1368e9782912197080ccfbb279a88d6f84c706704339274180cc20ccf06ad0319d39fc737e08e086ca0703ba998200a1038103e0fa75f2ba35bc1af60dde0433c24f846fa14890c728a47028c8146808f0a23918f5040142d9229e814f605500fa50aa66123055283a2210c03b9410050b648a966641040142d9307bd65d80a96054b8d024553508219624331d213908c209fc1ffa65881dfa797e3d9e7e021a9208e0846e582cc1ed84fd877c83228c7aa11386398291213f87fdc1e201f3e8f5b47b722c9c7cc640720cc08cce43308333c0d54069e0633a75608d14333c0bf851ca7b3611c23bd23ffa2114110d21730400446fa114008a20452045303b581db608060202811c808e8d22e0c728c6746332cb85184ec8e2840805b1466724650a39c16c50cc08cce43308333c0d4806aa034f0319918ce9cbd05c711709e1386098291218e514b68a1e0288012e8b53449a974a4357a0b24cc8e65d8f2f2092023fa179c2a7e08e085b04e2abd959f80867082c81049846fa14890c28050e02f901925166c85560aec1f822038b54646b7831ede21d049482e4417c20dda15587cae8d6f0363107400eb304d2185c323d4355235591aae86610663019900cc0069c034201a580d340d46034a106f1080088df42280114a0a443ffe0934291982828c2e191ea1aa91aac86ac4330833180ccc0660034101a141a5e0d36034e01a100d2c069a069f835180cf8056620c2215d80e82419718a0a744c0a0041485d63a11542d3288de42d510408200214890b62863947ff83118830484a502530205d0b74846004b30152009e291ae4587232980a322d1e0e988ec72c9105b14e65a12c00b7485f0053f1e39852321408758e900e438c238dd0d680d7603620365de5fc11c1148c8a6e05339001882cc86c44363241010d680d6f03643a9882912237908dc8455045d904e4827e414146170c8f50d548d564330833180cc00682034281a700d080696034d035182c904148426d23118829214df428c3653a08e85228291216c509c284e04253014344c9016ea0f6085761d1d08b7045b0c22d0d680dd606edb09882ab0f95d1ade412e1fca03a3982423cc007ad25c6946da1aaa1ffe323d43552355d0cc20664033001a502c9075361adc8d6f038d04039e5ac365d38aa8d76071b900e82860251c4e34f05882208b1b1f76301988226857902bc405487ff81fa515de3f1a1ffe410803b402c6c7dd886aa4330819810dcc215c080284704523303bc81d0889f04538115011ee047c03b603b7816363c5b5e1281d9181ea893781e33e5a46b781b1808d80ea75f748742839102c6c7dd886aa4330819802c901c827f06040142d93035114f40a7b075f81f081f5c0fb703ef02c6c78b6bc2507d3a3a59148cbee903e92f9343bc4291981928755058d8f16d784a07445f7481e310ee489377da70a46604ea14d814ce40ba42002237d08a004510229022981d740ece076b03b6db01d02ad16363eec43552355d80cc0661033201a701ab606a6060baf71429bebeee7da70a46577c01ea17dd889af03552355d0cc20664034e0356c0d4c0c175ee28f3e852330221124e093719588fbb10d548d5a43308333c0cc006720eaa40898238218e90d940e070822216540b2c2d6a7e0ef0aa81008eba058d8f16d784a07495f748fe987c3d01d11db60b1b1e2daf09603bc1005154c855245431eb183a8afba47f4c1f9a80da8ece074da2c6c78b6bc25202a87e2a0069013480a8c0674763b01998f7c2c6e02e416c50c7286aa46aba19840cc8069c06ad81a987834305a7dd88d57433201a98182ebc2503a62fba5fd34bbe07dd88d57433201a98182ebc250fc105561f2baf3181ade0dde0707901005df03eec4355219840cc00762605d0a465ffbaf9590a60100e438ca1ad81b6e0b1b1f762780c8062075803a32fc1df69c1001080285b142d9218e5163630e51e2da7c0c7dd88c1643552355d17ec066103320feb40cc00d2f069b034580b8a85c605cd8d67c45f49f044ea0815410c9005d40e8802a5c161c8415420b150e876b03a7d16363c5b5f7481f91784afb4e080088df42280114408a408a604030101408e40474174934888200a16c9154cb40b0aa50400446fa15587fce8450022881148114c08ee075d03b38100c04050239011d05d24d22e7f043fe342820fe983a4cfe947f4c0e86474d8f3187cacbd0519d983a697f0607465f8a01001148c85b142d9218e578c68a5e0280014081d1e8e8e5fd3a19840cc00d2f069b01a7016361f0318728fbb178b69b9e060b2355d3c060bf60332034587f5a05c542e307531754805ba4ea081920399685d40e880129429b82c3a080285b245db8442809a48449082b06aa7e333e457da708df431ca14140a0c0a0e07c781dd9798c3e5746b781f190d8c07485fc98237908aa306c4e2abcbf8523214000a040f6e47ada30b87f128622025805c544ef4592110b40660558a019841a0e26fe2e44fc667f0007c67e0f08df4291218e57e06850603a4224bc2caabf010d1305225fb121f580fb43cc61f2baf95967660d6f197601b181f7c865c027f0fd981dde84300e9508de422a87154797ec21a0a4485b1431cafbf87e9a860d0307039e81db407f51f2b2cecc65d807fe432e013f80c6086aa4330819802c901d42080088df5f9d8fce908a004510229022981d9c076a04030101408e404741a5faf959676632ec5d25073a782d05b1431cafcd10bd40bd615aa86098238214890c74bf2442ca816c11c0e8d6f1e6a03fb90cb804fe1f930fbd074dc5c887e323f6e0a44be5659d98cbb07e2897221f8c219702f903e5b074d22c6df764f9143a94148913f63e671dff3eff4291219707e0e17c81f6983a6929beb0e5058d8305d17cc05f145f5052244ff010c01d34beef4355219840cc0cb127de81d4a0c7485e90643039d81dac07fc074faf9147de884307de104307da722071e5f818b977f4f81874fc2c7df7642c7c7dce0c6746138185517d47c0c18cc86aa433081980890cdf28200c11c10d920de7047f216780904159208dc88de4200a119441288415436422a181076ea6e0b48ba3608e08a464b242216810bc3e41033021989198e8cce4330833180cc80ccf03348335c19ec0689035101a900d540cd606a3819d01abc069e0905049a828ea0c16460ba2fd83be03dc51f3683bfd1fdc079a07fd81f401ffc0fda43d623d197cce3e575f2b2f318135e0d6f036301b541bbc0e0f1f3f214d414bc050002810f41438aa3d8507bf21ed97d10089e443d223fc11fc8b4e0225015c909a48a96054b896e846fa16c50884088e42692123012b6101f0e65a17202fa41005148cbac74237214c014cc100e438c21c650d6806b6036c036dc346604154543021f9f30414890c7284fe1dfd882c4753817d20a4484fe07f70f9891adef95e09f02101612505b24b6f05bb40b8a85ce131f3e417c8b0e07038d04038e27c1c69f234f34d798c100e438c21c690d680d6f06ed8383de5e424dc0aa08ddb46ef21ad01ade071808073c9f8b24233392c544256152e154a0a448ffa432e0e06ca33c11c1148c863a465f8f4c87c2285040284014241cb4072e03af01e240f8207c207cb81f300f9c0f9e03e2a3bb90af4093705038f3b80a708a464b2421981198e8cce433081990199e06a406af01a7824d4147508430305d0f4cbdc504d78f3a8523216c97c0c8b8702e2039f81dbc07ec477f215e8126ef4420af20a4642d9218e97b2885c205c3017a40bd80bda05ed817b81cec073c03b603e580fb407fc07eb23bed126e0a07042b8f7b146da335e79ec100608e08a464b242216810bc066043312331d199c8661066301990199e067e068781a240d480cd6033a033ec1abc069e0905049a828ea11c60f1c278c11eae89760ef8089202d483dc41ee281e85135e1d9408701daa9ea406398200a13707b68089e421c0f3d0082a8449054b815c10dec8dee435a01ad80d8806c9797f08df4291218e5112e088e4238812307b500a5b4324031e979fc14460a448a464527013e809700f7b425f04071147407a146b7826bc0a24433e1ace8d6e435a035bc0e0406ca2091104616bf04014523216c97afe8a7a053d81cc40ec20fa743bc224dc793e8d6f06ef0215c2a841bd91bdc86b4035b01c080e32713e148cbd76429a024dc1d4e0772072384111785a1b2a080285b25e900f511094004a10392839380f100f1603ca03cbc1e36bd050238218e52c90885e03302331d199c866103320333c0cd20cd70352019d01abc069e0905049a828ea10950f1c278c11e0c8bf60e2a8f51d0884044a044f223f911fe087a5e7f11e485232134114be269a148cbd37439a2391d140e08577a2305b2470781c584012b2ec062b0521c31c4291979e0b3b319760215de69c11c1148c863a42ca816581cde0ecf03c803eb80fe807f603f423bdd0af40a0705ad21c0979d8381e08028470452322098104e08a7022a023dc0ed80ede03b223a9d0af40a070afc08da9d4abcd48503877a50e288716435a035bc1ace0e0719ff016c10b3c779e1b6c8db7435a01ad80e0406c9038cba9e82d8a3059182e8bf728ef0a860a4322a9950fc363a082aa2482d491486454301b1521962b1e0ef48a0778730dcf4374a1ad01ade0d6719ff3cd49e6b811c10d940e0702d822d7d0b3c08fe4ef3812440c70846e461da1b150d6c1c420bc81e6643643bfe1ade0711038b3ccd86ef33d582bd0cecc793ebcc606b783779e5e430ec31c429190c74865e065d064482d8242b42b2c35b923868d6f036501c68692042f2797c291a797a291a0a00881e0a04e746080285b24553215490a840a861a4505c58238235b923868d6f05a701b287886a12011fd047059ff235b923868d6f02d302d39e204f26c7d343399391a8661390933fe42bcbc3f862b148783650381c0e343a9d217905225e322f1947926865c07df21d2978701f460e9487d1442b810c079188eef48e2343187df210c0654e052245232e6401e7689af07a7213f878fc3c7f458d87d49e333c7d9e313c329e3daf1303ea4237d0c728c7a46ada1ab90cc20cc6068781aa819be0698069b8319d2e343c6a423881185a36447450a2284dc026f30868f1190339e23074a9e2d074a9d63bbfd831ca1a491a4c8661066301a900d5cf1462f8e305e788cf16208603bbe0fa28579042b8f1091ade0dde19eabc4f860b279e060bcca9c08603ac71ddf059806138f121242c2bea0be405980ab504300777a2c983e8c4ab031d4381c23def0ee0d94ea5a1adc91c346b7816987502437a126e15b769130a46442b810c01dde893702bcbae0822282ff82b4c2919140e32c41c8f0d6f06ef0215d9eac5920743410016a5a16c623181a92257a403a0be0c876526c8bdf3c711e3842f9018e5198eac674f182199017ee78fe182e85f002f91e05982cb27782002237d0a448fff04070203c08100434021a810d810dc086f047781c840e4a0e5a072f839b80e708e76073d81008080808e6026b3bf5982cb2458f56852282d8a18e516cc0b8e05ffa327c3184291910ae3b3a1df8224dddc1cefad1c7e8430039922c987234148977ce8a5a1816926a829122919778885350807232fc0e30871a471ba39fd0d680d6f06bb013f80d880d971dc1a14897626846e510381aa91aae88bb175b839590cc20664071faea903e0606850336013c50a4a227a56e43ba803992eef81cfeb43177070522462f013f87754aeb7776d095e05fd05ea860b42919754822fa5dc0872111c9e866104d7833fc0d380728483689979dc10eb1c723429190b628639427c0ee100b74869c469da19840cc806a4035503578182e8c165dc3039fd3e08bb8e063d2327c1c7e843007232140875401ca60c728646031822919163c0e4642800311872b42919140eee0e76fa0e4642180e3f82912287c66428be636550a4642340281c0a000502073fa39590e5284b00311018e51ffe3b5f4330833d80d180d1f034c81a880d4806aa0e65a305d0c60b4d204a3819180a82059c055b05f4829121a141ab63b42430a018c11aac8d574356233180cc80666068d01a580cd806a60334019f0182e84314e65a17c8113c854002928277913740735575b9e3c8291218e518f49e27428d02fdc620a8b0609e305224523216c516cc0e3f421801cc91c8c893705930eb7c28b2089e452d014940a500a56060baea980d4886a543532393d0cc20cc60332033fc0d040d5b034201ac419ee0d571d898ec050af40e675380229f839ac29190a6a100e465f81c610e348e37473fa1ad01ade0d760362035b81b2e08de5adf8881c5d6ecabe148cbae0073faebd10a000502072b21ca5094c061604dfa732d13b418c2148cbac744d781ca13a72915002652192518ce896f025702cbc1cac9d13085e25a65163609bf06b787fb0813ceb3052341489148c85b142e402e380be00bdf0733a15e875a4865a032e0eb3073fceb390a448a46465fbaca85232eb2d140ed0c60a448e7f427f0baddd634c16590e41489148c86394633a6e783c8086aa46aba780c39968c9e08af819840cc8067a068d834bc0cd806a604b3a1524113c8c164275018800a5006521d27214080e529cb342760b0e82f881290e32416c53e0885d505d71c7d9a6907359d491c7a82d82d2405afc191831841ad01bcc2b1e16be85a605a70ea0447f435bc1c0e071a389f0a465d45014e108e08a46431d21458090c47c60c748dcf437521ad01aec0718038281911167c16c237c418ea0c4ad36608e08a46431d22b9c454822b503a2214e1608205760237223790f188f1b4483816c1217887024703235bc0d6806b606c3837780df206fc037281bd80e300e3a0467a2bd80a42864442d201528162c855042a9218d03a9e855e056f2133856fc19d10cc80cc765892e88201d04ae0f5904004291216c50acc3a39449d024ec127c0785428d0148909f404b9431ca33d919ee8661033201a140d4c1c7413bd05225ce8214900a448a465cfda17f87444ba26182ca14c87452b4ad15a401ee509f23d7e73c2852244fbb09282912e7c913ee04f973bd0a465d09a32fc201c8718438d238dd0d680d6f06bb01b101adc0d97046f2d6fceb6c148973fa3a0a44fb813e41f9c87b642bc81895d01c14891efc89fa03dca3d690af20c3f1744a168816be9040038121ad1845cd2b473be1ee6148cb9df03d22e7c173e430594299026bc71bead2e148c8cbf73c3047042912291973c48cbf080723df90e348e3744fd035bc1aec228006cb88fe9cf005f207bf4d2b43dcc13e829142919197e100e43db21c610e348e37435a035bc1aec06c406b70365c6b7e237a080084704291229190b62b952429d029d814ee053c072f03af816ce07b8428d0e5a01e9cb9781cc7214c80e9489af079dae6401f4c85780e2a81894733c39a6047f22d38220a104008fe223796b7e08bb07af2d4e00a18120a731708df447f8167808f090bc5a9c235bc1176d24a08e08522448781254168c08bf047f288f16a62b8df0697a3d790cc2050c38e7087705f3a700982c8c9dd695a1f4611be8522452da1a250d148d174330833180ccc066a06730351819b40d4e1a78a11e1182e8876021d05f48523232fc201c8fbe438c21c691c6e86b406b7835d80d880d6e06cb823796b7e0455610d08df4291240cd0d488d4e46a7a19840ccc0ccf0673033e81a2e0cdb03a52482814b6b8334222011e1143c04ba02571c7282002237d0a448a4642d8ad6406c6234ee1b8a214c8709488ff1c568e435206685fe051b842440d4886a546a7211e10cc20cc60333033e80d040685034e033780d080d171c89816e9723c0a5b42448d5313a4084ba44bd017c471be04ae0e8983d693a3c34c844dfa186023c4841908b30e8f43128237d0a44ae8942468245c6a98b4d9425d2143026cc237d1d1e862402588ba25091a748211be85225c530537d08f0897a028e0e3286a7e38df0747214303a120a5b42450251c1d1e840042d8ae38d0cc20cf6033f01a880d481ccb460b2305d084804b005f3816e91a748d3b434f233180cc80ccf06a3833ec199c1e283c1f05b1434e016e90c48b1be0802863a445b023790d8886c5435a01ad80dbc071806bf036680dc009b7032222739167c16994487215e0083c11060c7485f1060ba1a910d4a86610663033e819fc09761a6303a39116c08de436221b150d6806b6036f01c601b3406e004db81911139c8b3e04a302439087025fe11be85225c2e0e29824140478428e38a086732d4190cc205c603520e1e060bc148970f635061a9f8dfad14b6b88643128100111beb6ab45fb830593c602e8943522353d091a091703308333c0d0a0cdb0278a227912cc78a20a448a4643d22dfc1135e057802cf03cdd2d32850c045b0f5a82e30e1e07036305e0c748bde02f8817c0703c857802cf076280b6090bc4b4ca1c091c0c8d6f022d022d80d6806b6037601c440e300de7071d019110aca864e42a2ad0c461d4237d0a449033451b842440d488d4e46a7a482808f0866103330333c08880cfa068b8336c7066296e080085225bb98df317032b81a1c18240cd212210950352235391a9e920a033081998199e0cfa068b8336c14b6b833444396469aa62227912f612ea08e085225c0d8305d0be205f01c0f215e038aa08fe448782d38208008de422a8dce1125c36c46e8b0a46479fa26bc3d4c8db43524dd402914237d0a44b50609050e0490a38376708f1047042d8adfa46fd6890f047f21b216a0e06b4036201c0808dc88bb1bf82e004182c8bf76d550639435221a990cc20664034101a145cfc8d5702d10194016beb4d942bc813651f9cb4d20fc30a4643d221ee9135e227b1e6f08df5bb50478846fa16c50c7290334352219840d0a069c173f216e90b4406501bed2243c6edc11e208e088fe5a6821b211ade06b4036301c0808dc8b5f445d815e40f7284b109e3379d1a8337c982141dea846fa14890b628e8f43a9214680c4037b44819a17f80d48ae894330819a80d0a069c0350016e9096204f1448bb52e82382537d12f437aa060ba8ba90af01c55047f2243dacf416c50d488661074ba1a140d382e7e42bc816e90b4411fc4258022ec278c10010a4485b145b303a3d0a3437840a6fa17c4182e9e38025201a910d4a86a64330833180cc80cfa067f033dc12ec097f4e65a20b8e75440cd0bfc06a44353219840cc8068206ab83a3d0ea4862003182896d5d128616026c82c18e72cd2b41d2eb75c1b55a2fdd025c237d08e237670b24816c56a3636ca3be505224523218e50a340a37065301e91182c89af1a86a10e879bc14890b8c3652046f211b908aa08bb1b9ba243c6e70892e1ba7a28ddb934db106e8a9033435221ee50cc20625034101a1409b2d366148cb6ca060ba17c00be2373c44d781ea56e743d1e1e7e8f3642bc04414c07cdb9446fc11c10c7488fe436421b291b2e86b406b7835d80e0410b9471b81911192c0c3602d72169183cc1489148c8639452381468194c07a4460b226bc0d4886a5479ba1984198c05f10252033e819fc75b211be8522431cac16464eeb4ad1b4f03a5d6dae85c61b290237908aa37024292832980a3836b76d5b08df423821489148cb6ec4238824b86d9436c402c08305d6cfa85f002f88db8c11fc8a3e194ca15e00f609d7c0e49308b846fa11c10b02367d5b71823f9121e047858c10674831d21b210d948d97435a035bc1aec0dcf0381042e51c6e36a90c8908df42912d418241436d0023c21471b674237d08e2d4ae11be847845a30d3fdb55c237d0a448d4e5a86a1998090071ee0a4485b142868296d0d148d174663019980d080d4e060ba1720171c271a0a448639451781468194c3299460b215e06a1a88760f750c1649c6047882d8ada842dd429190c748c96064b830d80b5c853842d2324f834f2333c199c59220a4484c80819a17f8146e10910352235390cc206660335033e80d3806a0068b8237d0b6285811b3e816e9188e34ff45a3011e16d060e8f4258b52e82912482814b687b9450f012c4e9d416c516cc05c61b290237908dc8455045d8d9800f4886251b3821985b33411c10d0406851a6ca136509b8307942480ca650af21ea20d480c1742f801ea50af034310f5105224819a17f8146e1091084a81a910d4a8661066301a080d0a06846c7f04ae09e3047042d9218e90d8886c646c7a1ad01ade0d76036401c180e300e070717823f90b8a864445a707b9d5a6c592011be8e9a4747a189444788b46023c2d8d009b204ae13bd05224e8f0143598d4100111be8a4642d8a16c90a600a660537032fc197c100e438c21c650e348e36471baba200d6806b606b781ae41aec06c0036201b600e180d8606db837b81adc0e0f06d78365c11bc846e422a822ec6b7e35c145b3017180b8ab5d41aff21148114c08060202811c808e82e92697f05225af1a40cd146e1091035221a991a9c86610332019980d380d57068b8d7b01d348752458db2e182912d3f5241408ff052da22e90a1a0a1e0b830f36829123d1d0e8c87a443d621ea9185c051a031282c6c0c6086aa535b219840a1aacb60802847042d92301c0c021a33020aa233d107e083b05a70247c09a284d244bba2ef8131e857242bc05f89a830d67dadf487142384237d08e0852242d8a18e56b4235a34819a17f8146e06a4433081a700d402e7e42dd21940168c0478447f823f9301e08ba420b047190a9004b20bb107ac5acd87aa82640d665acf4ba48fcecd6681d348752458da2fa8905359282912243c0a380b4610692b9f9488a68ce11beb52b08f10400446fa29190b648435021b021b8080404751aa601ca16aa2356242980299814dc0cbf065f040391cfe8718438ca1c690d6806b606b781b101bb60d8606db835b81c1e08de42372d5ac0b8a85c66a8f04014300868cc082a88cf42100badc2f2485792dbd3552471fad57856e4d5560a448a4644d78393d0be204a40a2c871910a50227a60b232775a1887329aa5073282d20ba20201c2b723ce1324f6533103348da1d3982bc8d0c41cfeaeb745f5063a480e24819116c0d6f0b4ca1c6890c416c50d128d174330819980d380d4e3be50ce64673a1984198c06a4034c030590c728c9f03290b0f9a798400849d024ec25cc10010b62b51b02dd22fdc188e0c164f1801a916a1a8661021c81a80102e8548021205d8846fa14890c72869c469d21984198c0cd7034481a9019ac0c165a78a3298aeac1a911a9e86610667819a819b6d3c60af071560b628ce6433a219840cc806a4069d9df285fb8311d11e4237d0a4490910819a28dc08f0920a035222d18088849920bb091a63a410400444f221184474100111be840902050114008a20452045301d541d7e08060202811c808e834db07532215c697e858e0ecb34d7042bb4bf8291214684efcd3455d24876259ff215e4adbc30b83184d2b9749411c10c7486ca070381c6811fc92180b5d06b40e2905b15a6009be8291217c4129c050c38c90522426b34bf82e504e082912291969660ea65a5a8d2d1197e0edf44ff07c058f74d2442914518da47414896956348e427f03b7d0ec4857968631486348705224523216c50cb40cbf080727e751dbe8718438d238dd16cc04fe035a035bc1aec1e404f8181b101b2e1c8006332881c0d549d501d6d06c608dd0a57680f047059d4063a95a8348b847f2118820acd2203b2c2a6c20accff9a18c1489148c85b147ff8d00c6808336f5a37a32d80cb8126a476fa1ab91abc8a070663019900d300d37069d816e9174c3467599a81758f3f4215c68cc34520ec5063947ff816190b088650168f33330b0d0a4642d8a281c0a041f9d476fa1d65185c0c674355235590cc20cc6034e01a100d2c069a06a3016e94c9013820b62b431076fad0f00b74b424034e234e91a7686610663019900d4806aa034701a601a6e0d5e0633a31990a920c3f39e50ba61a0b219840d0a0d2f069b03ffc0c42333502c2a7b945a3c11c12bf015e519eaa237908dc8d6f03650381c21788b5f44838124447f416c50b74869c433081a300d2a0699035503ffc3e088c6742ba0309c0a80467a0b628678067b01aa818ce8c66461702eb8174e1ccb599904a982a602a680b8a8a87082b0522452d0d0009354cfe0523416c516cc05c667f70d5b48d41d548200a10c810cc1056148c885719fba24dd9b7c16c567c20eb659c121a711a768661033201a540d540d5e09350cf950b92076246338cef1676c3b7e148c91f3076fa14059c34291909d4076259d283b7d676c33bc19e9a281c671e33d146b78383c0e2ccbd21d4c843066510e07085e22d7d165e05a2057dacdb50d2a869659d981984198c0ec7468d834bc0d4a05f002c221821182e8acf0a9305b2429f029f82dbc0ec759d985c5852325795140ecdbe08e0863a43832383d0d680d6f038101b280e3410bc45afa1678167610bd11fd052247ff819702e348c460355235590cc20cc60342834bc1a6c069604efa16150b0c91f3428d02d1d159c46ce094805f1172f052245232197024d48edf46ada281c0cc20695057da2bf9165e0612219b0522452323ad966e8865c052d049a91dbe8d5b4280819840ce01d5459aa876285232cd1114ce076259b203a9908601d060b6485c5597605b790aa4853e054702bed562c16120b62b355076fa185465c28d56466301a5823e6857e45cb02cbc346e10bc48fe87598200a11c10b6495f80af2856dc11bc846e446301190082a845a0210023f92dbc06ca49b805c5852321d0508600ea643b12140060b21de7086f2c9dd1ade15e50707829190a02cbd2151e1ed0430f1ec7834601a540d3206a403042305917ce0be60e800150057dc1489662c8496024a01d059914cbb02a9438fd98cc2f9826041715150e7ac60b6284b004b7816e90c30271a0e90085b042f908583a083a780800885b042f838fc0e900e8f440bacb08117c066043312331d0cca86610663019900ccc06700344834f80d480686034c0351c1abc0d060235249a808ac08ae0842a136596ec16c965d82009431c21549154c8bbb02e885c58a4485b28291216c50c7286260312816e918f484a6030c014384e3416c518cc8c67431092198291216c50c7295db5963814640960096f04efa296d0b748625063d232380c901036430422e5d17fe85680567815f02c2414890a3004ae3cd30400442d9cdb820021a79199e085b042f94be82d9218e918ac062902e2a18683224237d1f0c076203990478874f03a1ca3ac2c6c163c3bda0e6a8729472b230b8188c18c6199c44860bc81ffa08603bfe0bc83efa0bc81d4a0a448f1703b101cc81d2e8f5f43dca1ea109f80518025705c54278c11c1148c9de7086f235bc1adc06c103630389c11bc846e592ea100508e0863a51572c9e5118e180f04630124411748b5f441d838190d6c06e4193d231ec192e2b4d0c5d1dd2145d047051ee88fe82912c87064a08ae7086f235bc1adc06c103630237908dc8fce432e0c9a02238c98208e08a464297012401d2e88fe42bb043e83f0411c1148cb25b029c25c48e47411c15df00fc703e881f940ec4073211ee823f9440e090f644b32451f9d04704523228f8147408fe436421ad00d8808de583c846e8291219700ec407e50be403c5c0a4484d6646f06394633a31993ab68614061f91b587c30bbe00fa204705911a3f1c0e6405780e2a8437911fc8d6f0487844140d8206c6110382379301e2319117507e147e381f812f8e256e060ba17c917d4100111be852258e72102408140450022881148114c08ee03b503b6808e40474076fa197063da074159038c7ec3b2c2b9c0aec10de4763a35bc1adc06c606ef0383c1c4e08de586f046e8291226b85d2431ef4f7da5f1c1aac91b3081b0305d198c05f023432e920f818c66823821489148c863a4295029583e1c89fa04fb835bc0eb28eb643650367c0dd2071a086f223f915ce057a03a0a231814760ec7429c21448144e0eaf43222ba31169e86c60a4485b1431cac6b50c1a060e060f01ff90cb807f04200a15e421bc8d6f058d835b80d8c06ec06ef0383c1c4e0c5f446f211b961bc06aa445d8c2610cc20420069781541151c161a0af210de46b7835b81b0e06c60376037781c1e0e27046f211b908aa30de0200a14890b64b098420b020ec107e08b70210075b42dbc16ed02a827a480b8a8a8e18360171822383180188fa19701ff40799073f83ef80ea4926a46af21990198e59220a44b17d432e317b87ed215d83a9411c10c74b086183f074b0627e30794487812442e248a17183721ad00de0071802aa8892117ec314158ae2c5781cce07b043a62c569163617030322871843d4c15d81c7ec5421f9e85761d350522431cac5400f60b09403a622c6c18cea6b64e6b15e6846fa15d81d1c8b1b0e30030b82e3497c7023c235590c108599066302abc0d2c16021d1e85760f750a4650dea1b2147ba06b40ecf8c228131e0dcf0381014e10b608b5f4517847b9165e05a203228c4804dca8661034601a540d4806085175215d81f9eb09402a002c6c2c04c418ea64291961c4b086183f074b06206a1bd43642365947ba06b4035c8c2281b9e070206d7812f00a708b5f51e9a28bc23dc85a203228c41516365172182c91b44dcb04004238216c560f28491048f85c4960dc86b4037801bd80aaa057145fb030593c6006a44353219840cc8069c03500355c0b74b0e643110c39018ccaeb7102f0f76458d97c78311025982ec43fe80f320e7f07df30c48200a11c13d241c55047f2881c09220490023105c4916be841543812381910760420088501ad00d6c16ed02a82316c1bce0ac7488d02b68e5c410050b648fda584c210301076083f045b810800f6c96de0b7687a480b8a85c603a921489614ca1bd51ee8767c6114098f03d623d1910ee0be704a3851c00a18478e08e08a464467a316c4096a27b0248812402e248bf607a32c1b90a2a06b43971040142d9210550854baba1f9e8c2e0f610522427d0f7e88fca3de95d2806a64623122591190470823822919118c0a3a234b040042d8a14e80a7807d447af230b8163696e61fbc91f947b3aba50185c467208028470447f21b210d9286b4035b01b001b0c08ba420608cf86fd01c0982e414891f3e87c6432e02c6d2be412c0f744237d0a44863942828283c1f3e874843e221e710cb8c16a0b5ca03f0c7508774fe304704291218e508f208ff17c5232d8196e065c02948295c5f32b03e076f83e7c0ffc0ffa03cc839fc1f7c0c7a46af21990198e839e148ca2a4116c853897cd215e45fa20fc7180e8c0a40fa20f1703f2818e51f0c0732063d235790cc80cc70b240e9786ada198419ae089e1c7f04004204810281db4103943aca356d1abc866103320341c1a76c016116c08de436221b150d8c8d8f57fba1ad00d6c0d6f06bb035fc0dac06de037801bd80e3006d1037001c340e2006e90703838bd7f5c11c10b6285b24e6d274c90c2405ca02dd22e980b8aaff7046f21168120caa6e0d8886c543632363d0d6806b606b7835d80e300e3a0703838bd7ed41005148c863a460382898186c0c37029c283750c88859e02d489dac57f685f8025e0103117bc16c90c74ab4d0637217155f40108a169a0753c3224100508e08a46431d21c191c1c8e0f43842b8140d6806b606b7835d80d8806d0036c0373c0e04071406db81b981c4c0dae035d0237908dc845a045b0241c120c0482020aaaa6c0b5ca0dd429c21190085006580ef22192815ac22e844bba25684c7c1da80eb29d324e3290398238229190c748486028b048a82d748a91613c3ffc1fde07f9039c01da00f2207c807d7849a91abc86640663a1b991520b09c5dc83f3a08e085224523218e95dfa8a17029702418090c0a26028a014580908247b046f21b110d8a86c646c72363d0d6806b606b781ae41aec0d6706db01b780dc40706038c035dc1bce071007038377c1c5e09b60322232785e02af5e426a826b83a2c10050a4485b247ff8bce515ce22a4039c01da00f900f6643a729a400fd2ae83454301508082a87ee42e2a30ec152e2b4d0300015491fec9d6d02ed02edc185c099f027a8bc081eac87bc4633a146135b4bcd45e488fff179187c88291218e91ffe07f943d121ed5454885ae42bd019581faea04405f381ff90fe089fa058d9d789791215e5152410050b648fff07f781da00f220faf03d023d995e1ea0444627817150bcc063842e8817480aa284213d63052242d8a3ffc1fec89fa178109ae53c808d5745b30199045f486a6244d0fff5d1d0fff07e3216982d7476c42d94b0ad5ce6058117482bbdc2db43f3a08e08a4657762241c11bc86c4436321ad01ade07180374aec482bc82919456a05b0429c21c090d6807185d87040142382291915ce22b50a79014e145b208de423721168116c0907020aa42f10b60842a0214035bc0e048e064376037781c1e0711035a01ad80dac0db6037281bd80e30ba6e0a70840142382ba5411bc846e422d022d8120e2e9a1598210a80850bad61cfe8b1b0e6b05b25755815e421788d6f0376037780aa4855045cd854682bd042f10b608d6f0381238190dd80dde070781c440d6806b6036b036d80dca06f6071d24b38523218e9204e851e06b7a47c82bca2d987fd22c6c7ef43b7d16361d961ffe0ff6458d87ee82a50b1685f3821dc28b2227a48fe18e60e30a006435a011940d8811ba2dda15960b628639430681838318416c50c72869c06ad81ac80b748c7a45fb819514dca06251efd04014523216c90c748fff166483fbc0ff2073803b401e440f900faf088e0b4145a562dfc57028b9145c988c7b0314031bd18dc8b9a02e2a8884176c0538432c0b948082a84653ce906b5435c21ad80d720df7037d133082d92b0f55c120c6f463722e685c7c1716080287144717a1ad01aec0d6706c7902982d9218e9569a8c6f4325030d8176e0bb602ec8b8c50d6806c41715289f8200a359c0df00df6020aa2bd808ca2c5e0802847045232237908dc8482023281198082a8d67435aa35b90d7086b4035b035bc0d7206d0036c0373c1b6e06e606fb836b80df4095a029c22bd8131e0521458b225dc15ae13420b64862a14878b6082e2c1c191c1e8708435a035bc1aec06c4036501ae906ac10050b648fff16b50b0f55b4e8b7616f1a1c510e2a8e2e4717a1ad00d6c06b906bb0359c1bae0ddf06c78105508dc842a07e321795495414890b64863a47ff8ad350c24064a061b03d991f8c85e50637a31580bb80bbb03de213e45b9686c546c721ad80d720dd706efa92a8200a11c111bc846e422a812085660842816e0a2b9d43ec29195b62055246eda1bb91bbc86b4035b035bc0dac0db6037281b440db206e914c5853896d4a1ad00de006f606ff816a015de055515cd0dd606eda9298200a11c10a4485b2431d23ffc5b002d8202e2a1c191c1c8708435a01ad81aec06c4036801b601c4c06ba046f211b9082a8455045b0120808c80f66431701ef109f2074e4637218480c94095a04c7a9a8830d0a9fc637410050b648fff038a21c551c5ca90f035a01ad80d7220ca106181c181c740ddf0237210550b8a912402150186851e4193a08028a46431d23ffc18f62d57438a21c590d680d6f06b381c180dd20415429c21088147e0f56546528e4969701005148c85b2431d23ffc5a6808de4237222d81f8cad3f42f3031bd0c708cae0314817440a70ab304374a10a81ade0dde0aa30a4642d9218e90b8a8706435a0373c1c3e0538461d832b8637429190c7486c65065235bc195c433e1ffe0c4f14b98c6f8200a11c1148c8907046f21b110d8c8d8f435a035bc1aec0d67037c037d80e0c0712038c01ba41c5e0415429c2b3550b64863a47ff811945a180644557901715504e3f1a0b64863a46570196041948c6f45db058c8523216c90c74845a046f21b110d8a86c646c7a1ad00d6c0d6f06bb01be01bec0706038901c601aee0d9a0374838bc0a70acde566f8243959c68c960322232b80cb020ca4637a2ed8998416c90c70ab4d166505c587ffacdb87ff8b354121c843e043d81fa50e9c87a05348227b831d23ffc502c063a47ff81911192c0c6e55a6818b950923f1a0b9c49d608028a4642d9218e9584e8ae7164c2103008b408de436221b150d8c8d8f435a01ad81ade0d7606bf81bc00dec0706038c036680dc00e3a0374838bc0a70abfb032222cf857b8090e42e2a10f8174c111c15dd084800ec407d1039903f1c0fca0f8603f023a5d58ce5922148c863a554d8b1c918f62a69462788884452a8538445b028fc0cb008de436221b150d8c8d8f435a01ad81ade0d76036b01b780e3006d1036c81b800e1a07100703883751c5e04bc140a216784e0e110d45ef05225633226b961bc16c50c72868506ad81ac809e28c7a42ea86548ae385b18200a16c9180e2c5002e2a1c191c1c8e0f4384215e40d6806b606b7835d80d88070a038a038980d9406ba046f2aa7c23742e9856e82c3748e20adc056a026eb08f9015e056e405b14b24233393c708ccf034f016e90be09c72094c13860c748644547121c6956908d6f204f05791d2f052242940125411be8639423c228381efe07ca07adaac504df414895024aa28426b2c21852328ad454b28538422d08b6446f41005148c863a55ce2103008b408de436221b150d8c8d8f435a01ad81ade0d7606bf8369c0dac0db6037281bc00dec0706038c036680dc00e3a03748381c1c5e0538516ca2b9c57742bfb0322284800fcaafb2148c85b2431d231ec54d28c4f032c032bc147e20dd4637a1678176c0555044b0ae682d9218e90c888645059f016b9121c8438021f021ec12ee2bdc02e2a84801f8e07d157b5061a0845064e85d30ad35186c212007c301489148c8639509002b5c15ac0f3e47afa1f8157868be704a3814303bf40a3a08f1231e90bfc1ea20b6485214268217783ace31be0b648c560637a2edc4f741001080285b1431d224e81276049e078703c980f2c2ba8032222cf8121c9b35020f03c1d186c13a6148c85b2431d231ec54d28a3f106ea2dd82db2078242cf072603c0411c1148c863a552ca2b9c55362b79463d8a9a5189e2221114aa14e1116c051e051f823790d8886c5436321ad00d6c0d6f036b01b780da206d9037001c3441ba84bc04db812140b3c276429fb2ab445d30ac2911762b7343cb2aef95b8a15e43994adbd0af21f9608028a4655aea409d18ac046406b7810550dd22021029c228e81f8e07d107c301d881d2ea9ef0f5105b155a40a3890c8a2b5142db01da823f286a44330819802c903a7a569e85790ec511f208e22b4c885a85b2959da148909f404fc1eb5063a445b023790d8886c5435a01ad80dbc07180370026dc0c888c3609d12b3902bc87b982bc851790c729dfa063d21894565a866115880e978200a10552354233e11be8522467301a14564a847844af81464278c237d0a44863946730346c1a5e0d5b0359011e118f4851905a301951161c8bfb0a930d2f433086958200216c5094c04a5205d05b143520305d2c9085f00a398cce8200a29190c74846e436221b190d680d6f06b3835e80dca071803748381c082a8644429c22cf80b5c854e056b82159243a04b40a430af6031502a7858bc10010a448a4642d8a18e50c74893a049d81278127c072403aa03c381e4c0807156381e15557888bb023721b110d8c86b406b781c600dd20644429c21914145e04fa025ca33d919ee8661033201a141ab606a60aeb09de85232409d1ade0dae036d01ba40a708a3a025e01e0937c03a1e11be8522427d012e519ec8661067301a14fd6c10050b648c0702e2a1c191c1c8e0f438421ad00d6c0d6f06bb01b100e140714071301b280d7408de423728154412804154232018b917cc29190b648b7615348a3610c340b3e1538014e154fe0c6e506507b050e28846e46b781ad00d940dae036e037381c0e0e3b02d72753d15ac05f604bba2e49487842280c9c934e038e238e91c7686b4035b035bc0d90071203628881c5222237a0dd086e9435b035bc1c74071608451d4f8238229190c748c7b1130a32b80cac05384374a1ba91ade0d76036301c1411bc89070b5d04014238229190b64863a4ec508ad42d480538420aa8b6411bc846e445b0241c085004640232842f10b608d6f0381238190da40e0f03888389c0d6806b6036b036d80dca06d9151a22dd83d828cae0c5d05b2431d217152172895a0b8b21928131e0c7b04bb88ba10bb88b46080284704523216c91ffe0fef03fc81ce00ed0079103e403ebc223829e8029c2373d0dd086e9435a01ad81ade0d6706db01c180e300dd7038801b181bbc08de423721168116c0907020aa10a80e9ca9fa4573815d81f8c87e942a8215490a8405e50b8b05b2431d23ffc53dc8c7b0b8b22dd83d8286550d1983d5920d459220b64863a43222a48d16ec297e525904014238214891ffe286a422a81168116c0907024103d9952fa870647072383d0e1086b4035b035bc1aec06c4036801b601bb60e1f038a01c701b6e06e606f701c001c4c06ca06d701bc40d74046e420aa10a841280428023201ef10e9c84f914d122b9c0aec0fc643f4a15410aa485e514d2816a00a42862e02b922b7d18dc899b02af01848098c07a042860251d1b7c18e90cb00caf0ae505b2431d2a66516ec299c46571ebd9471218b80c34a40e0b64863a54c8a32b80c5ca8e254bf017714a0418e918dc8612061da31ec0c94052247ff82568131e07a044bb81430128e22e844e322fd80d089030182d0fff52e705b2431d2a32851e08c7b1491a2dd852c20fff14b9217947e34100518de8714438aa38b91c5e86b4035b01ae41aec0d6706eb8377c1b1e04154237210a9496410050b648c56031502eec0bb405dc14a9010551ace86b5435a01ad80d880d8645f1292e46b7836b80db406dc06e701bc41bde0701071d8a50008dc86c546c721ad80d720dd706efa92c8200a10a045d08977549c8442c0aaaa0960c74864a149a898f9493863984ad21b451b4c86b606bb01bb81bb4a4b20dd80dde07ff83f190aa48551457785468663a78c10cc80bfb3c7f05b242e2a18685206a90f084501939269c071c471d238ed0d6806b606b781b200e2406c50813811b9412818ba080287144717a1ad01aec0d6703890363c082a846e423281190317410050b648fff0f60a832841860c6e46b7811b9082a8e2e471d810a80d72112403272377c0b9805511f8d04014523218e91ffe28e2451f832b81eac8fc6501081055084411c6442f074e82d9218e90c88a8d8438c21c6916ec06b406b78387cb8b410050c748644438c21c650e3486b4035b035bc0d880e2606b70409c51567b061ffe0ae7144f83f190b64863a545ea179451528cae05dd81911262c154a080285b2431d217150bcc28a94657019110e308719438d21ad00d6c0d6f0362038981adc1027023727b3c3174100540880c6f5010811b91c5c8415421501ae41bbe154a080285b2431d23ffc18f60fc65447a1c711c7486b4035b0359c0e2a041554138a1f42e2c10050b64a88302e2a179450fa041546b3a80850d680bbb06ed855282f30a09d22480e2e455321ae46efc10050b648a9b02f2815491bb68ddf435a01ae40dec0dff06c7038b808dc8c6f4232810a00bb805a80ae505b2431d23ffc11bc86c44362a36391b1e86b4035b01ae41aec0706038c036680db20dd7071d0377c1c5e284c457383f1940888cae03222a09c0b8a8bbb02ed0552831d2a060508c19120b64a044541394788238216c90c748fff141a21214167e0c96032601fa518dc863842ed017150b9c098f03d0289ec3a7410050b64890e540ca8111504e05c545dd817680aa485515410820f82a3418680bcc18e20b64862a02ee016a0573416c90ac205620327218680c6805c545dd855187ff8fc6831d23ffc195c20441f8d04e8493309b785232991c11bc86c44362a1b191b1c86b4035b035bc0d720d67036b01b780dec06f806fb037fc0e0c071806bb836680db206e006eb81c401c7406e906ef814e1145e27ee4be4270b85f38305d23c01302080085b147ff89f751274093b024f024f80e480754078701e451e4c07960403816d0389c1e66080285b2431d23ffc4e16a75e07f781fe40e70076803e403ebc223827ad457389ab84d200f6647e321fa54f6e090e421f01055152e055242a822af80a840af602e2a17640bb40ade42b8219600b508428162f0a4642d9218e9167e0644428f026dc09d089ce42e9061c846fa16c50c748fff136f83d994eea0644432288be9391a0b6608d9811e13c80a79353b582cfc192c0f5643f721fa509d2861502f802518e90c100108028fff048727285087006610330033e81a3c271b03f4a21fc087c074e43d021055241405f102110305d28b208174352a2279129e0cc60222033f812ec25fe148c8fff064f01478147e1e4043de23d590c4404b12ce10a46431d228fc1474064444db83258274416c90c748c0702632261d0c985a6a0a44a2d9457381358238805b1431ca9d010c1a0c1f031e039e81db40c770ebc2319d17bc06aa46ab21984198c0660034409d1117ce05781faf07a2537e81d410a229ada23e426eb0523216c50c74a72a459f01911193c0a3f06570790116cc1f9d111788be918cc9c8446aba780c0cc206644dd505b144872837508700645117d22d9823661e404e50a19841a3c271b02bc015e43f04100111be8fff02f80305d4e0086a5443781551198c1e03034801a6818ce8aba430a859c87ff83fd945b285791f9d047042d92301c167c04851379a5a684c3c305d156e91bc0d4b04004200a9bcc121c887b020aa1088102e882f020c1a378238229190c748b3e024281911098c8a3f097905791f8f2369434e0356c0d4c10810e5105b1431ca1a701ab606b208c585ba829123ffc1fde07f903b401f201f5e267f02d8a18e91ffe26b943552355d0cc20664034e01a98182e8c16536022d980be005f10f2021fa50f408c9e043f81911167e243a148c863a47ff88be920da064508670f568633a31990c2c88be0a4486aa46aba19840cc80ce6068b0482852dc3ffc15ce22d907f781fe40e70076803e403ebc1f8ca681133f29a400fd287ee4200210050b648c2e022c0319d0d548661033009a38102e85c5421105b79150c10561ffe05760e9d04004200a16c91ffe05420553217380fdc8458040ba1088082a843e0843052247ff826b83a743ffc4cf68c2e0fdd0401446fa14890b648fff0633a1aa91aac8d574330833180cc80ce6034101a141a3c0692034e0356c0d640684034b01a681a2c06940353011e14ca485c602e2a5b790a7c07ee42c022cbc121c883e12ef215190a1c05561675052242d8a18e50b74a60b42870753018f48c3e05a3065493088522846fa11c10a4485b147ff8115408b408b60483812084b8e0fef03fc81ce00ed0079103e403ebc1fec8f6643f7227e8185c0c674355235591aae86610663019900cc00ce6067701a080d0a0d1e034901a701ab606b20342034680d2c069a06a3034580d2806a6023c2975d4bec05ba488e0982d0a1c050c08c1a74000be88aaf0b0108df4291216c50c728fff02702742409b4851903110296d09e2920a024481228175e05d508fa818210ca81e4115dd111c0291218e51ffe25de42940291c0a1c0c7a43a7210010b628fff02bb02ce80b008b96053f82d18346e88174af70136908c0247a0a448fff0270213690a320a5b4905074e87ff8974122380c1748d9840d80be0517e0800911c117d2305d39061d0a42f9078f1106c15020800852242d8a92a14b24259544fd096784b6e258d429d014f00fa88c2e0633a444857f414890b62863947ff81834183c0c1f063b81fc118ce8d5646aba33180cc80684034b01a680d4c04e0457f215f9149e0b3a45570156460bc14891fbc8c2e0633a355d0cc806a608fca26b874f41ed41ece0f5e4b1b040042d8a24e8127c1b240f1d252b0291215984ad6857802bc8961513f43d7e0a44a57512be095bc45f49f9d111781914468e837611be86394282828380f8c8f5b46171d2e92b803d7d0fc0861602f811b08291226b874bc1f850fc097c721c504014523216c90c74a2b50b52016c121789e92029c210550e048e0646b788b640d6806b606c381bb01bbc0e0f03888389c204e046e436b036d80dca06f0037b01c600db20de7071d089280850042a1259894e04a6c85c602e2a30e82130052143222180409a0857044bba442c2aac148913ee1ee61f0c05b2488e093093f3a0b761267088bc0e640c5b04bba47382002100511be85224523218e515ce22b50b52016c121788538420aa1c091c0c8d6f051788b640d6806b60376037781c1e0709070b01c441c4e1027023721b581b6c06e5037b01c601c7408bb0232810a40850042a127b092cc0f7289f7062305c690d54866103428277d141c0452088e24ed82d9217180b8aa4b30603842600a428c5a03009dfb925981cc811be852242d8a18e50f7289f7062305c690d548d5743308199019cc06820342834bc0d380d5b068b011e113be84f142dd21365175e0b0e424502d18203e31ea0b64909f4523218e90978899b051f815c10c8885554892017d82b2c16c50b64863a42e2a30e8174c109802dd219110d3886450ea7a19843a980bde23930a4642d9218e90aa0855251c2a2e6c0a8c8977425e228fcf1941005148c85b2431d23f390af222b50b52016c121788538420aa1c091c0c8d6f116c82a5c0d6806b60376037781c1e07110237215410aa486d606db01b940dec0718071d010a01736238542a32171518740977484c0442c32243059447811bd0d4921200c8904704523224180a2808de44bba1b110d681b5a0802852242d9218e5180e23b50ef3843791ade0d6e03608361c0d8c06d506ef0383c1c2c08de4237222ec4884840d05bd817004890079a516d22f380f1884fe03552355d0aa4a2fa433081990151c0c760e41834bc1a6c0d160e880b0e86372910d09ca22ea0cc20bf63fed1712454304014238229190c74a3f4120a05c483b3e08fe515081b210d928d974e2a83f390d6806b606bb03f691b9e070206db81b981bdc0e37029c22d7d0ea485a6032221914484223b7082b0401452321030082c16914b6d828e81e8c87ac45f3846e0238c8887253304014238229190a5c22ae11ee81d491f9c88fe51038603c09220462048f822e916be883b021001c091c0c96de035a01ad812dc0db6036c826784096a2de03d623d1928e041b608028470462f08f4d47ba08fe51038243c301e0491045d22d7d082c083b070325d890d6c1d6d036c81b9045f4a2de03228a2e831d21b211b2e86b406bb01c081c6e0b5f42d821698868c100508e08a46431d25c4811fc86c84364a365d0d6806b606bb0373c0e040db70373037b81c6e053845afa16980c888645117d28cf53ada901c0b35210a808508e16080284704523218e508f21d8a115208ad42d480538451788b6411bc846e422a81168116c090702d8242f10e048e0646b781ad00d6c0dde070781c581b6c06e5037b01b6446fc04155168810a80850238507e723a5d467a0f5f43f0a30b845f49c60063b04828d18416c90aa0855245cd81715213005d945d104014291216c9127e078443a22261c09f8078142860251c46d6079a463721848138c8d07433081980b2447c11232859220a44863a51a5a15e40af0234647e721f811ade06e9070381c6846b206444322813f917d411c10a448a46464f016980b5c8486029c21f850a3c07b944fb88be90be475c208e0a338047f21b291ade057902bc03f390fc0a33d063328be91aae85f22c19052244fb827e80f72901c1ebf052245232243c0af2057807e723a5d0fc0a326432288be913ee09fa03dca3d7d45008a3b051390d08523289e50a5c231846b7835b80d8206c6046f211b9301e08ba446301058bb14237d0c72863a438d038f845fc86444597816a4193c065945fb030590d4886a543308331819cc0d1e06ad81a4008f08554063d221d80be415720c748e07038d042f42d74789cf8242f3c637c233c237411c1148c863a42d721218120e0b3e029c2894c18768644425601478b06c1d1517ce1d3208028464021481340290c10051ace06c2020aa119044b4148608028420041f85bb4262c8a3c3cd418e90d8886c6482021ad01ade0658038c1be18200a11c10b64863a446f211b908b408b60483810550b6090bc423201c091ade06b406c381c440e2c1ec14364036d80dca0c6f5132a176444b40c7b0a4304704374a1ba91ade0d76036301c14ec5c1005454810de46b781b040d8c228d446f288e0081822ea08e08906024316998238218e911fc9de70364243e818dc86b406fd01c080b608c960b4304705111a35bc41ba8907111488de8291213f8633410050b64863a46b701b180e2207160f60a105511bc8c6e45bb0325d069c35b80d8c046e4c07823187ad42f9c3c70592208e08a464864889a51ade06c60237212400a7086e8437521ad81aec0dfb0382816842d7429190c7486e9038d1c9082d92898518dc8b76187704704f60a83281ade08de4483a0dd8ef985228200a237908dca0941069289280850134208e086c5436321ad81ade06d9070381319090a16ba08028429119f047045a7015e416be87024703a1ad01ade06f60363015c5123e11ba182c8654493386a482cd064982382237909ca0c6e438a21ad01ace06c80c0788fe830f07fac4056220b473b082c510641b151b1e86b606bb01c401c5e75920e2207163ac9040142382373d0dd086e9435a01ad81ade0d67036401c400d8c0716046f211b918dca0d3020aa118811fc88b6187716481d3f0a4650d5a14c04360881611bca1bd08dd0a4647ff882c443fc8fe6465f885387f741005148c85b247ff887b9094004a203c9232fc201c879a438ca31180d6c078646e304f58238229190b62863950db886f1197e100e438c21c691c6e86b406b7835d80d880d6e06cb8237908dc845510de885381efc8e7f03128189818f485ba434e234ed0cc20664068381a240d480674060ba19180c9021c303db2603c116c23fa0a4484f902702275c14b6920a0ea521ba08e10fff039c21b9904e902787ff859203a743ffc429c21774523232fc164c3f3a0884249a148c8fff03fd232fc429c3ffa0b6285b2431ca18e91ffe217b42e2019040ff4a17c03f3286300b74869c433081a90182e8c16464f831e90be407ec42bd079281ffc9de9438b2779d1ade059e070385b090c4877a40c423ffa08028470438a238bd0d680d7606b381b201b1e08de42372189842001efa164c1f9a42e28fff10ba885381fec85941f8d0522459302c9c42a63f3a08e0863a47ff885650b2a059603c803f990b5c8e0746b7885701eee901c03d9285781fdca0bc45d31ec18291227e8f81c31181fdca0090fc521524392882c42c901d1208f08519203f04fe3e070fff1070085341fec86213c9505b1431ca83c80b74869c469da19840cc80d07034481a900ce80c17460b22fd8193e212907e7231180f7285224523218e50c748c7a4f822191417cc09fa079f23d7d0a24101c46b781ba40e34486e0a44a11e023721b110d6806c8038c01c7841ec840a167c057921790470431ca83f941ee8c46073f831e94138064507ed215e838aa210c047f2124009221cb8484d0b5f846fa148911fe08b6023c21d490f6c87f2424a813e4ffac792505e44070eb6c231808c8824611bc86c4435a01b200e30071e107b0792905e41489188c0e7f1065875282d8a2e9c182c86a443308198041d486211cff062141cf0c2f028704e08b240752823822919118c051e047f2241829c482b0416220d61d2f0a46431d21ba41c0e071a029c243282d741cc8b2442379412811ba116e30ee08028470447f2233d08b40d864eb28415827d203582d921b111b1e86b406bb01c181c5e7afa0b648d67435d21ad01aec071403841ebe82d8a18e50b74869c469d21984198c06a4035483059193e313a0b628cce4f182333c174e51ca1ffe20095010835bc0d9406e9070381c681c7c2044046f211b940aa07381048074e84631ff782d8a18e50c4a0626063d216e90be412140d390401423821194ffcc7fdc20ac100108028470502a081fc41040415420b01168102e88fe4f18212400922812a1ffe0464102a87bc82d8a18e50c748625063d219140c88a076031305ba82002100511be84704291229190c748fff034e234ed0d3c866103320333c0d120674066704828102e8416020aa118811fc88ff045b0241c120c0478429c214640cb0101f02d70f6682bca0238200a11c108440415422d023f9092004911025078c0b24418e50c748bf6064f81964212c31ea1b1ea03e46bb017941c5e31be193616860b6486c446c7a1ad01aec07060717817150bcc31be0d388d3b4330819900d1206a4033a0305d182c8bf6403305b146ada35790cc206640352034ec2f86305a08e095f83d9d05b246b3a1ae90d680d76038a01c20291231be11be84704291218e50c748c7a4905019140c900644452da28bc0a320659423c22d3cae441c583d8285e518df0401423821c610e348e37435a035bc1aec06c406b70365c11bc846e420aa231c08b423fa0d48305a11be852242870407d185e09d7028c81381115e11e2116e1ec6148c85b1431ca13e0140e0500028107eb00b74869c469d234ed0d3c8661066301990199e0cf6068381a300d2a06a40343019d01abc0cce060ba3059193e1f040200214890c728e7f03db23df918f4850e03230323c0be41fbe44ed811803a7612e63f6e89da025ca12941374054002c007f282002237d0a4484e044dfa1068102e87f244af822bc3c7a13ba0b628ba7060b21a910d4c866103320356c1aae1e2e431ca1888187c0c6748d10f5a82002237d148c8fff02280114408a408a603aa83b380ed08ed6076d8201808e807624f9907c8d09f01f834503814001dbe8eb64f8221888f9a429190b628ea64faba7dad174e0bae060b21a910d4c8661033201a140ce20d570f33813b81d6c850104ff83b7d0eb29e27430a0c678523216c50b749f04034e234e91dbe8661066301404140c0670068381a181d6c87594eaa2799c39c4896f3cd30a4642d8a7cd01dbe8501050303ad90eb29f4602dd21a711a7486610663019c00d0c1e6713bf0522431ca12c009e08685434321984198c0670068381a900d5c1d54460ba30590a500bf7089884e08f31846bc633414890b240b26076fa1d951d4c89fe0f822789d3e0617c706332305d1aac910e3cf70a46431ca3ffc3df68cbf080723b7d0e348d6f0f84a7c383e089e274310831d839088c6643308780c1a5e0d363cfd052244fb827e81d6c901c0eb305224753227f83e089d063dfb1e5f0c730621061f9e40829123569199e06720eaa224bc3a0c14890b629eac060b21a910d4c8661033201a141a5e0d36034e019c40b748ba60f6587ba43d603a9a0af27b9a3cec148a192c16ba3da4840142d8a18e50b0c8585454702ebc0b440ca705afa410009e40e07446f23ad91ade0dde0813a10802a843ffc3cfc8a8f0b0d0465082b08de485e2241c86f416c50c3c05d602bc818840b088edf42d107b0521802d7e0b648e0f038b0171518de8b9a18dd05b242a5016900aa0855245afa2e6c0e0485c5435a0706854b841583a0a24bc28c67552125e227a0b629ea4060ba1a910cc20d2f034e079dc2dd416c53d121e980f4d21ab91abc8cc6033201a601a767a2e0c729e9118f505b1431ca2fdc0ca405ba4a308d3a82d21e708f3e216c50d2a8661069781a703cc816ea085410560b62863945d38327c0b74869c469da19840cc8069506af1e7d85a38585863d21d950c728c8f0323057e85fd9e4182ea1e0a8279214902784163108dc8df6435a06c48e66811c10b4811fc42328231c35cc23fa0a4489f609dd0522429201494eaa417502c3418e509f01b9e0f2e8790118ec792e0b6286394f13a720c17cc06460633a35591aae8cc60332019e40d0806a6027003059095205d509731e260b63052242d8a16e90d38866103520305909fc1c843a9905f218f51e183c450d5e18f5171a1ef5051908f1063943230323c2c0418545cbc1981198e8661033201a902bae305e0c888c3a221706604f168cc783130f7e8330819900d480d5e09350c168417081788bc9d7982dd2753038cc1a722f8a1a9a0b628639463d272110cc2069c0e6f816e918ce9116206d05b146ada35790cc20664035201aa81a761152182f063944bb02ffd097c0c760be90ba70b0d052244fd8148909fc3bfe0b748bf718f506aa46aba19840cc8069c06ad81a983be0305a0bd02efe0b628d5b46af219840cc806a4069d90e384fb8c6682dd22fdc60b416c50c728bfb02fe031e9206c16ea085415c20b649ddd0c750470438a2776c870416c90c7486384637217680c2206560c5d061003088c6e823821c591c5e8d6f06bb0381c1b1e0b5f4248846e8200a11c10b64863a486f235bc0d8206c6036a81c440e2c171702372237908c4049104630247c11748b5f441f81c091c0c86b4035b01b581b6c0718036c81911098a84bc4ed7031b918de8b9a1877063a46278195412dc134a080286c0036201b6011bc9da10262a20fc45d418b863741005107622ea08e08a46436c21b650d6806b6036401b140dd008fe4b82046e8238229190a281d8a026321b650d6c06c50703040a846f411c109040485046f216c121801b1a0b64863a43222169839708600030110a182100ac6852323cfd0a241ec23a98305a0a4485b1431ca18340c1c07fe4319219708d7c14890cb817c2182f16f00a450400446fa130512fc843512ed05b245db896e835b06b5861d8c6e8523218e9147e0655032b0267d16be909a1b6d05b14ea9a75582d8c16c539528bc602f085ba8e748ea68633a31990c2c4452221e277e148c85163945056615dd05b1431ca750418f48d5b46af219840cc806aa069d85f0c633416c50c728bf7064f816e93a3e319a094a205e097471ca0a448639467f8356c18f485fe051b84cc82002237d08a0045209c10c674d1a84e08200216c51274093b024f024f80e4807540403816d0380a1e66242618e6252618e622221a72080085b14330033e819fe069c02dd212a0129c0817425d11fb846fa18e5141c136a11be852247ff82d1d0914048e14b70614138d08df4291212208c4c16c50ce49143466782e9c1ab4319a1ffe0558167505b1431ca19c10ce28672433081990199e069c0353035683980319a0c728fff063d21918390885844304215a05a3c109040bc100111be84500228846a83428737d0c40277e0a448528023489be82d8a18e50d380d5b3969085f102f0400446fa114008a426fa0b628d5b46af219840cc806aa069d8319d3948319a16be909a0d910522426b04b9831ca33d90cf8866103330356c0d580c674e5a8c66864f830f822a218220b6286394323030982f8618220c748718038f1c56830a1b36889705ba82d8a1aa91aac8661066301a700d0805ba430b09bf828e047882d8a319d18cc8616061f05ba830b018882dd42cf8327418e50d4806aa0633a31990c240c9f032722f78304471c478d429190c7486e9038d070e429c41ad01b9e14e20c8885200a7110e01b9f06394673219d50cc20ccf035201aa81abe1167182d1c360c7306394324032388d8418e50ca20ca606332445860b4345c52dc11c1148c90fa047f228f821da5c2a193e305a0d12296e38d218e60a4486394e33a2f9c143e0c1743522198419fe0d5b332b0be738c911b4182d1a011ab70c1748f0097e82180e8783010644831ca33990cea8661066781aa81abe0c6746332309c8a24196432241b211b2e86b406bb01c081c6e12350c751c220e1c06a3c22381b9f457383a1d08e0863a42bb03c5d1e348b260e1d823f90d908d97435a035d891bc6028169c47f20a2a191222381c32373f06a403550305d0c8c319e08028470457386e98377a041546b3a35b90d680d6f038101b280e3408fe4807066fc8ff4100508e08a46423c8701114cc0a6e080721c610e3486b406b781b101adc1c114dd306ef420ac10050a449b1642d601e39364808d74d82010552d660780426a86c7cd13c6fd1134e1bfb0dcfa2b9c337e063a4a7905a5cd8b41005373e8ae70dd306ef4082a99bf2c9f05224ded01e0909a81a274cdf810050c749b9f457386e98377a041546b726ef123868d6f032c01c68243042f211be8a464517814b830ea183808f11bba0de301489148c878e4d9406c9011ae86c646b781ba40a708a26028a03c1d0f009a48026a8697915ce6c7e223819bf0dcfa100515ce1ba60dde8105536506ef208643c5e08e09bad148d040142382291911761b040dc7a235822381b9f457386e94374c041546b3a35b90d680d6f06e7842f1090c14e210cc3c5e148c8a2f051d01e1509dc91990d0b04b9431ca33d919ee867c4330819900ccc0d5b035301ab0182c8c174633a3199193e44c6337e1b710dc5a2b9cd8e41489148c9b84426a81e010a281b280a7104704523218e50c749b5c0783a692036d6053844830145811bc86c4435a01c600c888c9e063d246646adc373d0dd286b406b78359c0d8c6c5a148c86394517828e80f0a9b3a4277219840d0c86a4035503318182c8c66435711668523218e9116c0a26046f21b110d8a86c6435a01ad81ade0718071d01ba40a709b4b451f90968523218e90a708a2f051f828e80c888785459f06ce90cc206a403550305d18ce8bde0309064e831ca1a141ab609de43100c7a829121168121c8438021f021ec1e34878042860404117ce0cfe48180c178523228bc147417fc0f0b0522422a822d81e0e89fa34711aff4c12066fc36341a8f36230470423c853c8360404014237223793608045a082b04014291243791ade0d6e0363011b911bc9b04020aa22dc1e0e89fa3525052242321a7f8363235bc331e42f2353098240200a148935d4900e438c21c690d680d6f0362035b835d699bf046f21168116c04154783a27e8d3ec66fc2374148935ac0f0744fd1ad98200a18e90b22167a020aa116811bc9699436224101167c06b402d292b483c7230b8232e319e148c88b6051305f2035621ac5445d86b240a7086e946b781b18337e237a148c8a2f051d068ec3c2c29190c749a97446ba35bc0d8886c546cd81ba40e3406b4035b014e10dbc0a3f051d01911136e0b3e0911890e8523216c934fa08d7436221b150d8c86b4035b035bc1af406de038301b800dd20538451d026dc139c84e842e9017150a9c04b4022488568d479a8a8200a35b80d8c0415445b88d7886f235bc0d8c698608e0900e471ba35d81b2e67fe34e018240d3da5cdd337e0522486f235bc0d8c101c023721e1513ee08bb023218088cdf9a78829c2289c3224100521bc8d6f06b701b18082a88de445b973782382243c11fc86c8436521ad01ade06c406e7860900a449a450783a27e83490697a11bc84550d1c078e8523218e50f1c8c2e0be38319d182c86aa46ab21984198c068506ad81a1018f489bf46530327c142e09de029c228e83c2c1850338e9a3518cf0522427f1a42823204158cdf8148908dc901c045d81e150a3204ee4342a4444b8d430b818ce84e146ab23318342410050852042809a50522431ca319d2f840d57460ba19900c900d1614b707824cb222b9c33f8900e438c238dd0d680d7603620365c337e08de422a83a1d34208ce64cce268010cc208b606838671c783c237d0a449a00447f822d808f08f0743c7228d8088809fa06170132909c28cff43308d078238223f9121e1824303504704291218e93380890f051b066fc3386866106838672033c808fe43642365d0d680d760381038dc0b608b5f4743a15d8220e3c6a1d0e84704523218e50aec0444078d213290b3c068042d825a6521788cc6038121c1508b4090606b781ab80d680d760813831e90dca06ea064f0148429c4664d0a4489fa030a014384dfc33fc202a84441d0f19be45930f17846fa14890c7299940cce011e111fe10de46b781b1808dc88de445d81154334e0c7a4cae233fd0d02866103320341c1a1c66820a448d5b435721984198c0d070343066740f0a901c323d10830a4506394673a19d5198c0ccf03400357c32b831ea32da0f074cc6222d82d328e8742cf015d878d411c10a448a46486f235bc1adc06c6080e0603c08dc8785447f222ec13ee0518036425a1d0f1c84ee435a0285c0a240c270342a1c080f00866102d822f980d600b2f0c93052244fd018500a1c09bf4342233181aac182418cf18280c30861e81d0e995a43532199019ee618a0a4485fe210f08df4238218e5182c8c17481982fd817bc17d703c0262ac31a88661033b0341c0d4406aa0c7d0643011fc86c84364a1b291b2c8d97435a01ad81ade06b906bb01b100db0070206f7035b81b5e06f2071b811b911bc84bc022a8644c18f490ac02fa21ab91abe855606630333c0aaa0680033a8405508f0920a02210646d0af23c5e1e0e89fa028689be8200a16c10ae08b2f021501205082a8a172db7063a4322817c80c888f1a42d3015e05afc237d0c7288ff023c219d5199e0d5f063d219200c8c05f2078d215e00b3c1699422a822d809c43c1e11be85224523218e516341737428905c680f0a98e8447f811e10cea8ccf06af831e90c8c04fe18cf04704523223f90d908d96435a01ae40d7c06d806e7836bc0a7084bc08f721311098c86450255017d10aac110211be84704523218e50c748ce6067f8356c08f09015463d223fc0884064502f9023f91e3486c84364a36591b2e8578035a01ad80d720d76036c01c081bdc0daf071b812f00c8885a605af22d7d0ae28b1a02b005cdd0a24131a11be84704291229190c72863a45178291c0a48052502648621d0cc20ce606ad811e118f488ff0322817c811fc8f1a43642365d0af006b406bb0373c0e040e37029c219110a2405a605afa2c68b9bc29190c728cd7068381aa8113c90ac43230319d137e0b1a0783a1448c11c237d0a448471051b03a1d0a44863942220125409948cff434021984198c0669066b81a900d5c089e460ba40cc18f48be602f9087a8be404b9846fa11c10a448a464533040390e308e36471ba1ad00d720d76036c036bc1b2e04bc047f223fc30700478451b03a1d0c72920a02220132919fe868043308331819ae06a4035702279182e9033021c02f7818f484c605f30780831ca33990cea8661066781a901abe0c17481982f7818f48be602f901e011e34887f098d04704487811e430388b1b0f1d05224523228bc0a30053843c2a47f4374c606830163a1e201c8718438d21ad01ade06c406b706044301e5cde0b220b262f75040142372237908c4405a30081e3a117608c603c2a5c69188c111009e10522452325cdd2ff28a2f051d81e1513ee171a4623053a035545f2408028a4642d92305d20660bde05a705f5c0f008512029c2373d0dd086b4035b0359c1af406d6037b01c181afc06d9025e01319098884aa04ab01055088085c54231011200af044a211be8522431ca2f9818f48d5b46afa1984199e067e033a811e108740a1e097d17c7427f0522835325f090cc80c3f24490ba70b750639435221a990cc2066406ad8355c222631ea08028a46431d21968197c05300533014d414dc0cbb05ab05e6c0fc807d203f301e30bd441a91228a265e0c888719438d21ad81ade0d9e06b70105508c40448124d041542310223c493410050818040d0207010580fc8112203e883f39223807e5031d21f980c8891db038c21c650e3486b4035b035bc0d880e1f06e3038981b7c172004db05cf02ef291f947bd21a9922365c6a2eee07322ec50400446fa148908a00451022901d650eca8eb644fd030b8188c171a4355235590cc20cc6034281a1009e0896f09c308df4291216c50c728f86074ba3d7d0fc287b944fd030b82e3486aa46ab2355d0cc20cc60332033981ab60684068d01a580d620d16023c24828115e050d052da27190a340c7a42cd019250b0085c802f9054082d92231809ec84f442ef062c82002237d0a4485b1449d024f80ea80f0e0783a1e3913f40c2e0633a1aa91aac86610663033980d080478445784e18355244b46abc22dc11ae88c604db840312cac13a20a4489f706230c668845030ec85cc1a19198c06622c9104704523243791ade06c602372124409200b5f429c21c151aec1baa148c8a662dd304900a7108df4291230b818ce86aa46ab2355d0cc20cc60332033980d040684068b011e12414050d04578459452dc13f80a4484fc0f6d05b2455325b780b9817160a6a100e438c238d90d6806b9036201b601b5e08de425e16db82d921541176c2a9a2d12100616361f8608028470460385b11083c083f046f21b110d8a86b4035b01b200dac0d9a036c81c3411fc84bc0487216780bf0131a080284704b5c023f90d908d96435a01ae40d8806d806d7859ec46f421ec08b408de43622458c362c11c10e308e37435a035d80d8806cc06cb823f910f6045a048722d5c46f431e90bfc133208e08d6746b721ad01ade06c4038101b2811bc94e90b6105d00bf108de488310bc836221b19208086b406b781c60a7f41005164c08de423722d7d084008cf42c40550841d820fc4c3c29190c7486c84364a1ad00d6c0dcf038101b980a708b5f432c0521841d90b38238218e91adc91c346b7816940d94071a085e2486047f431990d548661034101a1409b2277a080284704a7901055116e14b5446f21b110d8a86b4035b01b200dbc06e00388023f9136e04e8459f0273912ae187211be8522431ca14141f3e865c14b7047046b7235bc0d94071a0a8008fe884a8100110b4085e102f0400429122919294c15a444d7010c02a70160b0a8f058a42c1e0e46077d01df80eec0771075303b992bd289af0773a216810bc081748e32333928e251d60800960f072303be80efc077603b883a9810b4085e095701de5102e95fe43302331d199c8be7033081990199e06a406af01a7824d41475182f153b0803111728eb09b7139d10e1182f04014238215d8255c15fe03f021de529e404154a43252d50d88859e21c104014ade856dc0ef484154a4321b110d8c8d8f435a035bc1aec0706038c0381c1c5e523a080088df43300339828ba205e080284704aea0a46828d0c7a86eda37791bbe86b406b781ae40e0c07180703838b8a474148908bc051909dd0be612fd0d5e24d51166182d048014b7053848ed8373d0d680d67036401b78082a88fe44db812a808b8273a11fe23fa0cc08cc74667219840cc80ccf0352035780d3c126a21c704014238216482b6e04154ad814b582d921ae929ce8d7602f3017940e1017160b3c08fe436421b291b2e86b406b7835d80e0407140707838dca47429192b2a053846e7a1ba50dd486b406b7835d80e0c0718038b01c140e88148e1d2f052244d3854f113f6085f042d83a1c0ea00741071f83a3d0e940400440ba19810cc48cc74332a33390cc20cc6033201998199e067e03448349c0d480686033a033ec1abc0d06034f01d2009b205224aa303a7829be89760a3a8555d148e0526028d0146411be85b1431ca3ffc18f4847845f3025f9182e8608426021290087805ba42fe0aee8291216c50c7291390a6aa49a809600a5b42dd22878143e05f10842a31e90c10845e064f89df8291216c50c7285180257013b908bc14db45eb8535425d454e0a8e42c9c29e4151a082b04014238216c90c74893f025101dc9164e12b3047f21b210d928d97435a01ad81aec06c406df81c081b0c0e3702372273d16be88cf461b12628777a546ca7e45460a7bc2c9c290c94bd296b0470431d23a19164e14864a5aa1b112080950d035a14b784238817836421b291b2e86b406b7835d80d880702038a0383c1c6e14860a470779831d2470d24d642f20958273a08028f160777a1055164e53ca08028e864593853c80e88105608e08d6746b721ad01ade06c40365042f111bc890711fd110f13bd0d6746b72470d0d680d6f038a01c68245c42f2148c874544d787468230081782002205d0cc48cc6066b01a008ddc10010a448817433021989198e86654330833180cc80666034481a180ce80d5e0683044e424d404d9052da13b9143c045e210b0cce102f0470431d21b11208086b4036401c6024d623fa08e090bc42d8235bc0e048e0646df01ad00d6c09b7036403668244608fe422e090e8200a11c128f608fe436421b250d948d97435a01ad81ade0d760362036fc0e04071406e3035b81c1e0e370a4201055290c147642d9216480b608b5f4917217940bcc1716186e1716164e08b711bd040142d9218e9127e04a002510273d09ea8c3625351453459381648a3b431582e2c17c42dd4518874bc16c50bc44c56199e069e0b750ccf0d3d0639434e234ed0cc20664035203578206611e4216305b1431ca17a817ac182a13f6148a08601de6198c06980b0b0b3a0b0105780fc1088608f1078e03ea046e03d54335d19b6866106678356c1a9e4bfa26528ae7088e010050b6493f643e003ed81f76040e05bd02dfc2888077842180e968523218e9180e08b6046f21b110d8a86c646c72363d0d6806b606b781ae41aec0718038f035f81b3406e00386838e80dd20e170717814e1284094240322218a418de8579179f0c36059f01939130c13a60c748c0703cf250550c520644461b02cf80c9c890e42b105fa831d2301c18dc8c6f4309030d80bc00644464f05020121c844142bd0bcf8291218e5165e059e02d483e9d0cb28be705fb018250d4886a54330833181ab606b10935042c863d411c1148c863a460384dbc278a859e024282cf8120e05a909e684ddc25fa8d6f06d701b681b7406e9038701c681c7c053842fc019110cb293d906038180826c41005148c85b244d7812f0268e098e42e2a12a80e10841546bb06ba8200a16c9094004a20959a49e508d013381b7f040142d9218e92766893f025001288256684680997235bc1c0e071a02d724cdd0d680dbf099889cf8200a18e927428714438aa1c590d6806b606b78359c0e300d9a03700381c082a85ae422e04ccc487418e90af2139b0637231bd186c4e460b648c07062b04ddd0b8a8c360383218e10d68070a179f138b46b78381c0e3410df0b5d11b419cd05b2431d2361c1b8e06f9037e0383c20380af602e2a2edc176c09ef446722c590b4a0644438c21ad00e044cbe0b64863a4314831580c8885c5438d235bc707c16c916ec0b7b061b84d9c18dc8629096b135e8200a1c510e2a86b4035b0359c0dc00415422e13018200a16c90c748638484501738269c0415422e013a51b7e86e1435a035bc0e300e3b23a5063a46b3a35b90d680d6f038e01c688e94100508e0863a460381678090a0b3e02d4819110bf010fd04c7231bd0954107c0e2906b40371049f118ae13d60904263a083c04e9461b10df857b0b1682d205ae86c38371c09e884f5462b88ce8200a11c10b64932042500128825668581023412818200a16c926268a7a053d82de816fe0e96498a010c03bc447946edc2f1c2dd4490c930c100508e092e6431484be90b3c0485048384c01186e0c6e493a21c550d6806b606b381b80082a895709d312fd46b7929b89350c1782d92383c255417160b6490bc42d8235bc0e048d8706e38383c0e2c101c035a031b918de871e061b81715176e10fd44f7a1694467418e9259212d6085e216c125788d6f038123819186e0716035a01ad821140718071d11d282d9218e9167c0644438c21c690d680d6f06df81c501c1e05c5461b92908238216c90c748b76062b04af10b3c0485059f0241c0c8892aa46b7871a831d242f10b608d6f0381242e50d680c36038c064483b9222d811bc9279483e86c58593816483bcc1c6825361912080285b246b701af01b8e06ec038b042e5082a8c6f45db8179409ea854402720421870391ef83148644831ca48310c10895e03522198419fe0d5b08098c7a8200a11c10b64863a459f0241c09d2895702e7010550c6c8d6e4314835bc0e34191224f886b406df81c08205449e60d8406e2046704f48200a16c9127e04a2139d0b9b0843047042d9236fc0e04071402d8218e1120e05ce09d30b3e21bf0522431ca32d883741984359431b913cc13a2123c866119dd05a50c89047045938493c24748c07036221b191b1c8d8f482021ad01ade06b906bb01c6021788e1707179244860381b211b2e86b406bb01c080e140714071b82d7d0b608bcf245d04704593015411bb68ddf435a01ae40d900d8e046f211b9116c485e0e040e3708840b5f8523218e9144e04e50322218a4637418e90c708c6f464b01958322429190a7089c709e90be6182f066406ab8c668200a1ad40dc00415420f020ec4e7412d40a9c215a0a70851e0c8906150b750b3e0c8908c611fd0d2e4332069188da0c1785cba34f91a7e866106630356c0d4a44c223be16c6164c1f8611be852244970125423c411c120388d6f03650381c0e3408fe480702d385afc35bc80e4410023741001234e13320b62863942f502f58304415a90ae82a9e0c2a2bfa0af23e1a0b60909b0c8905a616bf04704523218e91476051e047f219111b2e8d761c6f06b40e310be618f5106d0260a1821206033fa237005ba4304246d034e429191b7e86e0435a01ad80d9007180374041108cd419383224237d0a448d5b46afa1984199e0689033a91c883520608823c228d852dc1001212a205e0af21f461ace8d6e435a035bc0e04071a2075117a18f50cc60d2104ca44cb22ff8223418e50bfc106d484e8c7a833086a482d8a1724171e0c67488b0c178633217610d5486610d4106b5435b0d86833086708212899682130446847f214e121821b220c2831ea1ffe0696034d02ce857dc2cec32744458633c35bc6b74403829c4198419ec12e60d588666033e04b9831ca1981198e8661033201aa823108d5e226906610cc10c7a461f0654848b0a5b82d8a1a900d54060845d38c6682d8a18e522f2060845d382fdc18cc8c7a4355219846adc18e50d4886a64330819901ab60d57063d230f8633418e50cc08cc74330819900d4806aa06af0182118cc8c9f18f50518026d04e0835a01ad80dac06d921670522451b817f80b6284cc467fa1a010cc20cc6035201aa81a7406084633a2e382dd416c50c728b8e0613031e90a448a3702ff01821099886a443308cff861f8c7a831ca19c10ce28672433081990199e0d5b03530356889ac237d0a448496024a047883042319918ce8c3e03230c7a8304217f863d4309863d419840cc8069c06ad81a98843416c90a9c085645dd057282d922e7c88f417907e7410010858042e102f05d10c9d059a090304d60a4506641aaf063a459d832682b2c198434e443846abc2fb84c7418842dd4309c633c44386ab4198435541aa90cc21a16198c1a5a0c748c0721330bef0c9d0a86054b055082d822cec86fc35bc363418e91ace8d6e435a035bc0e04071a085f90bc82d9217680bb21966148c863a43642365d0d680d7606e781c081c6e053842d822d7d1676432a08e08a464249043250a708b3b0375216c11aec1c16169c249a0b7485f0182f06640d4d102f11fd05a60c8904704523218e90d9406e9070381c68217888fe45afa1248169e0538464d864486b781ba429c428fc322442e51ade42f20d6c379e0cb0191208e08a46431d22d3c09240644429c21c610d68373e1ade381e16be8b3b05a78644870381c68201c16c20b648e0f038b0171518dc85da0c7104bc130f0a1f0c930522431ca40cc20dc305e20fc379e11be8639463d2356d1abe8661066781a880cea05f4443b047882e2a12f0098c85d0130f0d3b43320d5e838c21ad0381419282fcc16980c0015ca0c8a19120b628639433024234835416c50c728ce6482f219840bd40bd6204105b242e602e7831c428dc4cb440cc83d41001200a237e0a3009f709dd04004407839e883d41ad870341ad837041ad01ace10560b628639483a22f5820da903618f5052242d8a18e50c128c1642f5032dc63d416c50c728bd6209b052242d8a18e50cc08cc74667219840cc80ccf0352035780d3c414a0a4485b1431ca33990ce88675433081990199e06a4069d8357c20660c7a465b840d8182c8bfa0b7508df47ff81f2023c416905afc2d7d0b608b4e02cf08fe8238229190932093611fd06c4436321ad01ade07180703840385afc237d0c7288ee18f50522465b82f7c60bc1489196c05fe182d0cc60d4b06b40d9105ba440ba1a79199e333a120e16c2082a846508dd040146b701b18082a846408dd0a3b11fd06b41acf06a40c1305224287013e452dc10051adc06c602372237908c808b7082b0522426a04ca8291228dc0bfc266a0a4484d5097d0a464800863a8200a35b81b7c06e1020aa26dc116e273a102e84784663a199033a432ec197c1912

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18657 22752 == neg 4 ||| neg 20 ||| pos 36 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 4 ||| neg 20 ||| pos 36 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 103 ||| pos 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18657 22752 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [23, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 43, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 40, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 4 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 4 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 4 ||| neg 20 ||| pos 36 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 103 ||| pos 106)) (b4 : f 4 = true) (b20 : f 20 = true) (b36 : f 36 = false) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b103 : f 103 = true) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [9, 41, 72, 87, 90, 113, 144, 168, 207, 212] := by
    by_contra hno
    have : (neg 4 ||| neg 20 ||| pos 36 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 72 ||| pos 84 ||| neg 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 9/2=4 by decide, show 9%2=1 by decide] at ek; simp [b4] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b20 b36 b43 b45 b56 b72 b84 b103 b106
