import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 955748349207967563039883952259)))) (.fork (.fork (.fork (leaf 1089541) (leaf 20341569134595)) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 21442020302851) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))) (.fork (.fork (leaf 79791760605864921497911300) (leaf 84122371432583)) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 118482109776551452418818180) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221748859011) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 86321394720901))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (leaf 81605370723245044590043146))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 120295719893927177397289094) (leaf 79724190736521))) (.fork (.fork (leaf 114908697059469) (leaf 120900256599719085723451528)) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 1220629))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 117110136316053)) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47830836371463) (leaf 47832447049751))) (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 87421443301511) (leaf 100615582834823)))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119307280507029) (.fork (leaf 119309428007063) (leaf 101715094446217))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307280490633) (leaf 119309428007061)) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016))) (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (.fork (leaf 26) (leaf 2080612379)) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (.fork (leaf 3959676955) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 10671579283) (leaf 12550660251))) (.fork (.fork (leaf 14698143899) (leaf 12550627475)) (.fork (leaf 14698111123) (leaf 1015176725534081272640691126410)))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (leaf 121506572230805)))))) (.fork (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 52228882915351) (leaf 52228882915343)))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 35736342749209) (leaf 35736342732825))))) (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 123708011454621)) (.fork (leaf 123708011454609) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29139809902597) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (leaf 30239724199943))) (.fork (.fork (leaf 56628540203047) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238))) (.fork (.fork (leaf 1384489) (leaf 26940786663461)) (.fork (leaf 57727112241161) (leaf 89464347826477860678582308)))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 59926672416805) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 130303739125901)) (.fork (leaf 103915460010125) (leaf 130304812884133)))) (.fork (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 96218744414351) (leaf 131403384971407))) (.fork (.fork (leaf 105015105872015) (leaf 131403384938639)) (.fork (leaf 131404458745999) (leaf 129968307114532419996565670)))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (leaf 106114751783057))) (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 132504104607913) (leaf 132504104607889))))) (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (.fork (leaf 1482805) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220)))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))) (.fork (.fork (leaf 1499191) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015642742935) (leaf 132386453901671256282251414)) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 35737953443865) (leaf 106115288719541))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 132990990575935767857922200)) (.fork (leaf 67624059232283) (leaf 67623924883483))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 106115557138605))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 106115691372719)))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 64) (leaf 4362592317))))) (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362477601) (leaf 8657575969)))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953559225) (leaf 17248559293))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (leaf 17248559281)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 117111478853765)) (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (leaf 47834057990151)))) (.fork (.fork (.fork (leaf 137220976660575446774595718) (leaf 137221566992414602499211398)) (.fork (leaf 137221566992417901034094726) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 40136939708425)) (.fork (leaf 44535120453641) (.fork (leaf 57729259986953) (leaf 44535120437257))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259970569) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (leaf 137825513366366805143617672)))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (leaf 58829174317131))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (leaf 59928551710789))))) (.fork (.fork (.fork (.fork (leaf 42336231399437) (leaf 51132727140421)) (.fork (leaf 59928820162629) (leaf 44535388872717))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 1695823) (leaf 61028197556295))) (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 122609439662223)) (.fork (leaf 131405532684431) (leaf 131406606491791))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 1712209)) (.fork (leaf 44535523156041) (leaf 101553901350691461298454544)))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132506252353681)) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 64327672045651)) (.fork (leaf 51132995624981) (leaf 64327672045589))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 134705007239381)) (.fork (leaf 121510599237781) (leaf 141452438435198677238186132)))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 48934106603545)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 123709622493385)) (.fork (leaf 123709622493337) (leaf 123709622395033))) (.fork (.fork (leaf 142662397276985583665217688) (leaf 67626206978075)) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (leaf 1810525))) (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 105181121531399715726983196) (leaf 139103322218709))))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218653)) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 69825364418591) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121))) (.fork (.fork (leaf 141302345441489) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (leaf 15772475619)))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 57731139264549) (leaf 59930162520101))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (leaf 1892455))) (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365607))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (leaf 127008828350631))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 57731273269289) (leaf 57731139051561))))) (.fork (.fork (.fork (.fork (leaf 108807751488355205487820840) (leaf 108807751488355205487591464)) (.fork (leaf 108807751488355205353373736) (leaf 132506789404873))) (.fork (.fork (leaf 132506789404841) (leaf 128108608430249)) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 147498100659037338362216648)) (.fork (leaf 147498100627510491568734376) (leaf 1925227))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 139104396091621) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 139104396091565) (leaf 148707174052606756505026764)) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (.fork (leaf 69826438291535) (leaf 69826438291503)) (.fork (leaf 61029808201775) (leaf 69826438094895))))) (.fork (.fork (.fork (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (leaf 149311194236051052899713198)))) (.fork (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507192074449) (leaf 141303419347177))) (.fork (.fork (leaf 132507057856721) (leaf 149916247450678124873580720)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005018599635)) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052)) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (.fork (leaf 2023543) (leaf 69826975162455)) (.fork (leaf 69826975162423) (leaf 69826975031351))) (.fork (.fork (leaf 65427854778423) (leaf 122)) (.fork (leaf 250) (leaf 8523833435))))) (.fork (.fork (.fork (.fork (leaf 8255266907) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (.fork (leaf 16980599027) (leaf 16980599019)) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (.fork (leaf 17114816747) (leaf 17114816699)) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084829) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (leaf 115457138711701987074490430)))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 141304358904001) (leaf 141304358772929))))) (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303419248833) (leaf 4210947))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4260103))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276487) (leaf 4227337)) (.fork (leaf 4210959) (leaf 4260111))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (.fork (leaf 4260121) (leaf 4325657)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (leaf 4210983))) (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (leaf 4292907))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4309293) (leaf 4358445)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (leaf 4358447))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4358455) (leaf 4227397))) (.fork (.fork (leaf 4243781) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4309321))))) (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4342093)) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (.fork (leaf 4292943) (leaf 4342095)) (.fork (leaf 4227409) (leaf 4292945))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4243797) (leaf 4211031)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4342103) (leaf 4243805))) (.fork (.fork (leaf 4325725) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (leaf 4211047))) (.fork (.fork (leaf 4227433) (leaf 4309353)) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211067) (leaf 4292987))) (.fork (.fork (leaf 4358523) (leaf 4243837)) (.fork (leaf 4260223) (leaf 4407683)))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4424073) (leaf 4424077))) (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4456847) (leaf 4505999)))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001))) (.fork (.fork (leaf 4538769) (leaf 4424085)) (.fork (leaf 4440469) (leaf 4407703))))) (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241))) (.fork (.fork (leaf 4522393) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (leaf 4424101))) (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 4424105)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177))) (.fork (.fork (leaf 4407723) (leaf 4440491)) (.fork (leaf 4489643) (leaf 4424109)))) (.fork (.fork (.fork (leaf 4440493) (leaf 4456879)) (.fork (leaf 4407731) (leaf 4522419))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (leaf 4456887))))) (.fork (.fork (.fork (.fork (leaf 4473273) (leaf 4424125)) (.fork (leaf 4440509) (leaf 4555199))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4407751) (leaf 4456903))) (.fork (.fork (leaf 4473287) (leaf 4538823)) (.fork (leaf 4424137) (leaf 4456905)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (leaf 4407755))) (.fork (.fork (leaf 4489675) (leaf 4407759)) (.fork (leaf 4456911) (leaf 4407763)))) (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (leaf 4424153))) (.fork (.fork (leaf 4473305) (leaf 4522457)) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (leaf 4522463))) (.fork (.fork (leaf 4538847) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (.fork (leaf 4522465) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4407783)) (.fork (leaf 4424169) (.fork (leaf 4424173) (leaf 4440557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (.fork (leaf 4440565) (leaf 4407803)) (.fork (leaf 4440571) (leaf 4489723))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 11543085067)) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (.fork (leaf 12214255627) (leaf 13422362635)) (.fork (leaf 13825064971) (leaf 1794059)))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 1925131) (leaf 16107044875))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 9866182672) (leaf 83572547584016)))))) (.fork (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 12550537232) (leaf 113259361976336))) (.fork (.fork (leaf 116557896908816) (leaf 9664421904)) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (.fork (leaf 15771762704) (leaf 131951059927056)) (.fork (leaf 16308633616) (leaf 136349106503696))) (.fork (.fork (leaf 10201751576) (leaf 1335443)) (.fork (leaf 11275493416) (leaf 12080799796))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 1532051)) (.fork (leaf 1204291) (leaf 13422362643))) (.fork (.fork (leaf 13825064979) (leaf 1794195)) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (.fork (leaf 876563) (leaf 1204331)) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (.fork (leaf 16107331696) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 92369177608216) (leaf 94568200896536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 109961363914776) (leaf 113259898847256))) (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 123155503644696) (leaf 131951596797976)))) (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11274616867) (leaf 11677319203))) (.fork (.fork (leaf 483363) (leaf 1532067)) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 745507)) (.fork (leaf 1335387) (leaf 1794211))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 1925155) (leaf 16107044899)))) (.fork (.fork (.fork (leaf 1990691) (leaf 16643981347)) (.fork (leaf 16644333688) (leaf 12550733864))) (.fork (.fork (leaf 11275034664) (leaf 123156577386536)) (.fork (leaf 15771959336) (leaf 131952670539816)))))) (.fork (.fork (.fork (.fork (.fork (leaf 136350717116456) (leaf 11543207980)) (.fork (leaf 11543470124) (leaf 123156845821996))) (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (leaf 136350985551916)))) (.fork (.fork (.fork (leaf 11677425710) (leaf 11677687854)) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 15772057652) (leaf 131953475846196))))) (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 12550848566)) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (.fork (leaf 131953610063926) (leaf 12214755382)) (.fork (leaf 136351656640566) (leaf 1531971)))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13825065019) (leaf 14227767355))) (.fork (.fork (leaf 1531995) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (leaf 1990715))) (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (leaf 14228676692))) (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 15033172035) (leaf 15033983072))))) (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 16107044931)) (.fork (leaf 16107724912) (leaf 16643981379))) (.fork (.fork (leaf 16644595832) (leaf 116561655005256)) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (leaf 131954818023496))) (.fork (.fork (leaf 136352864600136) (leaf 13825171534)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 14227955796) (leaf 131955623329876))) (.fork (.fork (leaf 136353669906516) (leaf 15034179680)) (.fork (leaf 876635) (leaf 1925211)))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (.fork (leaf 16107044971) (leaf 16108052592)) (.fork (leaf 1990763) (leaf 16643981419)))) (.fork (.fork (.fork (leaf 16644923512) (leaf 16107069552)) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x8b1a5b852b82850f02d681fe072deb60822c7395543ea0b17072ce11634b70a1ff472ac57061ffc0fff02af0404d7166074943a5a1b600db806e806ff81b6c0e76234003bb81e54714a1d9e72a4e3c20f34116343ea377682bd81f180fa6077d03cd01d706eec84dc03cc8e4e10b7c3941424b0e50c0b801db2364a8514353105c01c9d214c0086e1a99161387888b4ac1e040f0aab920a9c87ef1c95a1dc40f7807c40d4c81e057190852402a9014a40a4ee46e0fdc077e151d8e4950a4838ca55c9054e543a8b09c718e2ae45c642149c0aa4052903fe3917943a8b09c718e3897169401ed90f6087f703f0a1698721a05701c83216c1c77c18342626861711c4078243d3023c43c3928a5463f2e27057e238fa4212816155aae06ad424ba19d00930e38608aa984a11422dfa547880700436c01b680e600e7f6a8d37730fb938eb51c40a29571b631fa2bb004554839217110e56872d436c01b780e7207022b010488434501af01afe048d42d738cc8e2aa10b80dae86d9436da1b7d0db006da036e01b800e5c06e603a581cf06462c7220baa046e0b7704b202d681fddc62c1ba15aa859de0ffc0ffe1c50215780abe101343a4a1d2d0db006dc0374037fc0db6073b1c598e2bd0f9e86720fa507fe07ff01fe90ce41fca1ffc0fff1c51a19c80eb2077703ca81d9d714a360e0f3b1c550ee6155683ff03ff846801fc62b82b772426e01439c4d41bdd503c55760fde07fd03e3b8948d6721c5130a8b5060ff007d4162e01df80f3405c01c44a3ff81ffe07f35bc3876b962e0dfb40ffa07f802f0a3ffc70d2860d030b8185022c6877e03ea01e680ff8076b42f628e200e72873a439da8f100db006da036e01ba00e6a0e7e03a101cc40dee354608ab0ffe07ff8e0710a5c052c03f0a1df80fa807f343cd01ff00ed687e443d821ed90b4c057002388e0fc18feb84c4212871556fb0b31402c2aa97c65e42c6852a531fe1c118c81553160498022aa111c088630fb420b8a54938c4a98c6bdf074243a221d150e8c86d8036e01b780dc006d7037281bd40e58073803760715408aab1fe02238bd40704604974229212605b0e841702e98a5496bde718a094823c451708718852a4b7d8552fac6883ea01df822c6b7f3063fa31f90f3438134212ad449c07a1b600e2807356fd331f103fe01f850f4ead4042d307189085004260339a19d50cee8679433da19d00cec0678033d019f00d080687035681acc0d6e06c0034601af80d90a8761ffe0744436e01c0450c428750ed70fff02d80de046fb21dae0bc2864e46ff839f809ceae7142fb81ce90e7686da036e01cc40e962f8e4314013dc970c1df9bebccc519c143ff80ffa07f803ea01fcd0f3407fc03f0a16986f46860d11c404c4d47880739439d21ced0e7886d8036d01b700dc006e8037301bdc0dbe0455424babd4008a4887f02228105c525687a74e31210a00ce68675433ba19e50ce80676033c019e80d080687035681adc0d80068c035f2a159bc60c7f80f4eb7894e31210a0084c0673433aa19dd0cf28674033b019e00cf40684034381ab40d6606b7036001a300d7ca876084a1c5559790a5410ae4b0d657e62dee190c2b7e8084a20af5c1d06c54363a1b210ce80678033e01a1c0d18067b1519871899b641e816c1c37710f13057b6057360e0f4107fd162e01ff81ffe375c42af0404d0ce4074943a621df00f8207eb03b4a1b600dc0239b0b6a057e80df015c4353f07ef03e385b850efc364c42bd8d9ec2b82b38543068db506e40372142df017086e7e852f0b6a057b06e88873b4e4c01b700dee6a7e6e5412594d4fa1bd56e4a1bda0a9cb72e19ad8c96063a61c76424ba57b00db006f6437ba39f80db406dc039881cec2ec84966091c1c981b9521491b48457b06c4e9259436ba1b650db006da073f01cc4bb24d9382a7415396dd8371c42e1364d82f0a19396df0848e029f0111408aa86e84374a1bad0dd886d8036d01b780dc0073903a481d3c0df40708038b81d18391e063e42f8818a00bd8865c43020dbf4265848da0a4805590e56247cc2aa619b663a804014d4fa1bd50dee86d8036e01ba00db604554e37a1080bfe410050a5e1b70429d85b502bd805be02e10db64092e86f5437ba1b600db806e8036d8115538de84202f8b0467022287260282885db24b3054e5b0b093a0415e20bd1b52a14900a5005260b6a01ec10f6c9b7042e10db0d5b72b68932a136b75b13ada600a780467036ba1581282886d80221857110a3e9e2e0802858e024ba1bd50df086d8037001b8c0dd0070c039701d3008aa95515b4e2111908fc04116c5532580e56216f86d320497437aa1b600dd02db96d21064e42c701749b164da25b48412840ba20455488a21ba50c6806da073fa3c083ae01fdc0ff807d303be81e640f8cd9f2080285e143272b6e50a7c06e8436c01c685b68865302eb8b8f10c0ab70264c0153a085a10c6436ba1b650db686d8036d01b700df20714039a839f80e84071b039301cc40dee072403a5857050a9c90630888ad9690a4805281b172cdec0f60848e0233814f06a8c128e6cae848e18e9b62e83272125d2ec885da429f019b00ac0848203e31c528db80cd6cdd2419390ffc0fff1b2081e1d0f10078243afa19c80b5635cb65e10fff03b5a784c2b8286721b178d8d90a48052d18e9a1238d1fc6d64177e9a3b11f6a5b7009521b9e092f05c30fb904974256a392832e2175c2ef414f40ac0851f0a2f05e14327257b06c3086d8037a81cc049e4125942ed219a80c7c85f1099605748b7841ba02ba457120e288717436c01b780dae06f5037584318823c15391ffc047902950d81d0fe684b22dc32c5c03ae0458d0fde07d403e381e680efc16e143ff0d78d0b4a1e13519708cd90b5a042a03fc81dec0f2e07c003e881fd00b80cdaa0910854e433aa19dd0cec0678034801a305466048d42a1811b425448d00693635d31ae3a16f80ffa07dc43fc0d6440ffc35d64e2d2d4683fdc1ff83d0e35130ff7064e43ff01e580f2e879803c72143c6b2ab51a1a89a184c38b4d7126b28842503feb5bb839ca1ce90e769e87505e81b600db406dc02e0b5a59ada81f712b82850f0f4381fe1a89c1fe00fb8864e42e0857050a1e35135acaa1ce50e74873b505e8184c0db006da036e01ba00e6a0e7e03a101cc40e8206f7022aad5190958044f02ef243450ca60662031c063e8287b58e9ac5218346b20850f2b8315c143fe8ce150fb4b0545a8d1c5a8ae0a143c0efa07d303fe0d4480fb884004200a1ff46a341c5a1ab10d50d0fcc07e71a89a1ce50e74873b505e81b600db406dc037401cd41cfc0742039881bdc08aab54642260113c080e87a94204011100806a2c50f4504004200a1ef81efc3513439ca1ce90e76a0bd036c01b680db806e8039a839f80e840731037b811556a8c844c02278101d0f50840802220100d458a1e86092e84450250a9798200210050a9cb527430d8d44d0e72873b4f43a1b600db805c1037401bdc0fc484555a328100d0810056b0203a1134089807ab424ba1424088a22b60f4904004200a1fe06a269e875528ace4858a234650201a892c08101ca90f5b06d7436fa1b600dc00742039e04368208cce160800841702010d3486a14b50843e181fd9a5841ee40fb2d2c20802b4ec47bf0ce15208c8739439da1cf10db006dc037001ba00dee06df0203a7168417a0455422381ee908860577024ba11c0089e07a84e38a1338cd7c10056960861b19c2a41190e72873b439e21b600db806e0037401cd40dee074b036f8bdf8080e9c5a03f121155672404430e388125d089e1eae080284884326a17180b8e07e703f681f59670a9046439ca1ced0e7886d8036e01b800dd006f7036f8101d38b420bd022aa1f7508860577024ba11c00b76844f06bfa1ea50ce8069538e307fd1a568d29c3ee415390a1426e002a7214284e909e160ff0040159c2a41190f4e8739439e21b600dc006e8036f8716917c41ff80af6042a1a43214300a16050f03fc81dec0f2e07c003e881fa80fe807a643d62170063f823a5116288eb1986c1e64683487d303fe01fdc0efa346a43068b1510d8a86c74364219d00cf0067c034381a300cf605c0024421539474c346c42450122c095eb51621ba104a66ed07c603f70d11d0b7c07fd68c7067356ad322882f0a19395aae345343100188821b4874243a1a1b600db406f503840125d5aaa853e39ef04004244215390bc0b41e56e1210080ad205a61168a16193946b096686a840802b48d1040ffa1cab66ff0401486d21d090e8a86d8036f01b5c0e70040745dfa2ef9083e435a0bc2864e42e00d07d0bd206200311043695aae074243a1a1d150db006da036f01bd40e100738024ba2efd09441cf75aab07fd16e1210010b4c2c0e394f07fe03fc81dec0f8007d103f501fd0678085c018fe0100167ca84dd19cf219d00d0e0691035681acc67dc240242d30d005083a2d512adf040042442178108068677433da19e00cf8068c035901b205466058c023e211f508dc2f7812260ce8c80ec10010bc085690205012f40b08847d43008bc5d519c10010bc087fe19ea210080ad233140b68816110fc0860119eb0b28059589015595b07fe0266b39382002cf390838041d15280a97d693c10010a9c87fe0201a19cd0ce80687034a813890a1207ac51d30c77008a21f82672085c019cf219d00d0e0691034a81acc63f804004244215390bc084e142850155808fa840a0ab78100d0cee8678034601ac8474c31dc0246abde00b18049b024c813050ad005ef0b310673034501b1454662c5403ff0cc505a8a989011d281f8108a21eb20d2aaa3466e705c017190b15009c08695434c219d00cf40673034501a256a341f4c0f32075c670305a64ffb07fc19bb16e196a78cc5058a816d15b85064e424701744094410b0476f04b2162e01df99b341a550d308674033d019cc0d140689023ea117990f4b8c866280570162a058582a72cbc066b485be19afa14a80b80cc2e0f129b700e14a15390a501ec26658077d19aa81fdc660ecbd60a9c85240294014980fdc0789597b81f180fee07dc597a01f850f6087b64db82170864bc23de4356a19d00d143331486321b5d0db286db436c01b680db80714039a839f80e84073103a58a98c888c5b50640a94a8024c0c994856410010910854e42f0211e40a54330b42150c860662a8456022b81de00ee8847b42d301a1d0d128674033d01b140d5e2c54393907f7661906ad4357a19d00cf40673034501a245466c8560f8ccbd60f72077303eb01f65972415390f00b2f403d0a142865ee07ba597e81ee50870c80a0af61c2942e10c9780f76a4582da52dfa086331ff83f732e498ff243190daead5864ad3202553c071690daeadfa036c01cb80e6a0742063fa31f96462c92a64fc874243a1a1d110e8a8746436c01b680db806de037001b5c0dca06f5038d01cc00e72073d03a481be80e10072c039c01bb0652e84791962a82bd6512842502df3218995282efd177c90d6421287168657404ac024ba17406572c81a0958cade0b800b7f0fab040142f0a1939092e8445029f017690cd40669020f8101d0af0045242078ca7909f4862702811ca882df0ca6d084a1c5a19032ca1164521f720802840d020784fe98ff0c8080fb8842a63fb328a18ff0c80808aaa0af0839216f86516b2580af62125d11fc5e5e65021e0e218c1e260c9c8bbf45df217600bae415a092e853e16b7a3bc82a723bfd0a14c94218fe8c7e592ba11e438a485be02e18170864d090c6436ba1b655bf43256036c01b680e5c0735073f01cc464621764222331fe18ec8c9883ee417542630944b28eb054e592f01e9d0a14988a0c1c060f03f0a451c0ae005a63985048e63c732450f1306db436fa1b700dc0074b039e31e583c1216984c44860e03078731d236471690868042f036dabf6c36fcc835084a322e4e2d210d0085e06d7436da1b7d5bf42a78036c01b700dc0072e039a81d2c0e781c5f0e96a19390b1c048e6221320703ee2c8a46430321f63fb31fc5aaf04884339a19dd0ce80678034381a305466225f091b31ee6429040042442a8cc091a847d5234a79496f70b7cc5bf4b8965c681002080284974222814f8083e31fb4207b1ef98ff0c76464043208421507dc9903217003ee4c7f43ee4100563c484045fad0401586ca10118e3c82bd8eccbf7187b48f6d5c64b15218fcb1f1436c01c1c09f485030229213ad0dcc86da0e0b073903a4b1e595b00401837aa1bdd0df086d8036e01b800e84073b03a6031fd5d1431fa63a65b525fdc8497437aa1b600e8431d963a505c016a78b151168cb7b85bf4206c0823a7224b89414900ab48e3a092e86f6437ba1be10db406dc037001b980e76074c0e2f845282f0ac5ad63480c7f463f218206360849018dca17040ada058a438f216897f2416880af4871a438e21b600db8072e039a81cc98b9ca9e05fd2848e0327216380b4404ac02bd21c690db0072e039ab10f8200a17850c9c858e03a121d0d0e88874543a321b600db406dc036f01b800dae06f5038501c380e340730038681cbc0e200720039c01bb008aa84430209010400822058a42e18170462e61047024ba4228605c84ab0254817790c16060a155ca174960ac855a0330b05883272163809260657032c817480bbc85a10bb5040158b0031fd0e888746436e01b800e4006ec02c42104822ac10050bc2864e42c70c41c624e86e84374a1ba90dd686ec436c01b680db806de037001c280e1c0730039c81d240e10070d073f81c400e400717039c01d180b128588463f2170c082405f6020a810500bd8863213c78181c62648534029b0195c09f418aa0c9cafdc13c928e7840de2f8e4331015640bbc9414425530598200a19390b1c045542218104808880588438f21c7d0e4086d8036d01b700dea07300397839fc0e6e0744063f2c438092e84ac17c785de8327216380926065702e9017790b465d920c9c85c102c4a1c790e4086d8036e01cc00e6e074405df240a863f41005080eafee436bab5618774aafc08aaaacc0222831fd18fcb0ee42262fd68200a1638080e86d7436ca1b6d0dbeadfa036c01b680db806e0037181ba00dcc074b039e011555d141c5f0e7384468200a178554f030cc0203a1b5d0db2adfa036c01b680e842e49438d9859984b21ba10dd286ea4375a1bb1557e2dee036c01b680db806de037001c280e1c0730039c81d000e9206fc0386839fc0e200720038b81ce00e8c0c7f463f2b72c473c1c5f0e2e2860c0b86044c0200a17850c9c858e17eb25d900bbc84a203310127c0cb8862a4335817d80ac0858842118109182cc100508aa844c0227010880840042117eb2b92509400445024e812840db02a57438501c380e60073902e18c1e40b10871f439021b680db80e7f039b81d114bcc178560dc0c7f463f247290bec071942f621b680c6207363b6905e14327216380e86874443a2a1b680db806de038681c640e20073802b7a17790bf005fa02ed28ecd0cd2066c182b214ac0a26146a0a6285120a47040142f0a19391ffc058e032d0196c0ef405e502f381fc121b484b203a121d0d0e88874543a3282bc0db006da036e01b780dc006d7037a81c680e320720039c01bb008aa907242e08c0b8080e856f021105888200a10100824bf16080285e1432723ff81ffe04dc030c0c0150bd606200310819680cb6077a02f28179c0fe08768486d212c80872074243a22ad59514a86d8036e014500a5806d7037a81bf40e021dad0272a108409b6844f5fdd300303e3afef8200a3ff81ffe077503c981f950ecc84b2021c878894dac8735439c21b600dbc06d703758ba2108aa844e203d2fc422c70c7e43a121b600dea1c87092f05e143040bf890dd0adee036c01c682bd41155088605a2024ba15e9224a1bda557e71b20db806e00e96a1d2c0e78717e0b1c0497437aa1bdd0df086d8036e01b800dc606e803a101cec0e980455463fa31f95d14111a0af41622080285e147ff8be8d096c04b703b6810180bd007604259010e409ca8dff438021c050e0686d8036d01b700dc006f5038d01d240e3206ea039b81d100e442f7e022aa31f923949ac20efc2f934258012c40aba0497437aa1bdd0db006dc06ff81d080db6073b063fab8fd738c3ffc5cac2f86421c876b833105d28327216380c54a06f0331015810bbc84ad2ec90fff17360ba205ca6076b5733214b00a5cbdd20b8223e2432721704177e9a9a177d040042442117408be405e54f00789578aa1d090e8c86d8037001b5c0dea06ec022aa21fc20e4aacc02df0bd400f8c079903ae01fb80efa07f703fe01ed908e207e443e981ec108c22adf02a721e9d0fc287ad5569814e17a6c1005089a044f207f054e42f0219350a84050817612bcb10c4806251798a19d00d0e047a42ab8a8cd0d16868c4346a19d80cf0067c036b01b1c0da805e34329219300c5c89e60bc086a803628178d0c98babe0bc0aeb943260bc790ce8068a03628a8cc0bc6847a4321815a812fc1dd80d1105e0434381a7008f484f45519a25f80d1895540bc7064e463fa31f90c46062b1784a1b605dee85be05dfa2ef90cc4a9e6080285e14374037fc0e3c11f0022aa162123fa841102110182009ca857a42828136d0e3a86e01bfd040042a721ce40e921c5f17450ba580ff8077d03e301e640fa607f703f701ec10f6c87a743f0a1f910f5a853802308142008e2054217612bae50c96064c1766219d00d0e069c023d212b85466a2e11571a1a2d08320418033b01a84280c17810bc2864d432721b140da405e34329217b40cba621a0910aac4023dab760091a868755198175408929e5e0bc0aeae023d21a1d5d428674032181aa00d8a05e3426a051e820021539095c2a33517081a290d168674033b01a700d522ae3420c851e820021a1d0d108674033b01aa00d4e051e428b21064097cab5a0800848842a7210ec0878043d03a8a1d4d0ea88752429c0150953fc17853110193a080285e1439aa1cd90e6e8738436c01b680db806de038d01ce40e320720037581d1418fe8c7e4e2e217042dc2845548e5120082f0a139909cea78f02fb85ec87ff814905cd0ac270ed70fff03b5a193950ea184a0aec0577c54f00c7e422aaaa5d553c866b0283012ac09421e0c156785de96f70b7e85c7eb9460b861c0c5c9f2e4b505796e182980170c2ba8198d090d0fff1707076b82f0a16380e30071e03a1016210b128c7f42fb017042b7c1005086c0431080f064e42c701c8c0e4a074902c6819710c68169208f8acad448904004362a1b1d0d90aa50433a019e00cf80470034381a300cf62cad08072de90200a1df85bf684041706831f90c682e0e170901f4c0f4e87a043be81f180f3207f703f70b7683ee410d0208e85a30cbb85de8c23ad5283a121d0d415e86d8036d071680dea0749037d01140092eadff42510b6196b6c19395b7e85de453fadba8a990401836ba1b6d0dbe86d8036e01b800e84a8d60e6a8738436c01b780e8aaffe0dd086ec436c01b800e8caffe557e2bfd43a121d0d0db006da036b81bd40e080708162e011400efc049756e4904796a78b7313cd410010d14868c433a019e00d0e0677023da118408c02b674269840383fe2c5482f0a17dc264c10050a7c0445022701144080e84eb39552d5716de96e1821105798200a10351dc4b5090ab42da90fc305d70cb90401422aa11380888044522b3064e436b81bd40e921047424ba19710dd285d10cfa21b683a74b64d5b422da515f987a09668211c054a02a5f5add04884339a19dd0ce80678034381a30474c2a330246a11f508f8845d0238a78296c30b63d0db0044e5adb072b039a81d0818fcabfd15bc0125d0b462d700bbd063402eb831f90e84874343a221d150e8c86d8036d01b700dbc06e0036b81bd40df4072c039c01bb0092e904751de22ef90ba017120ae8b49e0802864e436b81bd40e922bff4203a125d0cb8874343a32110c0ba206da037001be80dd804a342071047833a01a1d1d341b603a141290091c91aa4f341e960db006d738ab1c55208f2a334cc7ad0f8362a1b1d0d908674033c019f00d0e068c033d8a8cc5a8610020ff8b50a595a8d060f8eb50238aa612a58b807ee164c0b3f51ffe076b42ba011c054a02a5f16820b49c0f40a875169401f850b4c1eb44356a1abd0ce8067a034501a2567f4afcd634c12210bc08fff16070b43c2ade86874344a8e940ce8067a067f01a081afe06af02c2215a00ace05e342d7013484b94841e4253844b82a7217810aac2a334345219d00d2a06ad0270a161109a4678e0ce68677433a019e00d0e068c1519956f8244219391ffe076b5657a1370580eacd04339a19dd0cf68674033c019f00d0e0695034601b20474c2a330246a8b4408fa847c424c01f8508ba0471123501ec10f6c8497429d81bd50df086d8037001c500e7c074203a60158157fa854915302c0682002100d598a85731159a1ab50d5e8674033d01a280d12b2b60a9c85e0565b0b2b50d14868c433a019e00d2a06c702f1a12f4595884e24238a2338344a8e940cf407ad43578624008a21f860f40a87959052c9609110488565009e30474c048d434521a2d47580674033b01a540d28b2660d0e868951d2819d00cf40693034c013582704183458f0b2564f18913a0800848847ff81dad590407a0562a21b150d8e86c85528219d00cf0067c023701a1c0d18067b1402048d82f0a193950ea28a5463f2b1a4529e862703140b16d543c10011ffe040203b5a15d008e02a50152f8b1500f40a87516340b1190b4c07e1551d2af982b40159c39a0aaca42d7019d054b486870360255bd0cec068b5467087e08031c55436da1b7d0db806e003a581cf0c43417810c1c060f0bc704004362a1b1d0d908674033c019f00d0e068c033d8a8cd3cac12210b0486ad4357a19d00cf4068a03448a8cc08faa46915180123509342bf143070183ce61412210fc8914702c121ab50d5e8674033d01a280d122a33023ea91a408bc12360e6aa8730e6f1d340356a1abd0d6084890257019d00cf4067c13dc81a280d2606b6034481a6409c09cc1023e2892c09ac84a60252815c51ed41698394605a610e328b450d5e9ce648d3279a0f4f05e053c9818f90c34863602f688af03d6c1ce40e925c4a0bc2864e463fa31f90c500627031a018c80cb8a2ab0bd92388105e931387ff0ad5856ba842515ad81e81085c1c555452aa1d40dae86d9436da1b750dbe8623063f21b600db406dc036f01b800c560dff038601c440e28072e039a81b980e96070b039e05c4838be07f342f0a19390b1c04524252012382d360bbe42ef216f80cc4065c42e9215300c6205b002da816d80ac085ec4b67a17b40c4e04c6028ca13910a2684cc0223814700efa075c15c42ae3808e005e04326aae810c3c0fbe42d3015c00b3c841e558906b882a721fb857348551023e27315565415390bc0aa50152f8178d0b5c07a743d6aa9690a100501496886c182a7215540aa007e143d6a15c158b4153952a4855502a801e9d0fee07ee03f0a1eb5552605a602b801405561486a042b4a798837aa1bd90dee86f8436c01b680db806e003a101b980e76074c063f25c4838be294f420b84528345a1a310cec0678035481a900a201476080e843a51c506d783f70ad650f40852e0f6107a055438ad403d3c17850c9c862003cf21eb90a5ca2960eb807f703be81e81567484280e31219cd0cee8674033c01a440d38069b156c01ec10a5c28a54aef8188c08aa887f3cc3054e42f023ff85606852402aa815400a4e15d81452a577c50ea2af903db21fcd0c460455463f21f8545002256043f8111c0c5605a6153d041c90f5a85be02b80ac450ad005690e682ac2917fc04700280a10790d4486780d0105824356a1ab90ce80676035b01ad14cfc10010bc08403433aaa8950cec05e23bbd07b042970a2952bbe0623022aa21fc55f21cab157c2950905eaa2c82002100855d68674034501a685466156f4344219d80d24069d156c1e6182a721a1c0d22069c156c013d10aac55be54761e260800840355498102427a41b310d9a8674033d01a280d122a3308f505e042f704c0820023ffc325410b20bc087fe030921788308c176909cc96f30e6107424863aac082f021af01afe06c502f1a16b952d411080a9c84af022f2a8f9097112482f0a19390dd086ec436c01b81545419390e84874343a2a1d190db006da036f01b800dae06e5037a81cbc0e2e0738037607168208e0560422aa1280092e908a02260177921e80664222904390aef857603094045542b021280092e967c0256012ad518c1001091084410221101782e6811f509388688433b068e839c81d240e8c622a514a95df0aec0612808aa84f902228775c2b0415390a102a7b48f884f28871854e8f4c1c5f8335111483272170454ae85d002e78a97554d29c5a436ba1b6d0db006dc039a81d2c21362efa0c9c9e87152481140177c85d94ed10c7f463f25a6cbb2418a032e41af1549c1af6349c04974e2d199982f0217f40bfc16f2177e8735436c01b5c0e721c5a549305c10fc906c54363a19d00cf0068703460a8cc23e410050bc28735439ba1ce149d006d8036e01b780e34072003a28628923fe31fa086e5f1e38aa86db436fa1b700dc0074b4713174c0244291342a748aa82b0410010ce6068a15148403943a831f90c685bfe0910a469023ea1174246c19cd0cee8674033c01a440d38069b02601e6194be8458d0f40a9bd0ae0a3ffc0eba076b4339016b40ffa077e024421539538c29f514fe8a7ad5386851403e381f850f3407ef03ea08f102bb00497424c01235095c16d2539104884326a17140b8c05c803c901f3444641f760bc2864e42f5017ac0c40065a032d8179447882876514b07d40244215390bc087c703f0a1e680fde07b64aec0577c309423c4024ba1155093004a00223812350ac0854102a381eb50a1029cd42b4015f40bc6862e02ea85a082f0216050ae205e343121de68232811b823d414b00a5c07b643d821fb80fc296d202d7015c14c7415390ffc0fff03068160015fc075d03bf01dad0fdc07e143fe81e680fa807fb43fc08d000b5a299f4296014b80f6c87b054d0212b808da047a4230816b94c9411c5170ca1d4514a8c7e4311818ac088e059942d02172c0ba605de439aa577439bc14b00a5c07b643d8211c40b7685d545c306e84374a1bad0dd886d8036d01b780dc006f50398039fc0e70074614bd0497843f811080fdca5e20ba017640bbd048842a721235094804ae03d021ff81ffc0fff03ae81f1c0efc076b43fe81fcd0f3407ef03ea01fed0ff005ad022aa1ba12cee86d802ad014b00a5c06f503db21ec1092e846d023d2116c08c2141442e807e483be81fdc0ff8040042f021ff81ffe07a743b5a1f180fdc07e143fda143c0b4c2930549a81e810c1c060f02f1a1b150d908674033e01ab40cf6040342b4a7fd820021221525684420220a83a82002728c52548403422081371494c8f6c3d041e9d0bc0864d43ff03ff81ffe285e430e0188c0c4a0624146fa12e009dc04ed03ae81ff00f8e077e03b5a1f180fdc07e143fe81fcd0f3407ef03ea01fed0ff0234002d3016b44fce857114800a2950c1a061711c408f11054410010a9c85e04326a3ffc0a58052e03db21ec1097c04034339a19d50cee9ca3433a019d80cf00bfe02fe01a1c0d5a0683035081adc0da6058243292163c0a88263402cf227fc22541f1851b885a60fc3040054488100d0ce68675433ba19ed0ce80676033c019f00d4c06ad036801aa40d1806d3036405b85515c852c0297012210a9c85e04326a1ff00fdc07e143db21ec10bc686524e51a15c40a88064a029c02ff80b04851e42b3811b40c88048d422e851683ff03ff80eba077e03f9a1e680fa807fb4339289a863fa1d090e888746436c01b700dc006d7038081bb038aa555a0ffc07fc03f0a1ff40ff687f80e51a16b450ea67de0ffc0ffe07ff815a44f58075d03fe01f1c0efc076b43f701ff40fe6879a03f781f500ff687f811a0016b450da2875063fa18344710061711e20782505841d090e8886d8036e01b5c0e7207010e2a95808244214b00a5c07b643d828b3908be046d0206212352e9819f6080285e1425b012dc2724a00c0f8c040042f02193550382840430f0187c0ca00fbe42d30a10d0d38869d434f21a7d0ce80676033d019f00ce6068a034401b100d6a27130807054e4279a154c278c1001091087ee03f0a1698506804034339a19dd0ce806780343a7d782b48a0c10ce806ad4ffb0488434501a68091aa829433b01a211d3415391ffc067e034e81ad00d86040c4f30a166508c0053a0b9d06dc036d9c558200215390bc0864d429c8a02c09e884f342840187c09d2869a434da19d00cf00687033ba804820021a710d3a8674033b019cc0d10278c0807048842a729f910914048b0257a7fc82b805828200217810ff807f703f0a16984fce85e202b889fb10ce806730201a15a44f189ce90b050687034889e3008fa845d0981040042f029ea93ed410010bc0a7d603fe01f180fdc07f703f0a9ea80b4c04034e51a17b8e6841a3122741f850b4c057103e3010010910854e42f021fb84f72058242c2a15a40bf804034339a19d50cee8674033b019e00d0e06b7034601235095c047c4253012942d0410010910854e4356a1abd0ce8067a033981a280d1204034246a1028e2dc117045929e320800848842a7217810814097f02f1a1b150d8e8674033c01a1c0d18278c023ea12b8246c15390a149aba2146160a095086740d1f047d4230040391df05e18327219710c628f060bc2860603048c7e91e1054e82f0a1bec0e180517428c217e4264c12214eea2780489d07b0429587b68200217810d14868c433a019e00d2a067703638138539949b5e0800854e4221014e4095e047c423ea11780fc2a767434aa19d00ce68912214e1972080085e04326a13853964041c0201a19cd0cea8677433ca8b140ce80676033c019e80d380694036001a6c0da606be026b213a40b5c05760300013c90b74862502ea06528200212210a9c87fe07ff03ffc0b3427281383a1a550d2c8697433a019d80cf00673034501ac40d3a06ac035a01aec0806858c02d3891a4091a8442029c89ba10c4804bb09e9054e43ff03ff81ffe0441025d013890d2a8696434ba19d00cec0678034501ac40d6806c3035d816300b4e23c20200212210a9c8ffe0246a12b808fa840b0230016590b2a86250b9d04004244215390bc084e14e6509be0080684d2020e091a40bc6847c4363a12bcbb7412210ffc0ffe07ff819cd0cee8674033c01aac0d6606ba034601ac80b4e058c1227212210a9c84420257811f50936045e02b605958200217810d0e8689433a019e80ce606c5034c23cb887105e38200a17850c9c8fff02c701dd40fd20491032b01d990fae9e22439aa1cd90e6e8738436c01b680db806de036b81c680e7206e4073f81c800dd607450e2d0411847828455463fa11190c5484040209017900b1085a20af5057b03be81f4c0800848842f021ff04d2884b3025a81e300f2204e2434aa1a590d308674033b019e80d14069d0344891390a9c8442029c84ef8244217810c9aa654134209a05088204ba027121a590cec069d0278a13bd0c3805324c45064d432881f99311410010910864d532f214c80f7c048a0246091604804a66802c2215a00ace059202c9899754c5c06740270a19cc0d1406c50201a13488364999409c29cca4c9f0695434b219d00cec22bb434e8189085541fdd31141a100d0e069c0356816150b08859302b3898e0279412210bc0864d42998187d311410010910854e42f0219350c02041d12060100d0bc690660339a19dd0c38061f033a019e00d0e069c034608e98091a84424845054e42aa014e00a72988e0910854e4257011f1094a04a60b3b054e434b21a610cec067a034281a740d1204f242aa014e008ca11f647ec245812fc0972d0ad204290220812e80b0884e2434aa1a590ce806760358819f80d6806c3036501031091085e04326a98150b8a05c802cc218900ae6178e0b18048842f0219351ffc057312108178d0c4805f042cc2126c0cbc173a0800848842a7219350d8a86c64363a90310ce80676033c0109c0d0e0695034e01a400d18069b03698138538e2041d020e0106c09d2058442c2a159c0b2405930279215500a9e0539029d011f048d825cf0246a19490bac12a20ffc0fff03c901f351f5c1fb92e4411c00ae816ee4b1c240212cba109439888673433aa19dd0ce80676033c01a540d3806b3034801a300d64058c03c4a1e680fde257142f021ff81ffe05c208a3891b10fc287d403e381df80ed687f803fda160549f420bd11e2015cc2bd8252542f1a1bd50c4806d802cb21ba010fe11560bc0858642c2a15a00bc6a2bb4300819d00d2a13864978842502150731115fe057e0339a19d50cee8679433a019d80cf0067a034a81a700d4c06b3034801a840d80068c035901a940b1824ea52b701e250f3407d407ff892f83b5c10050ffc0fff03c4a1f850fa8079a03f781f1c0efc076b43fc01fed478820bd127d057b04a4a86f5437b21bdd0df086d8036d01b700dc006e80386039f80de006db03a60115530909712443f8111c08a2044e02358574808fc07ad423c2101d0a3804110288894e80c7ca52f11f7113a82f0217850c5605a303018602d0bd8854102f681405099e178e0c7ca2af031188e780b30851b02d8816c80f6084b90a2b048842a721939092e84981279212350db006e8037d81c300e280735073f01d342b88845542358574408fc087f02508110c094004470b89217790ac085d302eb8168c0a8204a8432e218f90aa82278031188e78099204f4428d812e43d8414b40a5e07b643d8212e4329884df4321992e8200a1b5c0e921047437521b700de615982a65246c122fa4e1839aa1ce10db006de036b81bd40dd6411e0f12879a03ea091d148c2246811e201f850c9c8fff126582ef9177e85d702e80173c092e86f8525f01b800ed0074c0cb90735439c21b600dbc06d7037a81c9c0dd6049742d7891900ba0046834df07fe0e2907fb8200212210bc0a44c1238215a00ace059102c90164c0af805e35243a1a550d2c8674033b019cc19fc068a034d01af01afe06cb036901a140d1c069d036881b54080685ae026909258091a8472020f2129c2ddc15390c9a8539027a213c9097204e942320191409388557032f819490c92062d0c05040042442178109c29cb20269018000806a25e433aa19e50cec067a034301b000d7c047542d7012982dd41ff81ffe07644e2907e382f0216112f9e0573457b078942e107e491c5a33e8e2b854e83ff03ffc0fd69c520ecd0fff03b5a10c8823c3ffc47ca1d7a0ffc0fff03c681ee00f8287624e2907818200217810d5a86b0433a019f00ce606c5034c873111e5c8e98246c12b921f410010910854e521ea1a550d308674033d019cc0d1406890201a8e982ade84af091b04004244215390bc09cca0270a178d09a405730300071a4080685844339a19dd0ace059202c9819d00cf0225e434e01a300d36046e0274812350a7213ca0bc084290220812e80b0884e242b981a550d2c85e3433a019d80c4806b1033f01ad00d9405f042c6010310b661662080086c54364219d00cf80695033d87310080684ba09c5040042f0210a80b0c858542b408aed0ce806950270a1804083a83be47ac842a0e62219cd0ce806ad03ea01e691f44174c2ddc57012f8c121a0fd487654e05878487ff81dad47c057060ffc077c4e05876c85dfa174024bc8f7838161e260f1285c208a396d191ec87a785ff85a082a7214280fc2840042f021698394623c64356a1ac10ce8067c036281a64399404e142712178d0974438a08009c64312b04a40247233e82579570886d017850b1c448e0c7c860318ff0401420f8114c080e840e0947064e42ed219713a5c1cc60c9c874243a2a1b600dbc0730038b9500834521a310ce80678034a81b1d125c71ac2a741a1d0d128674033d019cc0d8a0698449705e1432721638902c1ff81ffe1013433901d2d0ed28787436e01b6c863443190dae86d80256180b8296814bc0a6068b6470c8b1a0db01b8a0e785c4a38aa90212627048842a721ff80b4c1ca31168852703d6886ad435721abd0ce80676033d01a280d34068e034901a740d12048d512c012bc4688852402a9014a4468007fb4b70a10010c9c87f803db21ec10f4085480e2aa1b5d0db686df436c01b700dc00714039a81d080e96073c02b024c4c0958053d029d831fd0bbc865c4e7021e9d0c4605cb02f6811083cc2849c420504c08200211f508b8156f080707fe033907fb83fc08b1d0a48055c02af08ca90ffc1d532dc307fe07ff88cc40ed285a80ec707fe02d6816a43f041ff81ffe07ea42d6876582442193545a022f742e30171c0b90064f03eea169846248530029601e110f6485700238816ed1afe86c0433a019d80d5a06753d69079c518788b3c3c241ff81ffe042a0e51887190d5a86af4358219d00cf4067c034101ad80d8a06ce034481a644496223a0225016750b3e85710c611c6c080f22d5116b212210fc287a042d3015c00a5c052c03d821ed908e222e10e31016150d5a86af433a019e80d140689112c048d8244215390ce68677433a019e00d0e068c0246a12bc08ba11ea30801e2609b822d21167878983f0a169913a41140b70c14bce15415a40882045f025f011ed081898960d112287114416e182f0219cd0cf68674033e01a540d901c690e6505e38e3485e38200217810ce606c50c978403823001104097461de08009cc40201a15a42c24178518fc863e42f8a06f8c45874b915288a650db00735114805de82c7014f4451a86d8039c856010e008701436d01b700e5e07372cbd07390ac024c4c0e008701436d01b700e2407442d9f064e438a06c98868c1c500e6a056042ef214f4868c11403f0c16680b4c22752b8304e7427321318098a409e0e92874b436c01b701bfe06db039d957882ea066782f0a17c80be219960ce488ee0800848842a7210a80a541ca310e321ab50d5c86af4358219d00cec067a033e01a280d2406b4034481a6444a8123608bc11f60cea8679433b019e80d8006be3969054e42939cbb839aa55f439bc12bc08f8847d422e01174093604990201a1071121c10010a9c85e04e38871a40a12221b080704700807054e42f02138509c0850a0260a15a00bde16660fdc88860800854e42b9016750836041a0270a155823e48864442e8673433aa728d0ce80676021501acc0d6e079c4aef81155088e087f02cea15f42cac3ffc430e21c503b5a16b40a1e885209c484bd0bc70569021405868200271883122100e0802854e50f5213702cf815df0b3a8612808aa87894255812b0089e044c043f815810f5a853710c5a1b600dae07390ac02101d262607004380a1020088806da036e01e9d0e24073703a2014200bbc96cf42e5814500ae020463dd504004244215392da807a043c4a10a8394621c64356a1ab90d5e86b0433a019d80cf4067c034501a480d680689034c81235095e047c423ea117008ba049b024c8100d0b32841c02b40138142f01306312473ea0a9c8fff02aa815400aa4076b42d68143c437216d403d0214a83c4c10050a9c84dc0aef859d43094045543c4a111c095604a902560113c0898087f0293814a40ac087ad43db21ec10a76218b43d3a1b600dae070e039c81d002b008407498981c05081006dc039b81d100bbc8c7e42e5818ac43060522426601405408c47d20dc6156d4e9c8185d0774188c09560fff10bf876b82f0a19390cd006070c7105ad0287885840f4e862410bc2113d085c10010a9c85e043d025b500a1407894295010a839462166108b0100d0bc69892426901ac1426c138608008402025d073e92e76138a0a9c85e14227884b80f5a863e463fa180c426a07a04b6a01e250a54042a0e5188541089884960802864e422aa12a4089804440203a1b5d0db286dd436c01b680dbc0714038781d040e160560431c214ec0cd00512029081ed93120973b3967067c0d3304014aef84c4d08aa873c422601110b3f410050e848746436c01b800dae06ec022aa113080f410050bc286e84374a1b600db406d7038201ce40e1004074275817b1088804c809f904004362a1b210ce8067c0356819ec0806989202b90798077f459d4420c0c7f4ab6a57743a244c4d0c280739439d21b600db4074203a0818f90c7086660326a1e9d0f1285700312819490da486d3433a019e00d5a06773cc11d340bc7040042f021ff81ffc20094259882ec0f8207eb03fa81fc541b285ac0f8aa17850e7286d806ff81cf809c686060c3305e1432721638417c20bf42470797c0bd88739439da7a1d0db006dc038a01cb80e6a073e03a58404c095604ac02b0217790cc805d242e08619903a1f158f8aa1ce5203e567a1ffc0618104808260414c20b003f801ef43b9896770acf20749046a0a883a121d190db006e0036b81bd40dd8411e26269e8040e90493105021f714066207342d3206787ff01fc00eb01dcc43ec259dc40e6a06c38cd0ffe02d2816b40b5407f003ac01f6140e681de1ffc07e542d69eb28200a19391ffc065b03f8216b40ce410da43a121d110e8c86d8036e01b800dae06f5038081bb0092e84e3422aa1084ad1c3ff826269d070f4c1e1c824981250091c206b22c7064e42c70198c315416a8acf416b40ce417c71032081943d001f8608a03efe0b3407f80200a1939262695df039ca1cf108aa86d80370021fc089804ab025601c440e280735036f8101d0ac085de4204011100b9606640c3e815010a28077d0200280e10ad004c04348a1a490ce80676033981ab80806857202c2a71883c4c10012750859942b907290359c10010802848842a723ff80876043d021f01d5c0eb0875a02d6819c826269eac0aef87a000e72873c43a9211550eac9e1c436c01b80089804ab0256016980e280735036f8101d0ac085de4222014dc0b96075142cba14203bb413ca08008401424421ff81ffc1fdd421d810f4087c075703ac21d680eb69313430c016b40ce40739439e21d553d5815df0f4001b600dc0045543ab278710e280735036f81130095604ac02d30101d0ac085de4222014dc0b96075142cba7768279c17850ffc0ffe0f25a7c790b4a1f15439ca1ce90e76873c436c01b680db806e0037081bc41bfe0707038a039f80dcc06f0037f01c240e820750037b81c180e9606df0271a404c099806060d6707ed90fca85ad0fd7040143ff0458d0b5205ad03fc81dec0f2e07c003e881fa80fe807f503f027df03f0a84a4022781eb13f3e8548026da1010e6f415810a6e04014244215390bc087fe021087ce4080e87a64204014203e5604f4422101235203a868a4346215c80ce80678035681b1c33c61606092e84980fbea14100ac0853e0275015c0fb847850200c10050ae21f58024ba12603eea853e3ee50401427507dc00ac085043c2904004200a15390ffc05580250012780a7807af42108101d08a48408020b2135c0a0a056603da273bc0b02852503c3a1ab53a5872920a9c864d432721ff80948044f031b81eb10c5c04470255812b00ac085370f9c81e990a101f36027a21a710ce806a0036581b480a02860242a3019200ca4866d032e865c82c7073d914fc18a6091084420246a1a290d168674033b01ab40d6e058142c8059e8200217810d38869d433a019d80ce606c503570100d0bc6857202b405818f8c221fc08aa86e8436c01ce4f8ac7b8d3d641f1303fc01ff8ed7410050a9c8739439da1cf13d3006d8036e01b800dd00dff038a01cd40e9606df022aa138d202604210d670101d2f8e159e022207871095604ac02b0217790a6e05cb0c3e81e640efa07e143d6a1e250f4e85a60284015c009e8869c434ea19d00cec067303571e608200a15390ffc0ffe03f801fc50eec079403de81f380fca1dcc4b3b85f1c0e72873b439e27a6008aa959e03c321b600db806e003d521f793c38871403a581b7c0b4c044c02558404c080e85604222014dc0f468508027a21a710d3a8674033b019cc0d5c1c620c489cfa83ff01fad3b668672039ca61f8f11410050bc287fe0f4c017b12626060603e08138d3cbe0dff4380a1b600db806d7037a81ba8092e845542219ca98200a1ce50e76873c436c01b700dc006e8038a01bdc0e9606df022aa404c089e044d0d67103f839ca1ced0db006dc039a81d2c202641e60bc287fe0f38a1b600dae06f5039c876cc0bd89313030301f0409c690474a54870182f0a1ba01bfe0714039a81cf809c6860602f6218650e7886720aec01b80359c1e222b331cd30a9d1c620b0b05e143272180c0c0806060271a37fd0e0286d8036e01d240e9e0716039b8404c095604ac02b0217790cda6fb20802864e4f082784c3c3e1e27439ca1ced0e7886d8036e01b800dd00dff038a01cd40dee074b036f8115509c69013021086b383c440407483ca110c092e84ab0256015810bbc86640868a17043ee417850ffc05ec4989818543edc19390b9205ca0bbd07fe03faa18603ed410050e72873a436c01b681bfe06e60271a108422941ff80b5a05ac0fb707fe07ff01fc50c301f620802845542219ce58200a17850c9c858e0eeb218802b82863c0989a59dc0c760739439d21cf108aa86d8036d01b80082204f8037181c501cfc0731036f8101d088c9ace03152113808980491032983ff83bb61fce0d5a06b302c0a73e90b2c867542cd819d80d2806a1026a850182ed112f835aa19f034fc71942f8412ac24bc76610db006d7037a81cc00e7207490809876cc3b9007fe07ff01fc026261fc6080287fe0ed821314080e844e022601fed0bc2864e4989a16b40c42065b032c018f90e8a911c036f01ce00bb4177a0ffc07e9098987eb83ff076b426261fee080285e1432721ff80c42065a032d81fd50b5a063e43a1a1d190db406e0037e01bb008aa84110265a101d088a620e0ffc0ffe037181ba00e220714039a81d083b1687f543f8219c80b5a436a1ffc1d35424981250091c1d840eb707f382f0a1939098a1cde436ca1b6d0dbe84ab025601b680db806e003a801d2c0e78101302f6215810c060604029e819b432e475813ad69d393aab04014eb0a1d2d0db806db0255815810bb804554208958288099d5b8200a75483aaa84110ead012ac2b0410052026874b436e01b6cac141ff808aa85ad0ff7040142f0a19390ab605580226012b00bba866402a02130c080e86d9436da1b7d0db406dc037001d400e96073c032e217b10c0606040cdb040142c70104409ec111a3a4257060d8a86c8433a019f00d5a067b39f506da0e951ce40803054e42b9010980b0a86ad4357a19d00cf4068a03448715c866419391ffc06140989a1ce90e76873c436d01b700dc00741037b81d2c0dbe10130d670742c092e85c902e501f950b5a177a09220ffe0e83011550b5a1fce0802841102500101d0ac09cfb4327219ac0c74104702268638822a063e82002100d38c4722a088a13f60802845402260113c080e84eb026184fc8200a120d084004524283a135c23c41a250cf41abe091c114a0cf41a2608420407422921b650db41b9a0bc2858e39bb1582080306d7436fa1b600dc00e7e03a101cf00c5405ec4318863d827a213cd0a1013a60bc087fe02f1a18410d8a86740d99054e4285012ec2714159c0ae0730a0ce81a1e08008429225317720bc1048842a7210a83976048d42369c56820021539095e047c423ea11bc08b8100e0b5c16f2394c153a0a9c850a027121385097604ba325d1b70374905c00f13040f09f5044d080f060c0bd91ca308070509026684e18c94040382f0219cd0cf68674033e01ab40d90058642c2a15a00ae2178e0e72873c4e3fa1b600dc0042d037401b7c2ba45e5e0bc28603031c817b10be8718e0ad2161a0e9886e00df10401436b81d24080e90130221831f9329e115608028739439e21b600dc006e8036f8101d218c4ade0dea07490d4fa404c0a5a666e0a9c85092d2d04014203a431808881156095c046e08f9054e42848133c270c16983ef419d836541698c49414f827f41001084c04280807064e4c56018d432e446e82f0c12b823ec1005085e0434080f046c0257047c8200a10b80866101e0bc0864d4e160702d0c36061d03bc83dfc0fd01b700dd2210dc0870042d086321f650dae86d9436da1b600db406dc037c81cd40e84071b039301bdc0e48074b05df22efd20c605d30dd62172c0ba004473273060d03e39c29829699b883272707d0b920775024882efd36e01ba94daca1470d51419390efc1b700dd2210dc218c86d7436da1b600db8073503a102ef9177e90da063f26eb10cd4048e21871a770c9d04014dcd86f9108b00459022d01254092c077a0202812480ee0852d0242a1bc50de686d8036e01b940e1c0749038b01cdc0e880bbe45dfa6fac0c9c852142b0219a40cc819720c9c866c02a38197108a4866202d1863e8200a193936e01ba90de5a14d00a6a07b14296815810e288716438ba1b600db806de036b81bcc0dd610c6022aa121d090c8410023b84078dd2210dc0870042d086321b5d0db286db436c01b680db806f9038a01cb80e6a0742037301c6c0e4c06f7039201d2c177e90da083186eb1091c05d00861a43d10a5a1eda3672855a02969a2d8327217240f668bbf42969b598be386e7534721a9d45dfa14b409426cea3672852d335b040042f02147036e6856102b10158c0ee407b703e601f4036e01ab84212810e0085a10c643e421b5d0db286db436c01b680db806f9039a81d080e360726037b81c900e960bbe45dfa418c0ba605cb03e5216982176410e36021b250d7fa19390b1c052f0dac82ef9177e85ca0da7212400cae1ace438a21c550e2c86d8036d01b700dae072f0379843180ba48469090f0401439aa1cdd0e7086d8036e01b780dae06f3037584318d534193936729a39029e02ef9177e84a102e886ce9218c86d7436da1b600db8071403a101d2c0ac090da0336065c8a5595d48d3282ef9177e9b3408631a5e832721b5d0db686d8036e01c500e8406f703a584368092e85d90256819710cc815820802864e422c0116408b40495024b01de80924076f4297812150de286f24379a1b600db406dc039801d240e1a0e7f038b01cdc0e880bbe45dfa6c100cb8866c02eb815810a765d920c9c866403308518828a01df80c9c9acb421b810e0085a10c6436ba1b650db686d8036d01b700df20714039a81d080e360726037b81c900e960bbe45dfa43680b9405d30d6821240093005d0083181e640eb8077d03f701f910fb8914703d021f850b4c0b7e0b68a15c0287606ad4ba610ac8d5106a710c9c8534029a85608200a193935708534029a8124009261aa202b021c590e2e86dc036f01bcc0dd6048742432115508204756356c8491353b0401432726a882db81a9f42e482efd0e6a8737439c21b600db806de036b81bcc0dd6048742432115508206a7a0ab4053003f79a2d8b6a04978210040782471a51832724320d2e4173c84dc10dcc29c100508b00459024a81de8080a048f024901db90a6004370a438121d0de286f24379a1bd10db006da036e01b780dca073903a481c480e2c0702098985b3c2e24056042732141022941bc50de686d8036e01d240e6e074408600bbe82f0a1638177e8736436d01c640e5405b842dba17e02b741cd50db006d7037a84318092e84a9332716d40b6e0497832721638086410c6436ba1b600dda072e0235017490cc8684234720bbf42509a3a832721b5d0db686df436c01b700dc0073503a101cf0177c8bbf48230430d0cd431fa34720bbf4250868e908701f72273811560e6a8737439c21b600db806de036b81bcc0dd610c60ae90459024241ff833708482047f81fed0bc2864e47ff03ffc0b1c19d40d08219000c8205e6032a01fc90ed48432086321b5d0db00718039481cb80e6a056e05dfa16e42e945b85086410c6436ba1b650db686dd436c01b680db806de037181bec0e0e0718039481cb80e6a0e7e03a101d1c0e6206f7039404368cfb4183463fc3ff833da1fce0bc286280332a18f918fe85f2030185ec85df22efd0c9c858e0843a14d809260657032c867882e9415a02f1c17850b1c05af02ed2675c0b460c7e431f217c40c5484ca09f5058e0223266dccd9c10050c9c8ffe07ff810e00860043503b101d9d0ed0076a0203a1b5d0db686df436c01b700dc0073503a101bdc0e96073c05df22efd092e904602ec996183e399ad82f0a189c18fe85f409f7040142c70191c262016e6083c994d0d2b064e43ff03ff80b1c199b43faa19540fe090da43a1a1d15211406da036f01cbc0e700bbe489805de83ff066503fdc10050dea995e436c01c788eb41ff4cc741cd50db006f50c520497880a06c78cb016e18cc30125d0dea86d8039a81d0832de2efa0bc28476025502ef90e6a8737439c21b600db806de038d01ce40e92072003a29953832721bdd0df086dc037001cec0e98104632c3064e424ba1bd90dee86f8436d01b700dc00731039d81d30208c0c7e4b89102888510c7f8200a64f8c93c10050dea86f7436c01b700dd0071e036d811550b148412080f0589463f25c48c4244c5437441bb10dc01d1a0ce833fa0800854e4285012e409be84e24268010a40806992e4339a18900be086740d9304a9024ba1bd90db406f0232f05e04326a18700c3c07e247df2159c0b4c05944859059f82ba85e382002178109a004d1224104034340a19d0339c3ff80f3207a043ae01df40f8c07ee03f9a1f4c0fee07fc03d821ed93194191503ee2170c310462a20800840142a7216380af618ee0c520125d0dea86f7436c01b700dc606e8037881cd40e8406db022aa1211177c8447022d810400ba604074bcd01119082e044e03d6a13b00fc2944b0284813340a8418a10c5a04038244217810c9a85be02e1061990fc89147036c01bd4092e84a4022801f850ae016d14356a1ab90ce80676034501b140d9606d206bf0123508c405cd02da219080c86065242f1a192c09a2062c0c0505e04306862a130ca85be02e1817080db007dc48a381bd40c1e060e024ba178d08a006c543f0a19d00b4c0570035694258244212f031368429022001381091a974c0d2b05e1463f231fd0c664bce31480497437aa1b60c32c12b0089861d2208c16260cea8677433b019e00d42069b26b704bc02b4810a409c09875081906760cfd040342b4810a42c34109c0ae41616080085a602b805b452e6e16160db81cee18fc8c7f43140189c0cb886310bd906080af5044c092f05c3082321ce5210c86d80e6b040042f0215840ac407ca42d313a88206213892de219fa08028bbe439aa1cdd0e7086d8036e01b780dae06f303758101d0908841008ab06e830af064e43a1031f918fe913a4256019a80b46049742ed21bd90db41cc60af4860818fd07990c1e0614cc2041b6036bc19391ffe0534029a81f140ec4879b4298015810e2895dd0e2d04502aa306f7437c21b700dc0073b03a604c4cb8943ffc0f4087fd0be3876b82a723ffc3064180d429401f1c0ffa076b43d825f1422ac10010bc08fff0307818380fc8914703ae01df40f8e07fd03b5a1f4c0fee07fc022aa5f140bc68447043f85ff10f6086c5436321b210a5a0674033b019f00f6c867d067f819ec2e1404034213815d0bf34451c300e5b860e28072e039a85b2c2b041155088e087f03e381ff42f8a07e443d825f900fa6075c2ff717a2080304004200a1df40fc285700b68a1ab50d5c8674033b019cc19fc067e0b850100d082e04270bf301ed90a5a16d42a9b04d0023a041e8200a153908a0044e02288125d2aa286f7429681b700db604074204011100eb8077d03e981e9d0f5a87b64b9ca10010d2a8699433a019f00ce606b00b83840382981695886386f18200a19390b1c052f0b6a0125d2bd815510ada01bd50dec86f8436c01b680dc006e3037881c500e5c0735039881d30090684100223214ec0ac097a74329819b0b2f419390cb885da03140496463fc5b50092e86f5436c01bb40de204834208046a8200a113c089a4566091c0490024c05c110a48052d0297814c00abc07fd0b70a1155088a17360221812840f4087b042f023ff82ed8875c03be81f850fe687d303cc81fdc0ff805c202e18451c0fb885a602b80183c0c1c142542f1a1ab50ce81b160cf0068c091b04014ba5a1134080e86d7436c01cd40e845d7a0bc2864e42c7017690ca6066a2247048847ff01d700efa07c603f701f850fe685c202e181779228e07dc42e98512c2da2848d4356a19d0345415391ffc07e143f9a1e9d0f5a87b642e10170c0a1404b902668451c0fb884df4b68a1a650cf81ac20a1404b92e0b05692253040142a723ff808aa84450227011442b3c087f022181284080e86d7436da1b600db8073503a101d2c2e24860d03f9a1e810f4e87ad43db21ec10bbc85a30266814e00a1404b9031f2137d0c465c320bc2864e463fa31f90c64063425e904f44b7906968214812f008c61032084e05740b0904cd09bf1163433903ffc2de095510ed705e1432724c4c18fe8c7e4319017b10c4c05f7032e2139d0e9286d81bff06760d3b06760d2d064e4b7025b8508aa95c4424e812800db00483439801bcd0bb486dc033601c582b043ffc3b5c3ffc0ed692cb436c15c48200a1bd50db006e8037881155090c84202bed048e025496c782b3816980ae016060bc2864e463fa5a8063f419390b1c0bbe4b3a05de83ff059200ff6864e42c70458d0ce4165c4ae0217080db006d70b33812b00802845002260101d2d5004834208011550dd286eb437621b680dbc06e0039781ce00e8c5a860de486f3436d01b700e5e073703a2043b02ef4198c0cb8854043188189c2f641939095a066a02b02198c32e41338270c1ff81ffc163d4247059d40fe007f14b3b811550952044c0b42a1b600dae07390989950a8200a1bc42ada84834989a10400e788407437006df83a4a1d2d0db006dc0aea956d837425708aefc12a4b39c1990898419390b1c16480b2e21b600e7207490809857010b8415c14b2ea195421b4874343a2a42280db406de039781ce00ba4177a262654c60802858e037181ba00dda06f1038a01155090684864226012ac082005c202232101d08d486db429d81b70a61410050dea86f7436c01b700dd006f1036d811550906844c2a8b04014af6058502b6816254b1621b600dd006ed03788571029fc04554241a1219082005c208d507fe03a48404c2c4e07f52bc710da0aa915bd83ff03ff80fe007f14aec0125d2b8886d803a48404c2bbe1580422aa1c09093a06de037a048382f0a1ff81ffc15fa0809857ec0fe007f14aec0577c092e95d2436ba1b7d0db006e006ff81cf0262604e74273231fd18fc85f7030485ec8af715c183a6257440dc006f8092f0401437aa1bdd0db006dc037881b6c2a8a121e0ce410da2bc1074243a32521d0db006e0036b81bd40dd815d2092f15c84ae0a19c82bb286e8437521b600db80739038095808ad68455837ba55750db8073b26270487424f8bbf8ae504018200a1d250e9686d8036e01ba00db60455421015a38a43855482b6815bd2b8306e8037894768889101383ff07fb824321bcd0db84cba0ce413130a760516c18fe8c7e489d21b600e924b7e0e72873b436c01b700dd006f1037b94778200a10802b449313439da1cf10db806e0037b81b7c81fc110c203c557429d80497422191d5839da1cf10db806e0037b81b7c823c193908cc04430243a17082b180c7e4975219a80bb6065c453f941482f0a1939246c85db0a0a229fc0cb885d703350560499641130203c17c431f44c4c09cc903909cf06d8036e01b5c0e7207010200a178509cc84e7426c813600bd884c7080f045c08fb04260238047c8200a16380dc606e806ff81c5008aa84e64273a12ac207a8411036da11190db804f6298506f5437ba1b600db806e806ff81b6c09cc903d09cf06780d8f05db0947153d0200a1155089c1544024ba1bd50dee86d8036e01bc40db60483420804078200a110c093a04074241a1b5d0db01bc6080286e8437521b600db806d7037a81bcc092e8483423301138203c10050b1c1520436c01b8c0dd006ed0378837fc08aa84864241a139d0820044642e101308235410050bc286d7039c854290dd286ea436d01b700ddc06f3038081219090684e742732170808260407423521368098c17b20802845542260101d082004110241a139d0de886de0e050560433605da8200a16380dc606e80378837fc08aa8483424e81040092e8446437ba13080db804e3436d81084203c539c296294c0436c017088b1410050bc284770a6a21b600dae06f5039c8101d092e8443022aa1ba90db807010273a1399098e04d90bd9040142c701b8c0dd00dff038a0115509ce84e642088409d207a8520026201b6d088c86dc025001d2c20261582080294b1436c01ba00dda06f106ff81155090684e74273212740820046a42631027837a85251092e846602218120d08aa86f3436e06ea8200a1d090e8c9487436c01b8008ee06d7037a81bb0080e92b7092f07fe0a4c214340a1e1e7e0ffc0fff03b4a14383b0c10050dae06f50203a125d09b004e64380a1c090db806de037501bd0a3b410050e8886dc03798120d08b0087e03a121d110e8c86d8036e01b800dea06f303760125d22c8120e0802864e463fa31f90cd405da485381cc10e628733432e21b600db406de033181ba00de20714037b01b9c0ac08455424ba1418093a120308a5064e463fa31f90cd405da485381cc10e68865c436c01b800cc607140389815810a0c15360a48052d0297814c00ab213a40a06217080b8607dc42d3015c00fa6079903fb81e810a9c864d43fe01ed90fc8914702398150c283c864b0326050950d5a86ae433a019d80ce60cfe0369035f8250a85cc0ca5040042f0216050b04860f02148109c890416f51afe86c2433a019f00d5a06aa02c0a160909bc147a08aa86e84374a1b600db406f5037d0128c24bc4e7008aa8447043f81e680800840142a7217810bc2864e42c7047b4266a0497437aa1bd90dee86d8036d01b700e6a0e7e038481cc40db6073b05dfa17690b9606660329819a80c7c8c7e4311818340be2062a42f6213b0088804f502fd81818080e8507020b81f710b4c0570084d2158c0b1613a842b4015a4278e84b3025a012d40f14878b42a28142413fc84df4350219d034ac10010a9c85e043ff03ffc08068673433aa19dd0cf68674033b019e00cf80681035681a840d6e06cf034d81b200b0a85a04318213a00bc6842b42a28142413fc84cd0f6b059942c0a1ad10cec1aba0b7c139c03cd04d710b4c057003cc81fdc9c6c10050dd086ea4375a1b600db806de037781bd40de60738024ba2efd093e1197090904004200a17850c9c858e022aa21fc0f34133509ae2125d16fc06f5437b21bdd0fa607a043f221b600db406dc09ad01cd41cfc0731036d82efd0bb485cb02e7819a80c7c8c7e4311818340be20599431521acd0d688444033a019d8080e867303570105c080684290b0711ed0fb904e813fd04004200a17810bc2864e42c7015ec0ad0056903fe01e68228e9335024ba1bd50dec86f7436c01b680db80735073f01cc40db6073b05dfa17690b9e066a031f231f90be205ec4315217ec088810a10bc7049d02508110c177e91d5039ba48dc24241ba80e6e41ce0c9c858e037421ba50dd686d8036d01b780dea0730073f81c5c092e85da4329819a80cd8063e42b0214f831544808232c07d4262910c7092f130f22c705e1430a0185c2f6410482b741e680a9c85e1432724b2818fe8c7e489d218ac0db006f5039c81d24092e92df0975214b4255a07b643d021f710a8605a6097901eb50c6a0633032e218982f641539089205090266816810a0286b9433e06a3832724b2d0dd686de038b81ce00bbc85d10251019710cd615820bc2864e429804b410bee103902f6213990c620701432e21b700cc407370bbd06780d4505300273a1c050db806ea0921845582f0a16380c1a12b648aaa17080be60bbe439aa1cd90e7086d8036d01b780dea071903758125d0adc844308ab064e495721ce5225e86d8032981cd421a2177a255885700fb912594296814bc0a6007dc42d304a9116fc1f92080085e04327216050d5a86ae433a019d80ce60cfe035b01b481afc125a436c01b5c0dea0749024ba49d10dd686de039c017790b9605d1085da19710ac6058b0333010010c9a879903fe01f910f4087b043db219490c84047302da2118c0806844802138134020f410050bc085e14326a163808aa8447022181114094205a04203a17790c3a062b022681cd90c7c86da02f8839fc0c54865d03fe01eb50c5e194a227442be0bc2864e491b01155248686d8038a01cd4227405de431f2128421a2866403018125d0ca60560437b214180db407410c710401436b81bd4092e849d022181284080e85de421001cdd090686dc0de7040142f0a19390b1c06e84374a1ba90dd686d8036d01b700dbc06ef037a81c100e140749037e01c200e1a0e7f03a401bcc0e2e0738024ba1779094204a2024f817440ac08483432e219ac0a960549031f213ac08f0851302f8810100bd8862a43230185009f485180995066002fa862a8210048387ff046a83f9c16210c1004220af5040142f0a31f90b10860802110101d0af491250db311f109e90481024f05608854869c837401c6023941156080291c3436c01ba00de20718038f01155239e841208e5245890a5a11d50242211a0092e86f7436e01b6c0e7604074823010882c4c1005084004784203a1bc10db41b660802858a42c3a41190c2644a2080285e142c7010480ade85f602f98c7f82f0a1b5c0dea0739024ba411818fe8c7e48db016290b1285f6030405ec8200a1c810e4286dc036f01ba80de80455422181274080e84200909040142e182ef90e6a8737439c21b600db806de037781bd40de606eb024ba1155093a04874242214b4084011e2080285e147ff015982306116743caa10180bd0115503c82159c0f1e85c308b5a2ef90af48735436c071a8200a17851ffc056402b281f3d22d607c942b381f2d0b840bbe439aa1cd90e7086d8036d01b780dea072a03758125d08aa849d229305c302c3a2ef922901c82228a116348aa9147824e845587ff07f38200a1ba00de204554243a121908d0041002100125d080e86f7436e06db82e102ef90e6a8736436c01b680dea072703950125d0b5e046802e805b7836e073783f22159c3ee43ff80fe685c305df21cd50e6e86d8036e01ce40e4010460b15064e42c701ba00e5c0735022aa1779177c84a10331017082e941ce50e7686d8036e01cd42186177a084e100e0e74842202bd21b6838dc111424bc18f918fc85f10c55040342f1a19ed0cf81b220e848746436c01b800dea06ec024ba128422ac193920dc43460db01d26085a10c6436ba1b650db686d8036d01b700e28072e037301d040e9605e1432721779177c85c20241043d00cb890c343310199018fe863e42b02180c0a9418e20c9c858e032981749091c04a202b02152c229417850c9c858e02e92194c0cc40c7f431f2180c870c142028041348201c1bd40e80049742278638824423df80fce12360bc2864e43100188431f41d19211486e0025081bb022ac16380dd0072e022aa12842e9412210ffc07c003f5048d82e7909c836c06f58200a10b40864101e0c9c86f703a5905685dfa31fd18fc86620335065c8356a1ab90ce80676035b01ad00b3885944315908b835b219d0359c19b02b0418f90c5604470b41048843f710a8825d84f0833a06a083e3048d83a521b680e6204ac0bb506740d5b06620cb9040743642105c0806867c0cf7049742ec865c832721155088e087f0839216750df086b64370019d00e9806b3032e2165d0cd406230c7d0742436c01bd40958125e08028739439da1b600db806e8037881bdc08aa887e08392116008b212120e72873b436c01b700dd006f7022aa2ef9177e84ac02508497836c01d2432e412210bc090660246a1f980fd8178e0bc087be03e105e382f0a41790af2863203028c7e82c70163420a8064e42ef216910c680450032e2174424bc19390bae05d8032e2125d14fe05d105dfa120008a6128e091087c303f6848d8821045582f0a18580c2617b20b4c160e0802844e02280101d0886125e08028455421081044203c10050bc286d7039c840ac080e84110263811550bd886ec430481b800e8c31fa084210060b4604ac033505da8200a178509b004d90203a17b10dbe86e00e7906d80dd10444080f0400424421ff80f8007d103f50100d091a8677433c068c832721ff81ffc100803f801fc50fe407bd03f2819b80ce019720c9c87fe0337819c40ce407fa03e081fac0fea1972

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 10616 14711 == neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 10616 14711 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩, ⟨(m.upC 0 1 [2, 16] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩, ⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩, ⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.upC 2 0 [3, 0, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩, ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [2, 11, 35] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩, ⟨⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 36] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩, ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.sepC 9 (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [14, 2, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [2, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 43] (by decide)), ⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩, ⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [14, 28] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩, ⟨(m.upC 12 1 [14, 8] (by decide)), (m.upC 12 1 [14, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩, ⟨(m.upC 12 1 [8, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.sepC 14 (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩⟩, ⟨⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩, ⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩, ⟨(m.upC 21 0 [23, 17, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 6, 54] (by decide))⟩⟩, ⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩, ⟨⟨(m.sepC 25 (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩, ⟨⟨(m.sepC 26 (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩, ⟨⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩, ⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩, ⟨(m.pinC 31 0 (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 27] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩, ⟨(m.upC 31 0 [29, 27] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩, ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩, ⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩, ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩⟩, ⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩, ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩, ⟨(m.upC 33 0 [37, 41, 49] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.upC 34 0 [38, 42, 2] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩, ⟨(m.upC 35 0 [34, 39, 3] (by decide)), ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.upC 36 0 [37, 38, 52] (by decide))⟩⟩, ⟨⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩, ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)), (m.upC 37 0 [39, 33, 45] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [36, 34, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [34, 46, 6] (by decide))⟩, ⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 45, 57] (by decide))⟩, ⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [43, 45, 57] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩, ⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩, ⟨(m.upC 48 0 [49, 50] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 52] (by decide))⟩, ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [50, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩, ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩, ⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 34] (by decide)), ⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩, ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩, ⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩, ⟨(m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩, ⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.sepC 53 (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 63] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩, ⟨(m.upC 57 0 [61, 41, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 58 (by decide)), (m.upC 58 0 [62, 50, 42] (by decide))⟩, ⟨(m.upC 58 0 [62, 50, 26] (by decide)), (m.upC 58 0 [62, 42, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.pinC 60 0 (by decide))⟩, ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 52] (by decide))⟩, ⟨(m.upC 60 1 [61, 44] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [62, 52] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩, ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩, ⟨(m.sepC 62 (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩⟩, ⟨⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩, ⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 2 (by decide)), (m.bitC 0 0 3 (by decide))⟩, ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩, ⟨⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩, ⟨(m.bitC 1 0 1 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 2 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 2 0 2 (by decide)), (m.bitC 3 0 0 (by decide))⟩, ⟨(m.bitC 6 0 0 (by decide)), (m.bitC 6 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩, ⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 3 (by decide))⟩, ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 4 (by decide))⟩, ⟨(m.bitC 13 0 1 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 14 0 1 (by decide)), (m.bitC 17 0 0 (by decide))⟩, ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), (m.bitC 19 0 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 19 0 3 (by decide)), (m.bitC 19 0 4 (by decide))⟩, ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩, ⟨(m.bitC 21 0 3 (by decide)), (m.bitC 21 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩, ⟨(m.bitC 22 0 2 (by decide)), (m.bitC 22 0 4 (by decide))⟩⟩, ⟨⟨(m.bitC 24 0 2 (by decide)), (m.bitC 24 0 3 (by decide))⟩, ⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩, ⟨(m.bitC 26 0 4 (by decide)), (m.bitC 33 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 33 0 1 (by decide)), (m.bitC 35 0 0 (by decide))⟩, ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩, ⟨(m.bitC 36 0 2 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 4 (by decide))⟩, ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 38 0 2 (by decide)), (m.bitC 38 0 4 (by decide))⟩, ⟨(m.bitC 39 0 0 (by decide)), (m.bitC 39 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 42 0 1 (by decide)), (m.bitC 42 0 2 (by decide))⟩, ⟨(m.bitC 42 0 4 (by decide)), (m.bitC 45 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 45 0 3 (by decide)), (m.bitC 48 0 0 (by decide))⟩, ⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩, ⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 3 (by decide))⟩, ⟨(m.bitC 54 0 0 (by decide)), (m.bitC 54 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩, ⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 1 (by decide))⟩, ⟨(m.bitC 62 0 1 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩, ⟨⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), (m.bitC 0 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.conC 10 (by decide)), (m.bitC 1 1 0 (by decide))⟩, ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 5 1 1 (by decide)), (m.bitC 6 1 0 (by decide))⟩, ⟨(m.bitC 6 1 1 (by decide)), (m.bitC 6 1 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩, ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩, ⟨⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩, ⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩, ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 11 1 3 (by decide)), (m.bitC 12 1 0 (by decide))⟩, ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩, ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩, ⟨(m.bitC 18 1 1 (by decide)), ⟨(m.bitC 18 1 4 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 19 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 1 (by decide))⟩, ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 1 (by decide)), (m.bitC 22 1 1 (by decide))⟩, ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩, ⟨⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩, ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩, ⟨(m.bitC 29 1 1 (by decide)), (m.bitC 30 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩, ⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩, ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 34 1 2 (by decide)), (m.bitC 34 1 4 (by decide))⟩, ⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 3 (by decide))⟩, ⟨(m.bitC 35 1 4 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 36 1 2 (by decide)), (m.bitC 38 1 0 (by decide))⟩, ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 40 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 40 1 3 (by decide)), (m.bitC 41 1 0 (by decide))⟩, ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 43 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 43 1 2 (by decide)), (m.bitC 43 1 3 (by decide))⟩, ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 46 1 0 (by decide)), (m.bitC 46 1 1 (by decide))⟩, ⟨(m.bitC 46 1 2 (by decide)), (m.bitC 46 1 3 (by decide))⟩⟩, ⟨⟨(m.bitC 46 1 4 (by decide)), (m.bitC 47 1 0 (by decide))⟩, ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 3 (by decide)), (m.bitC 48 1 0 (by decide))⟩, ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 48 1 4 (by decide)), (m.bitC 50 1 0 (by decide))⟩, ⟨(m.bitC 51 1 0 (by decide)), ⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩, ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩, ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 57 1 1 (by decide)), (m.bitC 60 1 0 (by decide))⟩, ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩, ⟨(m.bitC 61 1 1 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩, ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩, ⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩, ⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 59 0 (by decide)), (m.pairC 4 1 59 0 (by decide))⟩, ⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩, ⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩, ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩, ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 7 0 59 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩, ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩, ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩, ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩, ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 59 0 (by decide))⟩, ⟨(m.pairC 8 1 59 0 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩, ⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩, ⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 11 0 59 0 (by decide))⟩, ⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩, ⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 41 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩, ⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩, ⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 0 59 0 (by decide))⟩, ⟨(m.pairC 16 1 59 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩, ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 59 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩, ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 59 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩, ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩⟩, ⟨⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 59 0 (by decide))⟩, ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 59 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩, ⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩, ⟨(m.pairC 26 0 59 0 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩, ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩, ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩, ⟨(m.pairC 28 0 59 0 (by decide)), (m.pairC 28 1 59 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩, ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩⟩, ⟨⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩, ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩, ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 59 0 (by decide))⟩⟩, ⟨⟨(m.pairC 32 1 59 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩, ⟨(m.pairC 35 0 44 0 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩, ⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 35 0 59 0 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩, ⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 59 0 (by decide))⟩, ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 41 0 59 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩, ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩, ⟨(m.pairC 44 0 59 0 (by decide)), (m.pairC 44 1 59 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 47 0 59 0 (by decide))⟩⟩, ⟨⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩, ⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 0 59 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 52 1 59 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩, ⟨(m.pairC 55 0 56 1 (by decide)), (m.pairC 55 0 59 0 (by decide))⟩⟩, ⟨⟨(m.pairC 56 0 59 0 (by decide)), (m.pairC 56 1 59 0 (by decide))⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 124)) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 87, 120, 143, 155, 193, 214, 248] := by
    by_contra hno
    have : (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : assign p 124 = false := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (assign p) result b38 b43 b60 b71 b77 b96 b107 b124
