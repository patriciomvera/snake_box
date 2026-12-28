import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 20342374506501) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 21442020368391) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 118480929112868742923075716) (leaf 118482109704489460334379140))) (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42333143932933)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 112711552835717)))))) (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407))))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 44531361898509)) (.fork (leaf 26939175854089) (.fork (leaf 44531361898505) (leaf 26939175837705)))) (.fork (.fork (leaf 44531361882121) (.fork (leaf 44533509398537) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 99516339626117) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 13745439023113))) (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979)))))) (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))) (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 105014032031887) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 53330676293649) (.fork (leaf 106113677910161) (leaf 106113677893777)))) (.fork (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127550160255335989672951942))))) (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 31338833174537) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 92919941079177) (.fork (leaf 101716168319113) (leaf 128104984289417))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 130303739076749))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 91277957943849737030778894) (.fork (leaf 131403384971431) (leaf 105015105904783)))))) (.fork (.fork (.fork (.fork (leaf 131404458746027) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622121))) (.fork (leaf 35737416622097) (.fork (leaf 35737416572945) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 106114751766697))) (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834789)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33538661834773) (leaf 29140480991253)) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 134702591025317) (.fork (leaf 134702591025301) (leaf 134702322458773))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295))) (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 30239992635415)))))) (.fork (.fork (.fork (.fork (leaf 65424633258023) (leaf 65424633258007)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 101717107859607))) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553))) (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 68723839311901)))))) (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 192)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))) (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 98531217821732469624815622)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 113812943986823) (leaf 118210990497927))) (.fork (leaf 118211393151111) (.fork (leaf 119310502125765) (leaf 110514274869385))))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 128106595131529) (.fork (leaf 119311039013001) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 51132458688525) (.fork (leaf 59928820162629) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232104534031)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364644900102929432590) (leaf 131406606491851))) (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 53331750412365)))) (.fork (.fork (leaf 53331750412305) (.fork (leaf 53331750395921) (leaf 114912858317001))) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132505178579089)) (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 64327672045589))) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134704470319301) (leaf 134705007239381)))) (.fork (.fork (leaf 121510599237781) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 65427317907539) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 135804116164807) (.fork (leaf 135804116066455) (leaf 142056975131983386175389846))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348761)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769369)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762043081))) (.fork (leaf 136903762026697) (.fork (leaf 142662397308512430324252824) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))))) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551))) (.fork (leaf 140202699514015) (.fork (leaf 1843297) (leaf 53332690051161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690051153) (leaf 53332690018385)) (.fork (leaf 70925010313305) (.fork (leaf 70925010313297) (leaf 70925010280529)))) (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))))) (.fork (.fork (.fork (.fork (leaf 7718396003) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 65427854876711) (.fork (leaf 128108608643239) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66527500754985)) (.fork (leaf 66527500738601) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 110016824881924623630630956) (.fork (leaf 110016382146554406048989228) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 1957999) (leaf 69826438291535)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670))) (.fork (leaf 110620845065368920025317422) (.fork (leaf 132507192058063) (leaf 140203907735759)))))) (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773255855) (.fork (leaf 132507192107217) (leaf 141303419347153)))) (.fork (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162423)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310192311)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 66528440393833)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775554745) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8389615707))))) (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833451)) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 16846315755)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768245) (leaf 141304224768221)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985967))) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809)))))) (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 154751987681179281534091488) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4211023) (.fork (leaf 4211027) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959)))))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4309353) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4292991) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4563499) (leaf 4440453)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 4505993)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4522401))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4440499))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421))) (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4555191) (leaf 4473273))) (.fork (leaf 4407743) (.fork (leaf 4424129) (leaf 4456897)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4538831))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4424149)))))) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4538839) (leaf 4424153))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))))) (.fork (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4473317) (.fork (leaf 4506085) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4555249) (.fork (leaf 4407799) (leaf 4456951))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4424193)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))))) (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))))) (.fork (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))))) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 116559507521576) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336)))))) (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 14698266670)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))))) (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (leaf 116560447045686) (.fork (leaf 14698332214) (leaf 12214689846))))) (.fork (.fork (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692)))))) (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 116561923440716)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d410fd687484184a330105b882a2274d31689058582d243f5a0c6d0ac78263c17aa3c29049a8571c2b6a3fa98acd8781a5f533da90ff24dea62d121fe50a7682ea42dda35a91ed4c2be42df20b0e9ad4c544c64521f1d0435831ac3ce615730b958586c15560b930ea985c3452520a8f0f46824d4785215c710548c2a62b360cba9054c744c3d8e15c7054d8566c3a0e1e870f138781c2aa628c90ada8208c15aa178c9494cde8415361e2712c08571c2b360cbb0f038fb22545309030fa14c8a62e1a3fc91e14c7d0c193a31e10f1382a6c3a7a0a071014c24d42b693fc98a8987b1c2b8e0a9b0acd8741c3d0e1e27065d8781c45920b930b0d879cc2c160c2506444fb26193a163916a4822f42b693ac98ff287ba43b221eb09164c744c3aa617ad14648554a4993092d1c64c2f542f6928c98fc18bd242b1e092d1ae04bd26180223a10b1c8b5242b6a0a0d049082e843a812d498600854d44a9316990ea04e5262a2609b30ad982e4a429315f30bf9879cc3ee6161b0b358ca443e393249860087b8419c21d409624c7a243fca1d130bf685a943d4a08c90564827a42ca9378985968d3824f130801045887cc411821f2104c04f62618021fe5064b822dc3c1e0cdf05ff8313c3b7e1d250f7083384165a34e10ea04ca262be6160b17084f226113a15130ece82e741725388984c087c84166130898f47853f42c7d3f098f5b873f42eed37098400822743f8a17791ef88cfc43ce6167311048242c2a160b730fb982fcc2c961f310458857643bb208a106608d3c2441308010b448227415120c891d2882ea417e60b4905b9879c4149615d905f483284130133f18af98582c74a13df184008227416161f0b0f3982dcc2be6160b0425875cc3e6208b10544832242bb21dd905508570469e30be904c0493c61002089d0fff8795412ba0ce70b738235c15ae0b7704f78317c3cbe095f05af87d7c11be15010f808267419d23b111f588aec43e3a171d1f0082a3c73220b0b0b85879cc2ae60af30af98582c2b16084b05e5827cc141617ab1e184aec610d60a6b0b35879cc16e61f7305858242c2fe63e011d2882a3a7d630c010ff28ecc42e3a086b0535859ac3ce60b730fb982c2c121617f31d2882a3c133e16f90f708338464a23e509d98c267c65a20b0b0b85879cc2ae60af30af98582c2b16084b05e5821ac13e60a0b0bd587c7478620a8f06708eb42786316890fe285de415120c890f98822c42c520ba91de8873b45ec20a909de8c234447a220e1054848f462a261eed0504878cc2f321f150f6c82814163121d18600875042bc236d1864d82a6c18b53ad186008b6443fc932d1966882a3c19c22f509668ce6443e3a0a6b0b3582dcc3ee6090b0bf98e9425ea30c010ff28ae443e3a0a6b0b3582dcc3ee6090b0bf98c94474a20a8f0b7c87b847ca323e10ea04b9463e120a890ae28282274a31fc50bbc8b84264a30c010ff2831cc5c0216df0a93830942b360a8906448266c58221d410bbc87b84151d2b91860087f9473220a8f16c8c5be43dc228910ea04e6463f8a1779174888b847d233ec104854ba462d120a890644858a455230ba905a44ca462d1215130576873b469230b49053682e4a71231f0d12c04a2461936099b054d8566c3d8e152717008c7827623151304d9856cc3a2a0b1505c98d4462c36151b0f39853cc2be6160b06458b84615122c110644498461936099b054d8566c3d8e152712c04b0462d121f310458856a418520b489808c5a242a260b0b0b0d82d2417261fad04118d88267c33a210bc648f861936099b054d8566c3d8e152718f04a78639da2f6098f0c5c344b0121e18f1987c527dc31e7305b982c2c4dc30bf305358ab863e3a32e18b8e88b862d121f311270822c269c32ec1064d493863f521e2905a44a386153608270f094838629da08ed17b0c5a242a260c6d04368ad8616920b930645853cc2a352d618b4887f226ac3086d05c9495862d1215130435831ac3ce6157305858586c3a560b4905c9829b412e922618b868267a78c30c0111d08218448c308350eda4e1863a2617ed19604c1862ea62061861982e4a7f4308350bda4be863ce616aa9bd0c32743e761ec715d0c7d0c67430b3d0b1c48e863fca16f9051c4b6862f6a1d3d0fa14968615361ec69cd0c326c13360a9b0acd8209c2a4e24c09b50c326c13360a9b0acd8209c2a4e27c09e50c7eb42f5a34a185a485bb4172538a18b4487da411d20b489050c544c1656161b04fa89c8639da0b929d90c2eb452421f1d0635855cc15560aeb0bc68208c1405292185d687c7412ea238106354b8863ce6161a9b10c5e343e3a3a218555855cc18d532218bf2859524443157305554f08616e60a6a9610c544c189a0cab0555879cc2ae6161b0ff582e4c10c61de293e0caf043a253bc1854d8789a578309130f0982d8c7b8317230aa94b70615f2174e9ae0c24d413da1eb50bfa82f5410e921c184588fb0616e60bf29760c2a6c104e2ac09360ce3043a253ac18663832f255830ca304894cb06169a1f4d0ae985db259831f151a60c2394169124c199a08744a71831ec70ae382a6c2b361e2705138244c3c261f2315a0c2d8c2aa533418f098b5047a8317330aa94b5062e4609129aa0c54f4122525418a8985aac2c3616cd10a0c23b417253e418bea856d25c831e890ff28744c3f060c430aa98740c3e861ec70ee382a6c173615db05fd8301c3f9217e50ab2859524f0315ed05b44ee062f5a0b9295c0c79cc10d533818a9a856d2470315730e954f6063ce615f296c0c29b43e3935818a7682d224b031f430ba18744c3c061f830aa94fa063f061d030aa94da06180230810acd8266c56020bc70bcd8336c2d621eb1056887a443a8130818f4487d6c17b616b10f5887b442b221fc89580c540c3e853301840085a24151e1d8f1a80c260416921d731480c2dcc3e1531018f96821fc5c013e018e7e8267a5c031fe50e8985ecc10e615529500c7a243fca1d130f3282594112a1fc90aa987b44108609789000c22642c71) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0b0b0d8d2847ba92bd5845887cc43e2231c49eeac5a242a260b0b0f4585e2c3c961d4b0b0d82d243c720b930ea8831a4484a15b905f88260c12b12cd58f398586c729124d58b398260271ab0c4317224a3562fe631790fb9859ac2e392f55863482b94172527558bbc82c3a76ab1e890ff2829a412d216549eaac7c745aab3c2105254d5567b021d4a92aac7a243fca2e550466822a43a521654972ac7a243fca17290b548595254ab16890a898ca54762a1f25045283294154a1f1f04498ab042c4e0b9b055d858e447421e1905cc85d6416b2166f0417857142bba0a990f5c87cbc3a961e730465827ac2a461e04954ac566c2a4d3295958a8ab042c4e0b9b055d88e8416b2289585bc8793a612b1d13045985ccc2f992f158f4487d34708a1d4c9d8acf454562b2ac1198ac589c173638649e8ac32745582082706138289c2c4e0a9b0f4d8566c173615db05fd8789c2db6084704038571c1576163911d085d6416b20ca3054c82cf4117a1f430b0687e0c78ca0bcf0b678215c14ce09cf0adb85d3c3d121d1305a78554c3aa636650466855b43f9209a916728253a79cb166b0f8e4b3962a9e08010b44827147aca09810ab088d94116215f31852879cc174a3365858582d2246cb1f1106674f5962d1215130eb982dcc3e16091b05a482e4c174a1f6514324d9963d121fe50b7885d2411521d2919104f1963d121d130b56826b43a993865855d8800250cb16730eb9879cc16e60bcb048d8c4924f4b17030b9c4ee963a6a1db495d2c328c2a0609131e128550a5b4b3fa90ae34d69618021e7905d0829e2534b0c590f6c4c6963ce60bca90d2c26047d4b1e730b394ba9615f216669b52c2fcc16e60a4a9d52c5f4c2aa52aa58b0d897e43ce61f110af98c7143e6124a585c98b88410d528a5851a832f2614b15130af985fcc3ce61f730b0d820ac72920b930fb287c527a4b084b0525879cc16e6161b0fe58c49672921f149092c7ffc4c4a084f047e87a3a4c4b1fff0a7e82bf4107d32258bac89522444b08e3053b4f0964b8a0a269612c7d843a813425854d8591a484b1e4b0ea58d912504b080104b082d8413013fc593e287f925f8b179905b2829124f8b0b0304b2822e2578b176106448fa443e613dc58b8e82bb4738935c5853e8ea124b8b159b0ae34e7163e3a29e10b8e4c716100216890ea882544130216730eb9879cc16e615f30f858c514116134c58400822742be61df305f9879cc2ae60b730b39824ac12d61d2b0525826043f6a155d0f88874643aea1ddd0eec4c51611220b4890a2c2b2c2a893e458a818550a5c8b170d0ba14d9163c7216b89322c7a24106a15030651832f43a9a1f4d0acc82664708b0ca90b784a1163ac616b29822c571c2b360a2715604be162bb61fdb054d85e6c104e0b2713e048e1618020bd51efc8581c3d36155b06438211c11ea0b4d0610831426d0b0b9b0b1349a163d3608fa9d42c31f42ab92a85854d82a9a650b15a30be948a163d361f270be94b2161002086b0b35879cc3ee616730bf985cc43e621f110f3082602760b16890a8987c94114a1f149e82c5c3462b12d058f16858b42f7d25058bea85ed2720b0a07048382a6c17361e270b1389f026c0b1e270f938571c78092a058f168c8162a1a0cbe9102c78b43f9d3c058e898240c12861f831c02c554c3d461e6d0be94801615da0b489ffcc55b42fa52ff985b98242a6ff31e190f6c49fe6184e1e9b041a8bb6267f3170d05da48fe62e1a3fa09efcc223471912df98bf987dcc2cd525f984008586c12361e7305b9857cc3ae6173104588254469f12af99fd08cbe6120e0b9b0b138ab0259f31e611a7cc7584130124f98a898744c3eda1ced05c98754c2aa6377985b185aca4ef30c010b70823843a8133799d3c8263c17aa092d14bc8ee6472f309350f5a4a5e668f21fe498bcc57cc17e61e7305b982c2c12162e909d3cc7f94175a158f0496824d448f23479857c82c3a48f332e91b9c4e1e64ab21ec6943cc5e9c2dce1517064b830944e721f1d11dc87f9c6773170d115c48ee62d1215130bd687eb455720b491c6c82c2c18661e730b0585fac15121d8d0ef14aae62d123cb90a8948ae6125a3f389e5cc2ea42dda0c89125cc2e4c71732e210b054a2e6190e1e9b04e38a8a27e7332e9049a8dce6106a1eb4939cc20042d12086b0535859ac3ce60b730fb9859cc1616090b0bf98322415120ba905a4879c418523888951cc7f94407239d90a8b824dc4fb2178e921cc327464b22f98941cc571c560130398aea87e3240731fe5064b822dc189e27d98b7c8ef662e1a292895ecc7ffc3ed6081b12ec4f7663ffe176b0bf5897663cfa09e29cecc7f9461b221590fcb85be44db12ed9842385d1c70c126d98b868de8415361e2712c08571c2b360c57065d8800271b316891bcc8544a61b30c010f4487f9412221d11063385be446b12b59845d8cd663d3617ba91acc5c34126a37a11aacc7fd44ab30a9b0f434e5662e1a32e918acc24d4176921599bd48bea42e1a23989b2cc2a44166126598f608575274b3083d05014a966112208b0992cc781c2a0e159b0bcd8571c2d762ba09c2ccc2a42b8d28598fd282b4a60b30801044e82d543d192f9984968fe826f3317ad0fd68ad8277331e0715ccc566c2b8e2a2891ccc5a242dea2929054787adc65d226e90f8e821ac18d60a6b0f39855cc16e616730585824ac2e56161b0b15874ac15560b1b04858206c16921fb504148e4643d1a09350ada82ed415aa092d0ac7894662ae21f8c9c8cc20042a2608ed05c98754c3f4a3819041182d4c3f86158f10f48263c4ac20b7505608775270331e890ff28744c15a608030fa187b1c153615db0f1382a9c3f92155305f287e0c2d660ba306128778a63d31dd10ea0487a610020c0105ea8c3a42b6926e99d348e3a455d31e730b054cba6140e1e07054d8566c3c4e15c712c04e3a676d23d6904c74c3a62a6a1d4105a0830941912276984048260276d30bad0ac7824d4125a0bb49eb4c3004126a15b505ea87f542b1e) (ReplayFast.packedGroup 6 0x160b0ac58212c151209d90b6082c624bfb08010b0d8246c2a361e7305b9853cc2c16158b0425875cc19160a890644827642d823ead058c4e3f65d22171c947ec5fac78fa081a907ec544c175a1f1d0435829ac3ce60b730b0d8206c7afb0be30bf18d5f62f46257d841182e4a72fb2e0112c04a5f6193a1d130efe82ff43a852e7d860082b845849267d864d82a6c3d8e2b00993ec21b44e41227d85f9822c278fb1e7305b9829ac3e3a171d143ec31b410da37bc903ec544c3ffe08330ec14def62d12151305858586c694133bd8ed182612477b1689045887cc411221fa905a44e6f62a26096b0eb5879cc16e6086b048d88af24d7b1e7305b98586c14d622bd8f8e85c7410da21409a5ec7c7441c2171c9c5ec59cc3ce617ea985ec59cc3ae63f3d8f3982dcc2be6086b0f858ab82567b153d064e4ccf614de0caf149e826bc3b660ce9142e4e4f6175a1f1c949ec309414dd313d8b448544c12d61d6b0f3982dcc10d61f0b048d888f63e3a171d0636821b46941243d8f16858fa707b1fe50f1289f7455821df9041382a6c2af527dd8ff2878943e8a2ac113f685bea7bbb1fff042585dac3db215d90a8c859f263bb334d060048776180217c10410823326dbb0c9d0e89854f43c062b41060948b7613da16b29e6ec543413bd2cdd8b5982d1411b124dd8acd8251a71bb150d049f4a3762a1a098e986ec96343d8d20dd864e874f474392f5d8ed982c542d3e0bff0b7f894d266bb08011a0e822c43e2209810b39875cc3ce60b730f858cfc27cbb099b172ecaa545c01365d860a87854162a2a5d9ca48a19444bb161b0a8d879cc29e6160b1c2ec322c6739285d85d68c1763e3a205d8435829ac3ce60b730b398ee761616090b19cec20042d120a890644855c416e23aac9cceca274136615b3060a878543a2a39490b0d8546c3ce614f30af98582c191608b11816822444f59289d8f8e821ac563a2c850f39879445469271d8f1182c62763b15e504bc4ac762d12086b0b35879ac3ce61f730a7982c2c2fe60c2b0458822441692088f0fe28ec12743b201d0ae38566c3c0e301c9e0ec78b449592c1d9fb682272683b17f3146a87dcc79c9281d8ed687aa2603b170d1cbc4807671aa2e010f218a6d43c4d27ed854d8209a77db0c5904c04afb63f8a0bc50f8748fb61096176b1306859f43bb125ed86508576273db1ded04218dde263db155d0b3e8fbb612d61e730bb54dbb6174a09710f8a85c242c0a0b850afc4f3b63c16157306654d3b616920b9304328a3b615ca1f149876c2f743f0a15049fb6cc4b43ba92f6d84828e9b47cda1523043682c743dea09749eb6c25c440692d6d8a8c8f9b43db21d850afc4a5b63fca1d251bc48c9227cdb089d0a8c878144cdb0bdd0eec4e9b6113a1dd50b1e830f43c093c6d8400822742a2609550eaa8797c3ebe1d9f04ba82e4c5c42152a93d6c20042d12151305c98a1942c36151b04c0879cc29e615f306458f6343e613ead840085a243ae209711d56c26043be20b489956c2274591a1dd89e56c2004595b098106508ff32495b1d570b778ec1417961fcb0415879cc16e61f730b398242c2fe6232d854489e2419112d2d8f1685a5a6a5b36350544494b610720a790b8c824e2625b163d0bee877627c5b0b310614823c26c5b1e8504c28289417f12a2d8f168593a645b1fc91116c2fe439e20a849616c2a6c3c4e31e09216c2004113a0be912e64c0b610021e011d284ff36113a15d90f6c87f7416313bcd8be087502579b0c230bd282b4a479b17790ec74f7362ef21eb696e6c7cc42aa2347492e6c2004113a1de90f6c87ada439b1f750a7a825b418a136cd862182c343a853acd8b3d87a6c124d32cd989a853d2459b0a9b064d4f3363a822ccd86218bed2699b08a704668e3362b360c469466c7f9410861de50aa1859543b8e0b9b06034ed36161a0af495a6c25942aa5334d84d085a8418f13d4d8e898240c2a8608431c024e53612da1ea894a6c57943f91314d850382a6c3c4e2e011dcc4d936450a09c69326c7a6c3e4d3a4d850185dd2549b1fff0f3f82e3c39fa0bde9626c550c2f7217389226c2c0c2aa5384d84218550a509b0c9b04cd82a6c2b361ec70a938b8047c893b8d8abd85bec671b1df90ba248e363e321d409ec6c794416912d8d843182e4a6b1b0c9b0ea04963615360a7a9cc6c86341071298d8a7c82be43c9d218d854d87cea7d1b1f3b054d85bea6d1b1fff0bb585fac3cfa15e29946c79cc1615228d85c985bb418d12c8d93068f432691b3ea51f06492363fca1fff0f278573c3b9e17cf0f6782d3c29f2157d10da4ac36116236a50eec48c362b361e7a9e86c29f42ab92d0d8f168543a6a1b1e2d0bbf494363c5a16de9c86c744c12261e1304518ad027c1b2cf904004b83617f20a849b06c55942fa5260d97fa82272741b089d0fff85d843e620bf305b98292c3ed61dd90f6c856f42cf9200d8b1682afa7feb162d0bcf4bfd63bb215bd0f6c49fd6123639489dfac7f943a4a163912608da1415752df58b86824d4436a15031d7a4a7d63f0617430f6382a6c3a0e1e87043a8eed275eb0c010ff2832743a2626750fa187b1c138e15c7054d87a6c2b360c9b0f5d8741c3d0e1e270bdd8781c10ea1eb50410875042d42080d0fc18310c2aa61539045e8d9d612ca1738933ac7f9418e62e0116828789c78eb0a9b05038dce268eb08010b44822c43e621f11044882d446a012fb5860085a84134209789ddac27b42fe92bb596828ced617aa397891dac7f9418e62e0116828789c17aa29b5854d8281c72f121b59e828e5645d6b0a071b5acef045c0126b58a8987c742e3a32911a5a85bb46ac223349a5ac5a242a260b490536824a43c520b930b98858cc3c6608d10f5c85b6450c923358b44826243f520a910b98494d63a2a35111ca44a4d615ea31358fa1884d6190e1e9b04e34b8d63a6a1eb49b1acbfe414d526358aa987e0c16852a358400859cc2c3609811ca487c443e3a2df904584a0d663c23bc10413480d6112215289feac5a242a26))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x236b8fd0828327ad7250b11c582fbc2bce316a9cb5c22e46d461f4298b5c7f943eee09d704ef85c0c54d60c650b574a9ae3fbe20ab0bb4890f4113a099f0ef78279c3bbe1ed7061f85ddc2fbe1e8f0aef85abc104a17790bb08caac5b57341d1f55829f418fa155d04b58fd0c3ad53eab9ef88ed0a5d5715431b55c271c3d3617bb1555c2664197132ab8b0687d0c138e1e9b0663826643b4628a49455c54e4615709990b9c482ae3c5a1e890ff28744c3bde09e70eef87b5c3d1e0a3f05ef8577c2d5e08250bbc82ba42ec227cb0b0687d0c4c571ec704e38771c15361e9b05cd8576c3c4e1f2706038fb8c2caa155305f28ab2c10a21fc893e5cd07411620b1115658db2c2ce20a890b058242c3ce60b730585829ac7f462cd1048e4db2e3a2638cb1a658554a559728cd1fc587a6c137617bb12214d32e2b4609991f254e32e66a61e269465c7f2439e2350a9065c3004193a1755046a82e7c2e060b9106468cb3246970c010f44827443ad20ab10b5887fd43d2215a11c214f92e130a1fe50fbd823ec29f60a9b0f4d8566c3d761ffb04e387eec2caa15430b9c821e42a713f8b8ff28744c3ff609c70b2a832cc2a85338b8a9c82ce247171fe50eca821cc2f661fdf1aa98c62a531715d10a9c4c62e76160bef04ef8744c3eee0a3f05ef8b22a55170c01064e85d5411aa14f49645c554c3c4e1d27054d82e6c17761ec70edd8cc2c2e72270b9b66854e276171e890ee48e3ca661709990b5748c2e3ee6164a9e85c2c342f061d429a85c21447299250b8ff28b4cc5b661d950fef8277c2e06220b0af78597c15be380b05574882e601609af0b5f8307c177e380b8b8c8decc5c01300b860087a243a262cf304d28569411ce1f57045785c642e720bbb0bdd87eec15361e9b0acd8326c14b608bb0a7d8800410720885173e8268415e21de09679ce3cc4e262b731f394e3ce18021e890f088544417920a971bb9c22e45c023b739de082eea56e70c010f4487ec418e215c9065b8795c5c0208850f1382a6c3ef53e738600832743a263bb304e182f0c18de0c85047d853ec6dc61e9b0acd8296c11761fbb041c8cccc2c7137b38f1382a6c7b653bb39ed982a6c3c4e0bdf17004f6ce7e660c0096d9c32743a2621b30efe85c0c4c661e3e90d9caacc756626330f1f8307c61653ab3931987e7a55671fe5064e8744c17fa1ffd0bd78550c18ca171916294c2ce73263ad30aef4fcce18b61f3b05dd820e42c723d431999c32e413421f910ef04b4ce18021fe5064e8206418320a190a7b821dc107217031329498ce3d121d131fe985a942b4a08e70fab857bc115e1fef0b8c85c0c54a617389fe9c30043fca2f53106985c0c75a61f810b2082abc18ca17191ea98271c2b8e1e9b0acd85eec2cb60cbb1ea18f14a75a70c010f4487f944ea61fb1063887b242b921e57063285c6460a520d385cf8775c4ea52f53845f85c0c732527539aa989c4c762609de99a9c2a6c3d8e3d53858687d0a5aa725530f984d54e2e0609de92a9c57cc2fe61e730fb982c2c2cd621490b8e4d94e550a1ec69329c319468a608ba9529cc84c6fc60a9b05dd4f14e3bc216389629c271c68a733590b9c4914e3cda15a31a668ca1260a708850fbd823ec29f60a9b0f4d8566c3d761e2704e387eec114e17391ea6854e273271fe5064e8744c13860bc3054b831bc18ca1719064287dec11f614fb054d87a6c2b361ebb045d8271c3f7608390b9c8b1342a7127138b8c85aba762716af060087a243fca0c6519098b04c3c220841065c85eec3d360a5b045d8271c2c721f4306468778264271f9105788a78c19712c1386008df8c15360c5b0f9d82eec107216391ea189c8a6fc70c01064d87504146a1da3065e8331c3d3608bb041c826842c7129e38fdd8566c29f633bc9f71c79b465092ee38a9c85ce26dc71f7b047d82a6c3d360c9b045d8b9f42c712ce38aa98540c709924e38b81822343e8528e38e8987b1c2b8e1dc7054d8566c17361e270513874ec180e1e1316248ad026ac71689045882cc416f2274298b1c223442c70bd50b818a4d25cc7089d0a8985b0c3d193a638b8882d2254c7080105448b18c11820b309631c5a2415120c890f38856a4169130638b44830a415213fa385f9829ac65c137a38ff28b68c15360bbb0f63832e43b2a154296d1c7a243fca15db0f1387f245c021e650aa1832e46d47335904e349a8e100216890544832244c061f211f164b28e2d121f1d0b8e878a445c20a910585879cc15e52f238f8e8948c2e39272384d08778276471f3b05dd8b13410712323844e8544c19860ac30ef14948e3f5a17ad1bde4a48e651a2c109891c59cc3ae61e7305b987c2c651126238f4c832e274471fe50abd85bec158a16c50512877e268471e990fc8832e2704717f105a44a08e113a08c30e7f855727f870c010f4487e4410a21d410fe482f443cd20a0d0430825e26b870b7104c04970e3d121fe50e8985954519a15e50aa987f243ada17230be94ab0e3fca1ec704e382a6c3d36157b047d826643b46362c9861c59cc3ae63f438f3982dcc3e16314293a1c7ea411a13b439b848e9446c6a171c91a1c75f43a853d4385c885c0c197135438f4487f942bb6294d17214c50e2c16086b1f21ce3f43e392e4386008326c3d760a7b0ea0824e46b4922438f4487f942dd21ee90fe44910e2a7208b89c21c30043a8236d105f04810e3ce20b489fc1c7f9416b608db054d82e6c3c4e0c071a8148e0e3e2a0a2905444b60e3f820b389ac1c79c44b071ff104c04e60e2c160a8894c1c30043d121fe505e08564417c21fc904d085794540216549141c212c2c961e730fb9859cc71070b0b0a858980a610716e50fa24820e174a0c6d0648854a26e071e890ff282ac43da21fc90f32859543f720b389a81cb8042ca92503854d82d6a720717eb050d879cc29e6167305858742c4c070a891f568322254070a0906444c80e3fca1d130f1382a9c5c0215530fc1827b413ca16b29001c7f9414ca1cf104c24dff63a262e01131a4eff61002) (ReplayFast.packedGroup 6 0x2b0f0bcb8563c111e08670ec78ce72561f177919564cc3e3fca3a7712718750c18e61695052a821cc541e2e010f1382a6c140e15351b1d87ad2541f0c9d0e898230c13860bc30b078237c39fe0bbf0bff828b476ee0ae911fb82a1c5eee159b0a7d82a1247ef0c010f4485fb451ee1f7b047d853ec15361e9b0acd8576c2c7616070fa387f2416da1f750a9a877443bea15b50f5082da251ef0c850b8c8293c104a257697bbc2a1c2b361edb0f784edde10a22977064285c64184a0a4f0674895de2ef217611f3b4a5de3ef63b47054d87aea7cef0a850642859c43c3220469d3bc7a24193a1d130f638271c2b8e1dc7054d87a6c2b360b9b064d8576c3d76157b0f438789c2db617bb047d8321c2e8e1e07060389adc13860bc3054287bc410a20ca9057a49ade18022e011d9b854d42b6a16a1165bc7a2443d62eab0506821443cd21fc8905bc744c2fda14f50fba821446a6d3b378ff28595475b61535146d4f4de3a2617ed1a9bc574c16d92537864e8744c2fda17fd0ffe8594c3f26297d04e387a6c2f760c870ba3822e43eea085105b6490de18021e89064e8744c2b1a22d7056e82ff42ffa1ffd0b29854dc52fa1ec704e382a6c3d360c9b0aed87a1c2f7608b90fc8821443a821fc90a9a87744101922d786008327466ce0b910fc88214458b623970faa8235415be1641182b88d5c140e269b0f0348d5e2b6a1eb5192b82a6c3c4e2e0112718271c2b8e1e9b0acd823ec190e165b162b4a95e2e320984992bc316c3ef60887162bc57843eea17190f2682534130930578ff287e54124a24e30ae38566c2cb61e070af0856d2472f1fe518cb87e5449c609c70f4d8331c663531978ff2832743a2623e704618270c2b861dc305e1832dc2c1e08df0e7f82ba4522e0c730bff878b4184a3917054d87dec150a0c850b38878642e320a4f0bbc85d84408d3917864d8a91a522f0c0112718e64c3d8e09c70ae38293c15361e9b0acd85de43f8a1761064d823ec3c0e0a270ea082a14190a0a1313fd859c43c3217ff04168811a47cf0c010f448a39c3d8e09c7054d87a6c193615db0f5d87a1c2f7608fb1e73875043f923d071d2d4f39e18021e890fd8831c471cf099904424a39e49c61d4317008789c3a4e0a9b05cd82eec3b7621ea99b3c7a243fca1d131f3385ab4146e165f05bf8858c3f2a29869f33c8e9c68ce0cb715558e99e177617bb1933c2a6c3d361e2704e388a6a68cf0c010ff28e49c634e1f95127187b1c138e0a9b0f4d8326c2f7626230ea048e9e18020c9d046a82b7c551632cd1b5a8221a634f0c011653832e43d321d41064d8266c1536159b0f63856ec56f52ca78600832743a260bbb0bdd87eec15361e9b0acd8326c3c4e09c70a7d8750449c60af10f4c8b804138609849c93c30042c823fc714138d66c49c609c719ac87b1c15360c9b0aed87aec3d0e1e2717008c41c45f528278ff287e546d5624e29fe3c7f94193a1d1304e182f0c458e1f95064a8938c3d8e09c70ae382a6c3d36159b0f5d829ec2f761e071363c22e42a6a15391666856d2458f2d4711a382a6c3d763b4705428adec2f760c7b0f4d85e6c2c0e168713234ed1e29f62b7b0acd87eea468f1f7b172382a125a8f09c70ae387a6c2b3608fb06438781c4c8e0a849723c281c110e264793fd8253415e92a47860087a243f2208510ea08fe1c3f9215db054d8281c6ff5204791c382a227f0f092d0e9a858244ff60bcd1a128281a670f1671054448e1e2c16150b0f3987dcc12d6164b19564a61e3fca2c5b19fd8295449c6267d0f638271c2b8e0a9b0f4d8566c2bb61ebb0f438789c2f761e071a83826bc55560c010f4487e4410a21d410fe48f41e2cd21e691c834d41e17aa200718834e41e43d6153505064c41e18021e890e89822e4197231630a9c879b412da15530fe48310c17da16690506854d42b321d409003c30043f221d411bfdc24b44ff70c011efc856843d6933fb86008a5ec135e0bd51c7d8938c4cfa1ec70ae382a6c2b361e270f0388bec3f221d4104968b8d245f71d1318b18ab2c3cda1552927dcc924400138fb97008789c2a4e0a9b0acd82eec140e099b04968cdea56f7270b045c4cdee18023df90f5a856846af71d410fc88e5ee2b320cb894bdcd8ec57760bd51acd830043a2624e3133e87b1c138e15c7054d87a6c2b361e270f938781c7dc63df90f5a8554c2b422acb0fc88750257770c010ff28d66c49c61ec704e38571c3b8e0a9b0f4d8566c173615db0f5d855ec3c4e16db061d85eec11f617470f938781c180e1655139d88d6c75b61fd50be085ed24e771e891e9d87f2453b614f118ed4f4ee3fca0c9d0e8982f942bca15530a9c85f4c3e7a1738971dc79cc4289363b9d2d8d66c3fca24e3133e87b1c138e15c70ee382a6c3d36159b05cd8576c3d76157b0f438789c2db617bb047d8321c2e8e1e070603859542faa32da94edc21443d5131db8e8987bc410a20cb9156587c1475493adb9f2d87bc446b532db901483004116a28db1f2d88d6c2f821ef0946dc30043d123b4d0fc8821443a821fc910f5877443ad20a0c91adc7a243fca1d130bf68f96c3f920b6d0f728574c5c193e5b8e89821443ada2acb0aa94e96e3d121fe50e898d66c4c5624e2962dc7a243a2616ad0ad685afc3b5e0bd51fcdc7dd4110e0c870b4382a6c3d36179b0f5d8271c18f6369a9acdcb8043c4e1d27054d82e6c17761ec70edd8da6e43d61d42934dc2a6c2b361e270ae388a6e5c0224e29e4dce334150d2c9b8f448744c2b4a0c1f045787fbc17aa371a9f8dc5eec2e712f1b9480875aa6e3730ab0fdd8566c158e331b84cc8768c19793d1b8ff28f5ac3d8a17950fca832543d2a243d1aa982fbc3fca089d0af38267c3bde09e70eef87b5c187e17770bef8567c3eee1fdf051f82f7c2bbe09d70b578277c124a1e8f057485d842ef22dab060087a247dd61d1290f5c310c51553eeb8b0687d0c4cfa1ec704e382a6c3d3615db0b1d87a1c3c4e1f271f718554c3f062eab0fc8821443a821fc905f68774416d2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fc90fe6820a415c6158521d0879cc2c16293f064482a243b1a57c0a1d0c5a2416161d4b05a4823943aa215b8aad0c2004fd420b670eab85bbc3e3e081f0b4f88e1c948235c305445fa86113a15133a508597419861e930f8b85cdc3b7e0bff1191882fc527e0a1b05b9879cc29e61f0b0b39932863a16339cba50c5a243d12089d2590858fc2dbe0ab70bbf85a5c165e4f411647879cc3f920b0b0ea5825ac10520b490aae823943aa208590edc52c8618021e8921e0856d4591e1ea10fe487f3410520ba30571856142d1215132890822b418921f132e20544862e9e4620b090c2c2c69825fc0bf10d7104557208e50e8e8ae04bf815621ae108208c4f7d4621840085a24470e0c890544876c4d8425c2113df8208c159d5c218bd682b3ad84316890a8995f04c0421e7306058586c2e360a0905c982ea43b520932b010c56ac527e1d8d0b3657f062a26161b0b8d824cc172557c18b4489efcb8821f8905d48747418d6205d0ab9857ac164543c18bf68267c2e5a23870ee6857c4191155c18f4485fb43eea14f5055482db2d3830c010f44832743f620c71174f8adcafd831f430f638271c2b8e0a9b0f4d8566c193615db0abd87a1c170e16470f1385b6c11f61f270f03856d43d6a0a610b7a830043d120c9d11d78da7c633e0c0104c68750464921d210b5097502de8315730b4553d063ffe23ecbba0c2a8c150957419ed787a22ce830c430b3c51d0614d6166b05b987dcc149617f30f6c898343a621d510aac575063d121d130666874b456de2d6f0ed68554c3aa61d6d0ae987bc43f920a8504c2826a42bda0bf90f0c828342b0a15dd0621881fc3f9e1db32e20529062ce608f30f39853cc10960b6b15875710610021689324094104150216810ad8858dc2e6e179705448a254470d50418b448544c920269810f398302c17560a0906448242c2a161d0b05b987dcc29e60a6b0b258286c3a3a308f1191832b4512a1eed064985d3c1002098111c38219ad30308010b448544c2c16084b05e5821ac13d617eb149f832241512308f0e8e88c8c16460a090ab8832b4141628950ab98ec142e16156b05a4832043c2e208eb240c20043c0209010a8093c043ce6160b04f585fac527e0a89119182dc416454f018b448544c18160bab04b5828241912090b0a858742c16e61f730a79829ac2c960a1b0e8e88c8c195a1eed144a8324c655a0b0eb480c98342ab949018b39825cca2031e730ab98582c14162a02af00c30041702178105a09c8043e8609c70f4d8321c2dea369f26005c8063fca1f9517008789c153608870b7a8dbfa98030c010ff28744c6dfe1f430f638271c2b8e1dc7054d87a6c2b360b9b0abd8789c11f617470f038301c3b3215b505e085f04769a088504c282fe47a6e15d3172a8bbfe13ca15529b7fc30043fca1eb306398b8045a0a1e2704938549c15361e9b0acd87dec140e0b470f638791c13360b7b0bc3856d43a8636cd04c68766414c2324905e085f042d0609851da6853d415d208850666857742f863d370ed6877d417f208290ac28befc40ff1fc506128593a5f7f27bf0a87898fa4f7f08010b448544c527e1e73060582c2c17561deb105f82dcc3f960a6b0e8e832b45e7e28950f768ec1418661de3050d853cc3a160c890ed8828243a020b48905fc242c1036213e979fc5a24113a0ba90b76832243a1614f3050d88c8c3bc617e30f5e8558a527f160b0bf5884fe19121de30af882e8c3f99263f8b4485b7c156e17bf0bbf85a5c2d3e0bff0b7f82cbc40ba28950f8e8747471be0c311f6f879cc2c160a2b0655832242baa0ba90bc682d243d1a1f0b05b987caa7dbf08010b44822742ce60b0b0ea5825ac13020b490aae8796410d21db89c6fc20042d12355f06448582c12161e7305b9859cc16160bf304c082d243ea21d309aafc5a2417520b49058585c2c3ce615730af98282c3a62095105044a97e18023f9f17008789c2a4e0a9b0acd87dec13361d3512cf875027f3f0c010fa187b1c138e0a9b0f4d8326c11f6259f16cfc54d43a81359f912185ac24b3f0c010f4483274633f1fb10638822145d3f1f3d05424da7e18021e890ff287b142f2a1f95064a82894124a15250fa18b4143d8e09c70ae382a6c3d36159b064d8756c2bb6163b059d87aec14f61e870b2385f1c3c4e1f9b064385d1c198e1f270b2d8781c12722cef04d8821c414e209a70ecb85d5c15ae0c3705c0831043e9217d70b5b833a43b6609350ada829842bc2205d10f782bd419622b6e90f7c32743a2617ed0ed682db43a3a17930fb687f343aba0ae29677c30046ade1d350ada85a8456de1e890e898b23c5ade1fc91db7c75b42aa52b6f8e898b5bc2aa63d6f84d185f4a5adf1f831bd74d5be18021d4113d785c14160a366f0bc88f4dc775d366f8f44832743a263b4d0a908f4dc2ba627790ba48554c3f061d5d046c829e43fa209351bd7c27b4141927af8ecc832f2775f0c01057a82f04405123af846e832727b5f1ef10f94832a4769925af860087f94193a0af9063288abc10320a190afb87fdc121e3a670b9c48abe3d121d13121b894dc615e16ad0ad68fe6a615f0c01064e8813c679e1f55046a85b5c15be1f8111d38db3c17220851182b8c0bc15361e2717008938c138e15c70f4d8566c2db60c870ba38596c3c0e20b70ada857843de22a569817c7f942fda088705a387b1c3eea24e3043982db2679f0c010f448eb3c3f620c71065b82e046d9e38e7141382e44126a30569b67c7dec64ce08fa9d67c30043fca0c9d0e898893c49c60c730fca8b4146b3608c304e182f0c2c1e08df0e7f85ffc76ee254f0fbd8a5dc15361f911ac64953e1802264f064287a643a821ef1064d82a6c15b5264f864e8744c13860bc305424893e18021ec704e382a6c3d360c9b0bdd8d08c3a81204f860087f94188216410ac08cc3c2f2a1f95064a8938c3d8e09c70ae382a6c3d36159b0aed858ec3d760a7b0bdd8781c451e0851136348a3e3d121fc91647c30042a6a15b50f5085a844f01308f9ee6890b2411f) (ReplayFast.packedGroup 6 0xb2d31a48c114a6914b499301822bae6933249121c54d2656020b4eb1a4cc1148693283515605f5263d3e150f2aa487d0c2a061fceaaa4c7a243fca1d130f638271c3b8e0a9b0f4d82e6c2bb6157b0f13823ec3e4e0c070fe48554ca492159517ae8980c640a0a6f0e818fb8aa4931fe5130182a2414de16710b328568c2caa0a850f7282fe2889363893bc48543cbb121ec70ae382a6c2b360c9b065d8c9242c720a9921c45de26193a0b2d18228a5b43e862ac10b1382e6c120e1d3d0bda58e26485a6d88a1c4c980c14dd7d898f5e85572bb131f830ba15b62610021689064482a243ce20c2904c087c843a6169898f139262615361ec7151454626100216890bf58286c3ce614f30b3982c2c3a160b49054483224b5131e7113b45aa26113a151304258592c3ce61f7304b58586c18360b930bf182f8c3f860c630aae5e226121a2d52ac44c544c1726161b0f39827ac2fd60b230bf15fc26165a2ac0af84c74843a816f098fc38d094179977098aae82e4c3ad60b73048d5ec26113a086b2268829aa9613086b155c87472a61316890a89821a415ca24a50e8e5b4263a0617d2a684c2004113a151339389e0242cba0cc30b6187c5c2e6e1e9d05ce88c8cdba217eb0ff58206c3bb215d90f39855cc16e61673058585bcc3b160aab05f987f2c14d65331359887eb4175a09810548822843a617809840085a24113a43f10b40856c42f621e012cf887fac183615730fb98762c2c560aab0b2587764f3e20c4d0426858f4c7e30bad0aea50fc61002168924f883044142216012cf88206c16e64550bcf8c288c4e3959f18bf18288c8d6149f1844e91ec4ede21e73042585fac2bb20be305de9e4c2ede315130b3982c2c2e56096b0b0d9f5c4c5e217e33538895f2c5e30801044e87fac10360c1b0ab982dcc3ee616f3055582fcc14d6164b0e8e877642bb27b7104c085964114272310aae8288c2c7a0a4d1831874c2f6e308010a8985b0413821f8d052687a3410462140beb8c20042d12089d0a8987eb42f5a0b4905c982b94d4e21feb040d8306c2ae60b730fb98572c3f96164b0f8a877642bb208650a8c82464f9a2155cb538c2f8c2f467930b938c544c141e242d04258312c1496164b0f39855cc16e61f730b0d8572c3f960a6b060d82f8c2fc608230f119dcc2ff6316890fd685eb44a460b491e4482b94bf8147b1840085a24113a151304aa82d543ebe150104ce91ac42fd61feb040d8306c3ce6157305b987dcc1616161b0ec582aac3f96164b0eec82c643c460c4d0bc6858a4140a17ad351851ac62a260be30bf18208c3c4658b1058c8776410960c4b0525879cc2ae60b730b0d8572c3f960a6b3b98562c62a26158b0ec582e2c3ce6157305b98586c2f960c6b0ee59dcc617260a33061987c543a3a1fad04325acc6100216c104e083132a66308010b4487474109a178d0f6082c643ee20a0505a4821a43e2979318b44822742a2617e331188288c10461e230fd68557412d61d6b0f3982dcc13960bcb0f858246c69d96a3185a48a3b41725723185d69fd44c463089d0a8982f8c2fc60a2304118557412d61d6b0f3982dcc10d6091b103087472e063151304258592c3ce61f730b0d8306c172617a305f155f4613220cd10ea051f463f0616b2bde8c576c4b4253d0b5e8c2a6c3c4e3890b9e8c54343e3953d18abe8a8a2c7a30c9b054d87b1c2afa1f42b6e8c22741096164b0f3987dcc12d60c1b119185572d3a30801044e8582c10963bfd33a88322415121dd90aae832842d820b6b04c0853cc11e55ad184258592c3ce61f730b3998b461616150b19ce5f3462cb20980ae68c22743c3e1f1f1d8282f2c3f9644d18f3982dcc12d60a4b040d85574b6a215d8b068c288c2fc67f518bf58286c3ce614f30b3982c2c99416751844e85fac77fa5b5185de82f8ad6a3089d38a8879cc2c1617eb1191855743ad60b6b05b9853ccf2a15551844e87ffc63d9455185f9874c2f2a31f0b04798ce72d2a32f1b05a4525467f3e7ec0b8a8c22742ce60b0b04b58ce742aba1d0b1191853cc1435565185d585eac3ce615730b05825cc2e16339cb928c22749e821e730b3982c2c12d6339d0aae8542c4616260cb228c7f943d660c730b4a87e5418aa0a55043985ecc40fe6791064e8221c15361e270bae8b802cf236291064e824f4193a2b730bae832745c021e27054d82b6c3ef657410f1e82612eb230801044e877a417d216770b7b877dc141e150f0e7b8276410960a4b0b25879cc16e61f7305358542c18360a890bf1855c410461d8d1bde87472c52317cf2a4850a461802088d0e9a9e4442b6a1ea10fe65524618022e010f138249c2a4e1d27059382a6c3d36159b05cd85e6c15b61f7b05038751c168e1ec70f1d859ec3c8e1fc704cd82dec2f0e1dbb0fed9a7041272098d0ea095d043a422755066694442f2231d430efa95702d22309811c5e85f8ae22309090ee65444618021e892df085e5c2f1e0c4f0ac787a3c111e08670ec78593c111a6be10ea1957042b6a16830f508c7742dea3d0b0efa8b23c2e1e1fcd0aee87f2417460ae3041485614bfc21e1927b085f0c13095fe1ab109f88447727be10f398582cc0420a88bdf0d84842d115be1859a92f82d7c3088d152f52f861002089d277085fa43b4e09970b3b85ddc2dee1cf71216822342b6a084b0b258750c63ba1e730fb985a0c176e150b21d09bb862ae20a88a770d99843c320985044285f0c17f215dd0ac28753c3f9e09cf2e7082f3c2d9e60e0ae70c20042d1216810ad885ec43c020bd705448782c2ae6162b055585754189960e1b7b08750cab821df527b05bd86111a08cea7b0c20042d121e890ea1957042d0616f51b6682fd41212293f05b487f343ce61fc905d18302c3bd608290ef189efc3fd60a1b0ab9853cc10161d0b064482a24141216c10ed48bcfc11e217ad2fe05998618021e89044e8544c2dea0b0d1e858db343a8655c10b41877d42bba55a1042e831742bfa15930ec98785c2c6e17130bef85bfc3d7e092f0ada8b23c3d42)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb48b27cc7e64130144f996168de82f1f31d2d0bdf8543c17fe2a5cb87cc5a242ce61d730f3982dcc2c161f0b2ebc53de610020a89064482dc44ed147798ae38566c19767d78b5bcc5dac11d61e730fb998b42c6f30c012abc87a22faf33249233c575e615120c890bf8855c416915579912187ac42d6216d104e88b5843a814979860087a2444863ac90f5885ac4afa21fc8b73cd262419354e7995148571c2b360cbb233cc2a642c717a79860085f542d3267d90ada5c9e6644a0c00a93cc5774197a42798f0c93d02f8f308010b449ece4b0f267b90ad8859242c6e17373e1c561e62d121fe504a48785c3e2e17e70b4b8e5242a4a161b04b3879cc2ee23982b3dcc5a243fca151321dc832942cee1e1f0f8f941642d3d43b98ff2936e42a1e1d25231c536e63fca089d3f5c85a743b3a16ff0f5f878943a4a15250fb785e3ca5720baebf5cc7f94113a60b90f12874942a4a7239365c87a74173a1dbf0627821bca5731771114182a24ea323ea50b055b2e650ca39490b0d8546c3ce614f30b058322cf332339d04d75c2e62b8e159b239c582e617fe28651ca48586c2a361e730a798582c19167328a39cc781c4a097b39b69c85efc2d3e1697055b8543c17fe16ff152e5f4e62e863e810fa15b4e6f0724938a69cc7d0c2b8e159b0513947628a733a6304c05e4e6175a150d11de8547292736e39389cc209c144e6139854d8566c3c4e15c718f05b8e612266c390f6382a6c3c4e27c0a31cc77dc141e3d2512165a8e679da0904a51cc8a0cea3172398b97853bc16de17713e1cce52471720a88b61cd5f6419394c39864e8326cc7a20a9b04138d502f07317250bb382d5c3cee151f064f8a974183d4039864e8244c93b21e070acd8571cafb3153d0fa159f6610c21d40a3ecc5d0c3e8609130f098274c7a8173d9864e9876415361e2722ec8289c2c4e159b05cd8571c120e2da0a2ecc244c498249d916d285d0a93b30c9d0b9e85ed2a3b30aa3048958766193a0a07041385ed42e7a0912a76cc744c2ec63dc0ab6cc7f943ffe158d25ac827fc162e1d37040782c7c16be08ff0eff8e52450ca0b2d0b0d8546c3ce614f30b058322cc83260d90a928980c3f5d60d98fff8ca244c06150d0fd785cfc2d460bd504898589c173609071cbc5ad6652da2af8a5acd096419ce16e7046b82b5c2dde1e5f0faf85b7c72920b2d0b0d8546c3ce614f30b058322ce4b20a8f0bb085a243fca66590f128549412de4d1906575996655f23045127887d0c2a1a09030ecf5c9663fca296d0e928abe284b316890ff28544cb9320ca505b38755c2cee1e1f0f8f85a7c165a7299202c941663a4a5f99044750166608a2b010ea757e663fca089d0f12854942cde1f2f38cc9e6642c161e0b0a85879cc2ae61f730565825ac1996164b1f36924642aba65998f5e856f42c897999840082a2419121d7112c15c666113a167304b9823cc3ce615730a798212c119616cb05b58f9b42aba0a590aec87af42c8972998ff28298455f21d250bb08223ab933089d2b0c829743c2e15170b1b824dc2a3e0c7f0b4e876742dfe0b2d2f8c97ca4560209ceaf8cc5a243fca0a6114b685e3cd9521e250a9287dbc175e22833a8c859cc3ae61e7305b98582c3e164d19b13482a22ea331fff248c859f42ed608eb0f3987dcc710549198400857643bb20c59208cc246413017e1986518304c106a264504e687ad2ac3308010b44908642b621db10b9b8e5242c361e730b0582222843369e905309a0642d2e150f05ff9506650ca6419840085984b3d17819864d82a6c6f41681985969dfa4182e1ef70ebf8a19455f21fe50e928a094171d77e9b3f497ca4815167e98ff28e56411ce1f570f3b8327c50ca5f292ef487494504a0c8eaef4d37a47c1a0c8ea6f4c7d0c8bd20a9b064d94f228bd30c9d0f9d8ce82b3d3156104c05a7a618021e890ff2903a43f620a710ae48269c3b2e08b70fa485adc7292286505968586c2a361e730a798582c19166ce90a928980c3cad6ce98e8985fb4608a1f4315608309c3d3608470ba38a8a41946174d0ee985db281d3089d0a89986a43cba0cc3056187b0c3e2e0c970ebf87a74173a0bff05969f9a42c161e0b0f39855cc2ce60b0b05658332cb2d23045158082f3ab2d31fe50f128549429de086f0f228fab412097e698ff2971a419120a89157c874942a4a0c4f04379cea42d121fe50f12853bcc4d30c8904b89f1a617e20b48ae34cf62410021689064482a24e75247a90b39879cc15e615f30ac593d042d8259a90437825c4169215a91944874c42a1a3062a3d4c7f944c06086f0a928c114d35173a9840087ffc16161f0b0f3982dcc1096176b27a0875cc2cfa16c112f682602b35317f9058c5a6a63fca2603043785494e79161a98f448e5247a4a28650b0d8546c3ce614f30af987fcc2c160c8b3454820443b920bc90bd387a5c165a74a93654cc11489522ac0ba54c7f942a4a26030ab3512a6104e0a9b0f1389602d15308010b449dca418220a110e98502a63e861503053357ca62b8e6f298acd8781c7f4177298ff2970a4d6521ef70fbf8549489916b29bc948543ce65308010b4487f944c060c890544829bc144a0aef0ff882fc440860980bc94c7f943c4a1d250a9282cb4485a4b491308820041802722905ea8ee644ff61d4105a0826044c060c890ff885cbae4532603064482a243d5e150d1608570a62d1262c904c49272418026bc90f4f8543c4c22092d33e48571c2b361e072de482f544ff62603054487504168208f0b3e4def243e8547c98bf883222f79309032de4cc8145eb96bc985968c114e79334e129e4cab04104e0a270b1382a6c2b360b9b0f13854ec100e09071fd089de458922580a4e4c7bdc3efe0b2d182287d0c558208270b1382a6c17360c9b04838240c2a7e3fa127a4858744f5a2c630f9858b262d120b49041499d243dee1f7f05968c114f1921f42a264c980c3b5d78c995608209c2c4e0a9b05cd8326c120e09030a9f8bd847f424f49992482e3c2a1a399cb3a4d1124fa92) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8511cbd5f55618021e890ff28744c3cca09650fe48554cf02a0bed250a85e8459b971558a898212c2c961e730fb98586c183617e305f18218c14c60b930fe19b742b4ab1fe5398a8744a94ab1e890ff28744c2bca1de50fe48576c3fb60a9b0bcd87b1c164e244d05a15e156113a15130bf182f8c2c460c2304318298cee117f95842c85572bf2b0bbd0aae5be5611460c84a7cac73ec173616c6abcac7a243a2615db0f1392e54e02a1fc8a5cac744c3c4e0aa70aa985d8c8fa17d959946821aabb2b168922ca8544a9b2b1689058587a2c18d20b48a2cac23b429da2b60accac7a243fca0895053285acc17da1fc8a0cac2ea43dd97e958400859cc3a9609810fcc826e2ad2b1e890ff287b1c138e0a9b0f4d8576c3d7617bb0fe4854e43cca08b8ae4adec24a1c96c958f32832e2992b17bb0f4d8271c9bc964958fc182832892b170305c8853d4110e0c870b4382a6c3d36179b0aed87aec2eb60c7b112190c52ae2b160b042591c562bb26d650eec56c563b460c8304cc832f2e62b1fb305d98554ac62b1da5065c50c563fca0b910632822e453160ab0ba8ac5a243b5217a904349d7943a395915840085a242a261da905a4858a43ce21d1d04c0878cc10121eecbb0ac5a2412d61d6b0f3982dcc17961f0b16605285617da2844b90ac740c11461d6d0be9508563fc215810bf0570563d121d130bf685aa417a60b6cb20ac7e442b321520bc0ac744c2c761e2705b49c05617da1552a80ad3794138e1e9b047d9dd02bfcb0c0705cd8771c9bc977e584b5875ac16d61e7305b9853cc2c161f0b04798980aa7cb1fad0a9458f96fbca15daa1f2c326cfbcb0a9b0f6393792dbcb0cd30f8a5379612fa2a28baf2c5a242a26081d0fd685eb45eaa0b48b4f2c544c1726166d0fb282e943e2941e58b448544c1726166d0519824a43e2956e58b448544c10960c4b05258592c3ce6157305b987dcc2c361dab0fe5829ac183617e305f187f0c17260c330519874743e2a09290b36543962d12151304258292c2c966dd10f3982dcc3ee6703105d587f2c18360b130bf19aa24a6cb1f530ba987c543a3a5d65843487bb2dacb5f450400535963eda171cbab2c55cc2de60a90b2b2c2c34e249456596aa85c72f2cb242d04258292c3ce60b7305858586c14d66ca4bf32c2be4179d5e658ab98782c19114e65b51c82a22eccb73a504005599616e20a8906269e99644421e0aad32c7eb42ae2084ca532c20042be6160b0f9887c8419117c65b61c8244ab8cb16730eb9879cc16e6086b3232c246c3e3a61a50b8e561963e3a171d0b448544c11da14ed1a485019651c23a22bfd2c244c2e9a0c2727d2c7a6c108d77a5864e8744c17fa17fd14be8e1e42fe96ba58b81831945d5573a58af98582c116208c105445f6963fca5da5857c8273adb4b1d030eb682bd2eb4b1689045887cc42e2254f8bcd2c5a242a263949111e526963ad6313d28d2c2dcc4fe961a58b448f2842a257ea59ca487c74729232910b8e5da962d1216730eb9879cc16e6086b0f8587c742e3a0c6d100258a962d1215130456832b42a396ca59ca4932967f461f1cba52c57cc59aa2552b252cb3442e3944a58448831b416e958a58b448544c3a9217250f9282294194a0aa50fb38755c2eae16770b778287c3c3e091f0f8f8227c3b120849044982a4cf88a1fc50ff294894cc4a169f063990914a24945258fcc825443e6235550b5c524962a5a712598228a8a2a24b1def04468ee64ec4a082d0b168ced4103d7625afcc95896d3126a24b312c76ccb88a1f1518d2825aad44b1d2d13e08f094a7a152258ff282274ce8a44c50b4f831ccbf321def044699714af8a16730479879cc29e6084b05e582dac2bb21f150aae82164105e14f9356255f16c48a66c50eec85764a78a096b0f3982f2cb58953c58400822742aba16590ea7826042e0609190bea90be2cb8b1fe524e2879cc2ce642453b62527163fca084b04658f9b43a9e1f2f057c85c0c3a5a4d38bb62dcb143bb266c5852582dcc3f965ac58f8a9ab16adb21d2d369c5cb1610021fe50a8c874643e5e09810ea7831943a42170311278938a898b1db30f8a82f2c3f961e7305b9825ac1496081b36228cab2be8b0c890544832842d820980aba2c3304130167458416989143fca1e2d0616858b42d3e1def040f831ccda8a088d202c5b5163fca089d0f12854942cde1f2f38cc9246410960c4b0f39855cc1596096b0ef58332c2bd65a45054e8546412c61605058487912b48b089d0aae8548c14b268450482589163fca4245857c8753af88b50450bf7571166b8a089cb622c2274b9a20a3d0bf1551162a5a26c115609af44104d5845b2cc82272d08b0b09052252116e7b24c3913bc541162a1a1fc5066699e14105a1def0ff28753c15f22df4b3c2c7f94113a1def20429fc142bba4e850e90948142be61e730ea582b2c12d6155d063e856f42d7a1ebd0b4f87ae42c8a1d2d2fcc820bc2cde14f92f42c238ce2721e12a742c2004113a748504c087c44116215f305f9879cc16e60c0b04b58242c1496155d130685b045ca17485844e825cc11e615730a7985b2c16d6155d0ade87af42c8a4900a042c7acc49597f05a0829b41411621f11338287484a4096705840082274130216730479879cc29e6084b05b5857642aba0a5924805b416113a15f305f9879cc16e60c0b04b58242c1496155d0aec829642cb22a02a082c2004a00a4a0504c087484a40a0bf305b98292c2bb208a106508af12940b1d190f888ac32a40b1fe5045887cc43a9e0b110b288254415f2082f062185c34d3f178058400857cc10961f31045085762a00b0801044e859cc12e617730f39855cc3ee615f30ff98582c109608cb06558282c115608b10f98857643bb23e6d182c87c4411420a3d0b1e967e4175a178cacfcc23c45ca169f9860087f943a26267d1c6a875043d8e09c7054d87a6c3a0e1e870f1385eec10ea0c0d0a81856646f460cb905f68ad3285f325af0f975f3e6f7a25cf9a4bc8336c2f360bc71514553e616a2) (ReplayFast.packedGroup 6 0xb490f98822c43c524ead058e855443dd9586d84008a1947a4a1dd90aec82464c9f1406d8ff28744c12ca15530fc18ae92ef5b1e6d0f919b422cf5b1e890ff282f9413ca322cb5d6c7a243fca1d132ad6822543bca15e50aa987f243e460b031ffc556b63d121fe50e89859543cca09650fe48e7b42aa551ad8aee85572c35b42150600506b618020a390b1c82d644a914ead840085a242ce60b0b229c51ab6e15a772cbd56c7cf412255aad8b819aab618021e89058698f94545278ad301a9b9e410a21f910fe48c7a4b66964ad8f8694ad2895b17033c56c2c34c06a08510fc8968d2e15b0c8d323a542b62a261f1d0b8e85eb44e415f2d8a8987c7464fa171cbb96cb9f4ba5a0c0118228ab042a8608270b4182a6c3c4e3bf50b4c94f343a815d2d864e8ab042c4e0b9b055d8ce82ca5b0c01197c8ab04184e16270f4d82e6c106a0ca3066382aec197a3c6112a4538b63fca2e431aa1822542dca222cbd16cd38410626a2da1168c114f05a1f42a916c300417822d82a116db2a417de53c90ee382e6c3a760c071624590b6127617fb16245e0b655820c270f4d8211ce05b0c9d0a9e874f478c9402dbbe682e3c3d9e4bcd192482f7aef9b7bcd36e68c92417de6ca8bde6db2a4191e0b4f25e6ccc54eb9a0912a9e6c748454a963cd85f78c114a7917dcd8b8182e4472d56dcd86479b2a29b9b0c430ba15d736d87255cd9c2c88002cb9b1e73143e517367b8a76a52ce6c21acc0ea0a6aa4e6d9b343fc971cd860a87854729228650b0d8546c3ce614f30b0595b3619162602b366c7be4908946cd8f448744c2d5a09ad0ed785a8cff4952cd8a8991d043a621d1d0ef985fcc2ae61f730ed5820acdbca166cbc66c9b042e8558cd8400823c41302080b0ef897992c19b179905b299d32fe9b080105448d60c19114f4d8b448582c17962382b3a6c2004da9a1e730ff98582c10960bcb054487b643e2a0a050b60823c2da9b1689058585d2c15960b4905f88bf1413f222833b5a87fe43db1514daf26859ac3ee617f33526579368c9a150d15529e692ec9b1f1d0b8e821b45571464d8585879cc2be66a4d8a868af52949b678d0b058782c3ce615730b958586c3b160aab058d941345cc6178d042685b543daa1771058c9c942a09b16890a89823b429da0b9305a48a1642ae21675052659e362d120a890644855c455216b8d8b359e692971b2df90f8e5ce362f3615faa9c6c75ac1036698ca1c6c326c15360a071fd05b6362bb61fdb054d85e6c3d8e0b271cbe5e63613362e5d13085a636b88a17e2a4c6d3424e31b0c7d053e9ad42c31b099b172e899f2fd1b6f290fad57a363ffe16b92d46826e2ed1b092d10da55a3618020c9d0baa87d542b695a8d86728560ad51b1e390f5c52a36188671753b0685744ce820a7b0b3d825ec15361e9b0bcd87b1c160e1d871c6a821d4196a080cb846c53dc2ef20ae923fa97fd4e41a740d0edb85c0c81ea17b7044e8f8343cc21d610b39825cc3ae608f30f39855cc16e614f30579857cc10d617eb04f982d2c3e16094b048d82dac17c61e390aae876f44d6a0bbd0b18826e2ec1b15d133a0829ec2cf60a9b0f4d82d6c3bb6359eb906d711416d614f304798f832f81b089d0a89825ac2c364cb4ba06cf834a81b15130b39875cc3ce60b7305e5856ac10d617eb048d85f8cdfea0be2affad6fd43fc96ff58fe18288c172641e50619874728feb1fe535fa96fd615f21db6b5fac76dc2e0640f50bdb875e4e3ea0ae90ff29fbd410fa5c450fa18271c3d3617bb0b9c83194efca0876b8fac7f943b2a2e011db985ce2fdeb0801044e8544cf01250f53d84943943bb215d9042c87e642aba096b05b5879cc29e60a8b04f585fac11e617e304c0824642d820cc1059187d4c2ea615293b0a543d610026375044e503d63fca0c4338ba82d0c3d8e09c7054d87a6c14f617bb053c822542e714b75840082274eaea6375ab72877642bb20a3d0e8c87e64d2217575844e9ec24a1ca15d9042c8557412d677e53f3a5c5d63fca169517008eb3414f17e758f399a742bceb175320f25b9d618021f45046285e843eb166758af687fd28ceb1e6d0fcf5e9d63a2654750aa98271c3a061e9b064387dd284eb16890a8982e4c2ea641950e8e5d1d63f0622dcaa3adf4e43a256475b73c8b9f4931215db2e7c5a1d63e2a286505e587f2cc0eb1e7305b982c2c12162602b7dac22742a260a9d0bd182e4cb112161b048d8546c3ce60b730a798582c3ae6385cbedac7a243fca08950f729d6d62fa61d6d0fe4596d6113a1513058587c2c19161e7305b9853cc2fd61d6b0a8d82f8c2fc64eb586119b2d2ed6b0b65345a55ad63fca1665045182a12f56b0a1b255a853cc3a154ab5a3e494622e56b1d7d273c54ad6c1aa1d7d1cbe8789c4a0664d4b65ac588c996b0b930bd185572a96b160913c0592d63fca2e551b065e2d6110e62d506435a2d63e2a28650fe58bfe4f33160b58ebe89842816b0c010f448549c164e159b0bcd8266c3fb61d410ee887f22b66b0c010f4487f943a261ec704e382a6c3d360c9b0aed87aec3d0e1e270bdd875043f921539309a87e0c2aa608991b3a584d618021fe50e899e8d42b2a089504b28554cf02a0bed11b55e8d611321738ad1ac30043d121fe5062188d0c3d8e0a9b064d8576c14f61d410fe48774416b23b1ca21ac7f94c06a1d9517008789c15360bbb296a580d6ceaa1ec704e382a6c3d360c9b0aed87aec3d0e1e27055385eec95aa51d524ea8310ca5aa1e890ff28744c112a1e6504b287f242aa6781505f685accd3ab15cd0506527562a7208990f9c5475618024ed50a9c95a543e721dd111c653b5618021e890ff282f442fa21d410fe487c64d9294ad58ff285654a5ab0899065c58b5615361e9b04e39c352b9ab2e0123aa933563a4e153905cd876eac9ab152705938566c2f36099b0fed95d52e1ab1e27170099d52c1ab1ec705e382a6c2f360c9b0aed8336caeab2e7d31bc59d563afa1f42a3aac7f943b2a3772adaac30043d1217d105e887f243a82))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e730b058232c179674c30f8a875c4729209810f0d831642ae61ed91eee85b2c180a5844af61c20041596161b1ca49a1d43e2a17cb0fe5855cc16e60ccb04859d30c3ae20b0904c0831643db20c0505225d30e100217090ff88260412321ed90fc285812918716890a8982054182a1f650bb282d94145e4e8326a182d2412e27d4305448c50c12161e7305b98586c14d62d8105c95f50e105a162d39218577a9a870801044e82c2c2e161f0b0f39855cc16e6160b04258232c2d961d730fa5915f45ada555127a0856f43d7a091904c087fc42e120c0504a25c90e3d12082904b887f248f0608010a898744c3d8e09c7054d87a6c154e1f271cf68554c3aa677ad05c98f59413be161b0f398582c1516170910418960a8f0715130e899160c3ce6161b05c98754c2aa60b630421877b42a8616b3055382a6c104e36dca2c1c744c2c16084b0465827ac2e120b851f36824142a4608cf0ea98b38a9d0708010b448576c3bb60a9b0f4d8209c2d4e420305a4825c49106161b048d879cc16e6160b046582f2c3ae61f4b0b848dbb43fe24118a441c544c3a260b930ea99b5b28107160d0b4493ff4102a0c150fb285d9416ca0a2f26e687b1c138e15c7054d87a6c2b360aa70f938289c84060b4904b897b742bbe162d2b288817471b222830544874742c161e0b048587bb43ce6157305b9878343d16174b0b958586c1996162b055587f2c3d1a469ca101c544c3a260b0b0f858322c3ce60b730a798582c3ae6151b3ccc82e4c105a162d0ea98577c2aa60b6337fec328c18254ffd8e899bbf4145e4dcd0f638271c15361e9b0a8682a9c3e4e09df2f6e8240c9ada15df0aa9858b440ba17710ea99c734d0ea0a8905d28582c3ce637bd0b91874743b5a17d2b77ec5a242a26179938be98df496fa0c1d0f0e973f43db2084b1e92879cc174a17a5333e573f61002089d0a8c82464aaa21ebd0b5e95df4174a17a5050287fe4f7c258450f3985b2c2c1615730b84825cc4b05577d84008a1943e2a098105e587fc45c754b7db8e699d34174a6874b1bec58b42ee271cd05449a1d42c160ba50f399b532cafb476d1e66515f6113a1dd90aec924642a32566cb8bec5a242a260b650bcc9f5b42bb20ba50bd28212c3ce6667d85858792c3a960acb0b0d82d243c720b9305f887ae410661544ae3ec7f14d8fb1fe50bbc9b7743aca0895054a825f4ff7a15db17c282a6c2a5a1ec728ee8577aff7b7d3d044e85774ad7a0a2f38de8577c2a5a6b6d13e09e8b4104e0a9b0f5d854e4c83a15f305f9879cc16e61e4b0ea5825ac1496155d2b9e821642d7a6a8cb8dec20042c5a72511d8888174a29a341d045883304594556bd8f4487f943a2615e50ef285b943f9215530f0185c8cfe7a15df305e87a6c3af608fb0f9382fe42fa61dad06549dd042d5e162d38e68c172c17b09c7316e87d0afe7b152d0ab689f049e7b17d313268309aae7b1fe50e89877642bb21e190bcc8233c2ade173904f289132867b152d3d165f4f62c1a41dd0f638271c2b8e1dc705e382a6c3d36159b05cd85e6c1936085b0f5d829ec3a0e1e870bdd87c9c2cb60a2706038336c4f82082d0a968577cb5a208cf060087a249fba61ad0a868277c2e0625c30a9c85ce411721e19042887e443db21fc90ea082e6476aa1569059a831829fbb7bdd0a9c87ee46d02298305585ef76fb9a087529ee92f763c3215dd392854f763d12234b0fe4856446e06338ab6eedfb742bb60a9b0f63825f45f0a152d0aef833a43f8a176128eed0774c5ba397ca0eec583472f97edd84be99b72bdbb1d130a868277cef5a6d6cab6ec238c158966ddaf8e8577c15d27c5d0bb087f14e9ba160d316ec58b440ba4e5d0f0a87c74175a441cba6ec30043a26455d1cbe87b1c138e15c7054d87a6c2b36157b055385b6c11f61f2705138543413be5d5d26b68554ce42a08a305098238c17f250150642878843de15d5d8ff28744c2cca155305b182a8c1425455d8400858b440ba4e5d0f0a87c742e3a30c31291879ccecca4a6504c0539762a26525d0f8e85c742f5a2523155c879cc71b20bcb10f054976182a2a5cb12ec5434545209debe2ec5abc3b8a7c9d041685dc42ec25ad138e6881741512160b0f058242c3ce6157305b982c2c3d16174b0b958586c1996162b055582fcc3f961e8d046798e742c1a64a4b1cec5a243d1215130e8990a74138e1dc70f4d82e6c3e4e0c073c9c9329413be1703234e82e942f4a0b4905c9826a43fa61fc90aa985c8cc969469d8b4487c545ada7515392882d2412321fad181c50a76560208cebe4ec9f04144e159b0ae38e5f42c1a17610b1685dc440ba3b110f8e85c74151217ad0fd68aba46f795f1d8ff2854b469c226c115609e8b4d6da082706138289c15361e9b0acd82cec3d76157b0b7d82a9c11f60cc70403927b42d5e1df90ee282ba42ec2781d0b2a9787418862ba50467578762d121e890a89828bc2a725ced0467990742be6756d0f3982e942f4a0b0b0b0d82d24172609a90fe987f241652696cb20eda934883b0b0d04ef5e0763fca1da50aca8200418021e890ff28744c2ec208cf2ad68799412ca0a2f0a9c973b43f9215532c368f49450ca1ded05b185acc2c860ca30aee955444c1a1e19048c832f43e7209810b1097c2293db16a30ff283274c5da15952d7691bb418861543271682cf415e20984a376c744c95da6d6cad76c54e4a5da08cea576c2c0c43d61542a976c540c615562ed8ff28595418ca08ceae76c5a243d120a2f27b682d9411ca0abd0fb1855bc707a08c505cc878247bba1fc90f39820a466c96f6da0368233a9edb0a2f373699db2aedb17630fa259db616ca156ea3b6c30043f820bc1065c5adb6177617bb054d87a6c3c4e0c2713e05f5b67a4a2865248c5b5b62aa64d6d85b19d1d2eadb15f30bf9879cc3ee6161b04158c492d2db1d1304138309c15361e9b0f1385eec7f8a1552b736c238cdce94e6d8fb285d94b4d9566d84798296429e60b6b0aae569b62d12084b0525879cc16e60b0b05d582fcc14d6) (ReplayFast.packedGroup 6 0x1e730fb9859ac5e45600bbff9830fccfe57ff38ff2831cc2eee099f3fd995fce683a232cb3f9d7bcc2eee170d305a8c924dde608f723e98a9643e626df33b46873dadbe716893dd982eb43e3a086b0f3982c2c169215a90ea887c24176e17711c6a91de43f6d5ef3ad799cbcadde73b9915148571c2b360cbb11d09e9e42c715af38b86982d464923bd8b979c20042d126f7323e98a9643e6208b10f88826043ca21f2105a482c2c3ce61ff30b05821ac3e3a0bad064487c24178a08f0b7b9db5cc2be617f30f3987dcc1616161b0b3587c742e3a61a504ef9bd4c2bbe49253fd98a352dae708b105888233caae7697304ef595cef16a0af4a2b9c25ac7e7a1d6aacb9c2c3488696973858685c0c8869717384258fb84149561738427905ce39f21dcebf39c2c2c2c367ea4b739c323492f14e73847182c34ed65567384c087c846cb146738f85829ac12365864b539c74546cba16bf0e8a82c54729271cd0b0d879cc2a5a160b19c391b32c8e71f1d0b8e873b4cf6558738eb98a404b8c948738ff285894124a166f3ccc87cbaff670c250b1f57ece2ee247b2b7d9c543c3d6e1db33ac855ece4b425794b3d9c2bb471b147b385449eece2c16090b0f3982dcc2c360a6b1ca48bc8a876745b337705f6ce16160c8b0f39853cc10d6151b1ca485c728b6716890b058782c3ce61573058585cac15560b490f4696992bd671f1d1861967329d672b99065d5dace54524cb30f638284c153608a319015aace3d363ac0a559c586c2a361e730a798322c62857cb38ff2831942e321738a659c209c144e54b3854d8566c3c4e15c72a3a562ce184e268504c2522ce2e3a65cd0b05542ce3ce60b7305858586c14d67ea4b799c26f42ab94f3384258292cae671e7305b982c2c2c360a6b3cd25acce2e420888a599c59cc3ae61e7305b9821ac3e16091b3cd25b4ce2fd6081b050d879cc16e614f30585829ac3a167c331748908caa2671fe50ab28ffe2826708010b448212c1496164b0f3982dcc3ee60b0b05358542cc54a7c33211982a242b622e90a119d70cc2e397c338f8e970cec54a1db3055b8bd72e867089d05f18778c46460bdd0591560ce1002089d05f485fa43d720bb6b019c5c34c319403385bd827ec67195fd385968a5b46f125d2d329655f4e54c626a304c051f4e2be617f30f3987dcc1616161b35c654f4e10be24f0b1e9c5ddc133e09e70ef7830fc2fbe1ddf0f6b833a42a5a76d2bce9c322cb3a70c8922d182a2293a70a6138e9c8004119d51d38b39875cc3ce60b73043587c2c12365b52bb69cd384f45a2ac1235685834104e0c2705138589c15361e9b0acd82e6c2bb61ebb0b2382a9c2ab617bb0f938201c3cb60abb2fa982984119e735325a982de4145d5f53998a8233adea715f30bf9879cc3ee60b0b0b0d859acb6a70b0d3cd28277a96a70c4315d25cd4e18021fe5372987694142a0815362996e4c152a6bad0a9c828bca45a641d0ef0857cc3a4209a10f398ff5410720ba513895b94e18021fe537b69b14c3aca0a9535d6854e4145e522d320e87784eada09a105e289c4c10716c53860087a243fca1d130b2a8ae942c860c4323b6854e43bc208b90ad087a841652309505289deb42aa577938e7887aa2af273315100089f04f7273bc10f9d56e4e3fca15130e8982c4c3aa615b30aa99d84c10da44930ed287e942f4a16af046782494e526082d121e858b42bbe16a318228e4345f0a6b6d04138309c15361e9b0f5d855ec154e08fb33d691bb2e52716890f8e821ac2cd61e730fb982c2c2fe60b49151a879443e6144938b4496c4c13121fe5152c857cc2fe6756d1a0e879cc3ee61d65121e82eac2c36166b0e9287e0ce9c55b13b4899ac4e2d1208b10f988b73487c617a905a482c2c2e161e730ab9821ac2f561f1d058e830b43dd969138b44857cc2fe6756d0f3987dcc1616166b05a4821a41639761384ef85a24aec608b10f9882c443f067413220985c44185208cf0b819aab4487a352d16515d04e2f4a16af3bb18233a882716890ff290f8c2f520b49058587c2c19161e7305b9853cc10d61d730a8d92f8cecca243d0b1687494c3c615dea5f1c20043fca098123b19299287c708010b4487c5450ca0bcb0fe5879cc16e60b0b048582d242b521e510b8482304130161e3840085a243aca17a905a482c2c2e161f0b0f39855cc16e60af3046585eac3ae674e338718330413024a65041682c34f45974e3858e87c74105a0c2d0f7689f0449f22a8504135c38e100215130ba98233c152277630460874142d5d7763b5d287f92aec71fe51a0e91d8e105a243d0b1687494caca15deb9b1c7f9415b24e6321b1c2be4119d7d6384588a9643e2227aca6b1c2274b88a32ad29c682f8c2bb25963851e97e52d2c73d1b04675258e10025c4538aa877642bb216c11df65798e2c163ee104855398e2a2671a30b1f890f43b6630c32cd1879cc18160b0b04b58586cb88a4d093fd18782c12161d0b0ab982dcc29e61dab0fe5829ac14361f1d3cd282f8cbcea17e2bfd1c200419120a8922d196e8c130216c13ed19c55465595ba3840085a243be20ca105a4857642c523d54bed1c20042d120a010b6082824655a0ba922b25168e10026ea30b445668eae2a3143178d97112e3471fe50b719da8c2ade1e252f51c3334d8f96ea3a3e496a24169176a3840085a243fca15130e8983334b8fa0c950f4a854942d5e48c339e187854174a17a504679248c3ce6167305858586c2e3637bd05a482e4c17e21fd30aa982c0c96460a6b05b98242c149617090eb882814534a0980a591c2c742e3a1dad0416858b42bbe1f230be987c9c3d3609c706138550c1826168305d1824ca92470801044e8582c109608cb0435915f4e44617090ff882fc47aca0981048c87b6461da4f40a511c2f742a09722384008544c3a2617710eb882814100a15df0f6c854b418b2098104b9875cc61863d650ab982dcc161216cb048d8791417260ba30fe985bb42aa60b1d0f9182c0c3b5a4f3d06095cf0e10027d6d1e928a194bd86)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fe539ed829545c021ea9286d8789ae7b71d13151487b1c138e0a9b0f4d8789c3e4e15530e818f5bacbb708010b4482274c1b64d09063e829f4d6a20be904808973410960c4b05258592ce2e61e730ab982dcc3ee6150d058587a2c2e56161b0ae5858ac14d6150b0aea8c1641512678d29759bfac2ee20b493a8a821947a4950db854d820eac1b716890a8788174b5a25651370d824d4db1a485b212d82d24dcb6160b0f058242cbcc61e730ab982dcc2a1a172b0b7982fcc60b2695b0ea882cbc1886659ab4adc2004113a1d31054882b041982566513369c942dcb71689054483224673a678d0bb8876a42ce628650e8e879cc2f5a09cb04325096e10020b0b0f85879cc16e6160b0ac5875cc15120c8905b885dc45959485b8b44822742a2609890ab887eb487660a890e8e8582c3c16090b0f76878cc3ce6157305b982c4c2e5615eb0fe58c1643e2a52eb05d2830f43a45559b8fea97802cb371e890b3982c2c3d16172b0b0d9ebac9856339d182c9e4e4640a1e0b0485855cc16e616f3055587f2ce23617430f638271c15361e9b0f438789c3e4e449b041487f242bda17d105065126e100216890a8982d24ea2a1f150ed299c6c3a3a1fa9155c874c43ea60a91056085e32ce3708010a898744c3b5a17ad05c987f4c2aa61d030be985f0c8a361e5104c095994d662651b84ea9c9428a3708010e989dbac13020ac12b325c46e5c021e27054d87b1c6d9a17030fe75b86e121a6472a70dd706c2d2a1d950fca829545c023f830a9382c9c2b36179b04cd87f6c4ef26e72ae0ddb9e4c6567cf8a60dc5a2416920b0b0b85879cc2ae6160b0ac58212c14160a890644828242ee217991fe65bfae2f5a082319f087472afd71fe50abc83154132a16f90a7c82be415d2207f3d35907aa87d7089d0a89859cc3ae608f30f3982dcc29e617eb048d82dacb88a17e305f18288c10464cb4a0f5d96ac2b6e16cf397582c3a9dd70a230aae5dbae3be22ab906448aba49b297aeb8af982fcc3ce60b731dce5cbae2e9e5ceaa975c55c43f5a0a893d3287e32b9d7176128b5831d4c6d650eb0ed987a7c3efe16ff05ff919ac6cba17bea875c7b3c3f9e089d0b7a8273cf6d60c9f0f4e82e748cd66b510edf5edae96d6092d05a791aaa96d70acf0f279c634fde9636b840085a242b620b57041b858dc2e6e0ab70544919ac3b66160b05eb879cc12d6698aa8b5d79ac156e15d70ed995aaabcd70ccf0a868bd74bcc630bd2bf9599aea29a1e4ea335c24b4d0d57a6b840085a2411020c810608828443c2e1f170b4b8219c3b6617610e98857cc17e61e7305b9825acd715686ba03585d3cb755706b848685d44e94a1f30a035c2004113a0be90b3b87adc2ec225cd2099854348d5608f6add5dd6ac156e16ff05ff85a7c2c9e0b2f0bb0945348d560cbea6d5cc48c985575ab8ed99e6accb57088f0bb096292f35751ab0bcb85d848d5656ab0aeb546ae8d5661ab866785434ad5617610bc78313c96666418ab55c543410ae6aaaa355c2f54126a542b0f5a5aaae617a5e6337e55caae3fca082d2795992aca9564cab062a912aa995740ab11da934aaa9571e2d0f4f592ae3c5a1f7ea255dfcac3c5a1e9f0fbf942ac5bea1fcea855c7f94c1570af90fe7502ae5bea2204bf95c78b43d3e1f7f269553cae3c5a16b6bb95c78b43d2d572b8ff28ee64172a32f8bd95c7f942a4a16a33d168244c132a58b2b195c7f943df26e7913bc574aea3b216a32c59534aee256752b849a85f54f255652b8b1685f5a8a57162d0ff35e4ae3fca702b0f5a82e547731712b8ff28b414576a0a070b038781c77320a9b0f4d8566c132a3604a315c5f54e0557a2b84169a8aab45717d132055a8ae77324a2b849a9c8ae2faa1eb4a915d15cce2e6644b3fe582dcc9f956c2b857c87b3a98573b112f3195fcaa8570a070b038781c15361e9b0acd8d81290570bd53815c24d4720a1eb4b015d5b64f1f27c78bfe5c7c2c4dc15fcb8b818db32df970c252bf953f2e104a4d62bbe5c7a243a264dcb0b5287a942b4a0c9f05f782234be160c1f21e5c2f54126a092d1dcc87ad29b970b0d064e8744c9d9609c30ae1828fcdd9615c70acd8289cafe60c250f628284c2ffd6ecb927185f3a9d970c01064e9632c10320a190afb8783c3eee4acbae659602c15ee092d05ea824d4ae955ccb845882c44c9961db6ba65c7ceca9660cbab265c5c0c3e7236a312715632e18020c9d39a585d543eaa165f066f8567cf696580b0fcf824b4ae971eb533a5c281ca9661e06bda5c22c4162223a725a5c5c0c3e9d734b8f448744cbc96738b20a585ab42b5a16170ebf9c82cafe60c252c0587b143f8a1f7f0b5f90f94165a402ca0a5db9e4cf16784aaf25c2f7c54521ec704e382a6c3d3616fb0f13823ecc49615e73f0593e2c9895624b860087a243f62087106389262a98977e0b0f4787f149cc5644b8bf58fb841035784bafc59fe2c126e32492bf982f143d8a72b505d75fe2ee7166a8aafc5dde2cdf17207f2bf953e2eb5160c4ebbc5d4a2cac49578b84968ced2cf1757f30f6283094ac4a1e96b5c5c292c10364d62b9c5c30043d121fb10438831c42b922a290f638271c15361e9b0b7d8789c11f6498ab4c5d71149a11498b8ff28744cafe61ec5061282f142b8a16b70f2b8555cad1756b50aa9827942ec608c4ad45c7f14afe56a8b856c92a2ef616628b2945c7b14afe5628b8f448744ccfe616a50f52856942e1a5f0b060f9a22c3fde47d337855a22e17aa092d049a87ad4140e0a9b064d9cd22be17580b3785c7cc42ca26c0b320587fbc57aa0c2ebd85c22742a260cc305618327c3d3a0b9d2c859142c17fe170d3a855342e165a7a2cba85d82d464921d2d39ec5142e7bb23ee115ec5642e3fca1ec50e928249417fe086f1c818778afc171fe50bef8267cd4161ec50b12824942eee156f3ccc85abad4170bef05ef9802ae41708b105889f02c841717030f675f02e3e8621350e7a5b02e11620b1105a785c0c72d5640b8621879e461ba1742ac05c57cc2fe6) (ReplayFast.packedGroup 6 0xa950aca9585c145e4917043e971145452163f264a9045a922f089d0eec857642a327f94a08bc22743d8e0a9b0f5d854e4ebce27a4ab0bc310c16861ec704e382a6c3d360c9b0aed829ec3d0e1e270bdd8ff0c19721e19158797a8c2c7d64178ff2822748afa087d2e229b634f31a2a2920a3858fc3d8e09c72ff29325415361e9b059d829ec3d0e1e27055387c9ccace0a2f06219979c152a15951fe1832e4ebcf1e191306946b2cbcf1fe52cf3822544b8559e78f4487f942caa1e650fe485f44faaa0978bf73c7f942f2a0c950f4a9b19c8ace17793aa39659cdb1a798d2e22858fc2a4a1e250b57855bc45067567151487b1c138e0a9b0f4d829ec3c4e17bb27318233c2e0655672073c200418021e89062196d5412f20b990f6c8786412320cb9042887e443f921d4104d4874842f4209813c0a8754c7ac97567bb538277aaacf0a2f32b3c2d94ddf94567843e85de4b2cf08010ff282274e4ce163f3bd385abc144a156f38aa877642bb26647062c829642fd6155d0f398746449a972678ff2854943c4a16af0ab788a0c8af96c678b4487f9412d61d6b05b59df943ce60b730a7985abc2c161f0b0479828941912156f05f89fd34169177a7844e8544c720677e505f185f8c2c460c230aae82ef42f4625fd05c95f69e15b264ad36d3c7f94b64e1ec50e9285894124a163f0ab785abc3b6639033bf29e15410fa58a70aef9da9cd54e09debb53c5434966647d32f599b31c91667998b553c2c34545209c70f4d8331c1206089d0aee828d42aba1ebd0ef185f0c197a089904675629e113a1e230bb88778c15120a630b318582c3c166b510f39855cc2fba172b05558b98c18995b27aa9387454184a15c505e2858fc6112156f0b579d49c9ce609deba93c5434e18d5527a893876cc6cba3b110b1f8c2242bbe160d219e5449e3afa7226b093c2de4119e44ad05175789e2a26150d259991f4c51fa6cc70b8e87c74ec9a0be306198bd82e44f60270b1f9f09cb55a08cebe13c277c2a1a4b3323e99b31ce5e61f1d046782de4175a0a2f0aef8310c2a5a2ba4b013c7f942a2616e32f638277c2a1a4b3323e98a3f4a48e6cc7211987c74119e0b793b2682eb450fa086d05178bd843ce60c330b05827ace8660c893ccc85fe42be2156f28e3c5b943ab23b8d044c8e632bd8f0c7505868a8a4e99615c70acd8596c119e0c012ab985c0cf15a2001042882f043bc216a12d9a5b31e10020c6b053589ce440ba157305b99f6cc1016090b2be95c31e122a0c25185e8c224bde57f47b1e98577abe8f66470aec5bd1e113a15133d5a85f8c17c60c630fd1855743f860b930b0d8246c2a361e7305b9853cc2c161d733ce95d51e2c1a4947259985c34d28d794797009651ef7262000b4a3c5ddc98554947b0a3823dc111a1776b0a3cc2f498554147985e9798cef955e478f3982dcc10d61f0b048d9fa92cc8f089d0bf19658c17c55a47844e85b5417ba178cb923c83f4c4615247a4d292ccc51fa4f330bbb9ff2cbcc67e0b05b993f2c3d1d44478400822743caa09550aaa8755416aa095d0b7382b5c16ee09ef042f8317c3cbe095f0faf8237c2a021f0104ce85e74870d53878e818d934128543878ff29c81c2dbe0c732443826cc2b660c150f0a8e5242c36151b0f39853cc2c160c8b0544832242ce276870b068ec42ed0f16890ff28267c11fa6c8705a4856a417e2096f0e9687894720a65fb25158767ad90f1fe52975825c42f3e0caf059695b64f65616f937835221e44c2099f2983823f4ae0e1d9f278385d3ade0f4279054753c1e3fca0af92a8355c1e10da150d0f8e8d074bcc6086b05448a48c191153078ff28267c11fa5e070bcf9641c3b3e2dc12a83cee64ca0f1d2d25155141e3fca1ef92ffd5641e175a69078fff8543452421f1d0501831ac2ae60aeaaf03c7f94165a6a070ecf854342e9e24f1057c9681ebe522b00b503c2f54ae567006b903c7f942dc61db337fd85e7c5b8254070abe8267ae80f1fa305c95501e133e170d2003854343b3e0bd52403cc534e00f092d1cbc5401e5c024cd538fa5001e49e2768cbffdc79f42fc55ffba70d87f92dff752eb323d95dec1352099f257d85c3497f657eb31fd52fee10fa1cfd268482a3ac7f71e890ff29b6343f9279fb32fd9cbec3cca174eb2fdc54348fa61f30bcfdc5a242b5217a90fd483224dfd61e0b04858742c2ae60b730a798572c3f960a1b0f8a94bec2fc61e23043252bee16a27888b97ddceec3b3d52fb8b4487ffc2b5217a90fd48754419126feb0b058782c12161e730ab982dcc2dd615cb055587f2c17061f152fe087b8c189a1771043255dee2d120b4922dd82c2c2e160c8b0f39855cc29e615f30b0582f2c10d6176b0bf5827cc2f56151b0644979ec10fa6e1b24dd8267c2e1a1f152bf587694acf55e7b8a8985f8c17c6082316c6559ee3ffe6e1b2e3d821f4133e1e7d0b869306c11a21f310a869d1ec3b3d5c7b8bf182f8c10c64274ba3dd306c11a273bab23dc5a248f760b49058585c2c3ce615730655821ac3d5677bb11dc8e3643f4616ccbbddc5e343a3a08232eca51eee2fe247c90a768582c5f421eccb9ddc5a242a260ccd295d926ec8b760ae50ed4821a419126feb125c516ee2d120b490585944042e1549bb8b4485d943eca0b491c6c82c2c2e160c8b0f39855cc29e6160b0655821ac2f56151b0644909d42f1952bb8b449b634d9760b49331d82c2ad9771e8904d487f2482762a290f638271c3b8e0a9b0f4d82e6c3c4e0aa7061d8301cf6761e0b0485855cc16e616f305f9970eaf6771fe50544832242ce2177105f8832bc12de0a253a9d9e4ec10a2174eba9dc7f943a262e550eb68bbfaf2771fe50f5499f6c152a1f8304f68338c2d65413b8ff2829545c021e27054d820ecb476663b8f3982bcc2be65c3aad1dc2c2cd8760c6b0b35855cc3ee616f30bf9970ee15221d30b61dd20ec3a620b11221d9d5943c15443b854499e342ce2281d0e8e520ee3be60bf33ab6855cc16e615cb048582a24cf1a177137f582192cfb7))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0719fc589beff5e1fff0f16877fab8df0c9d2d2a85a8c3c4e1527054d8566c3ef6082705bd82614150a0bf90471824f42c257faf97008789c15360a070abe85c345f3167af8f1682ada8f5f0a61192482ba4935e2e010f1382a6c140e157d041a85c343d696daf844785de4b14975afa099821ac14d61e7305b9825ac10364fcaa4d7c7ffc13fe0b170e9b8203c163e0b5f0b3f823fc109e1fc50bbc9973c3b4668aead57c744c2fda155305398789c15361ea6a157c582c2a161d0b11c3879cc3ee614f304b58592c14365c452fa35a2be3d121d130fff920bcb4aa1dff0f1695f3c2c1a090d0a8685cfc3b9e5e2f04c287dec11f614fb057d82a6c3d36159b0bcd8576c2c760b3b053d8581c14760a470f5a8d42ca89e087d0fe48554c96ea1d332efb854babc5f0801060085a243c321fc111c3929043a820c89054487484130208c10f389b0bc92c65c2f85f89a542d85f168922dd856a417521da90e9894b342be61e730bc5520be18021e27054d87dec130a0a850fe0875043d4209a133e755f3e3c5a6aaab3e7c5fb43c4e09270a9382a6c3d36159b0fc387a9c3df61e4705bd9513cf09e0bf92b6e829cacb9f0c010fff82f54186a0ab50b9f875042a1a1d2119ae878b43bfe5a550b518789c2a4e0a9b0acd87dec104e0b7b05429813c2c2552cf8e8987ffc1936169b04cd8766c15361e9b0acd82e6c3ef60a070fc38261c3c8e0bdb0b838549c2ef62e012d2a827fc162e1d37058f859fc11fe1dff0674830943c5a7d4f3c278554c106a544ebea7c57c48a9e1da3064e82614106a093d0eda5153e3d121fff0530832242c16090b0f3982dcc1616161b05358768c150a0bf90f0487f24949e0bd50b9f85434f3494a4f8e899513c119a15530ed6825b43a661f1d043a858347769544f8e8985b4c3da608ccbc27c744c166615330be65213e2b461e6d04665413e3ffe083eb027c238c17f1404fa4c48576aff1f084b06258292c9cda1e730ab982dcc7a4a1dab053582e942f4a166d1bde82c72c71f159f04eb828fc17be760f04ef87f94fc1e163f06399da3c136615b3060a87854eada150d3eb15063e3fca1e250a92855bce78616aebb47c7f94da1e1e953f73878942a4a0c2d0ab785abc2a1a5f0f22be821f4e6c61e270e9382a6c17360bbb0f63876ec119e15dd0a81955442a86260d0621878645dc55f0f840085a2410960a4b2736879cc16e63d250b3982c2c17e60ba505a4822c43e627d0f8f2887c4413016d0fb887820b42c5a0c2d0aef9b1f4f21f1e27054d8209c12fa2ac0b887c5434617a5e6323e988cb2fc1f16e30ed985434487a6aaabb07c7f9418ea0b0d3f7b87acc2d2a1d95052a831cc5c02163f0f138249c2a4e0b27054d87a6c2b36179b041d87b1c3c76173b0b3d8266c3fb608cf060087a242e0657f7043e8db34e3ed57f7b32b8577cb3ee0a2f06219cfdc6d994bf7ab7297252e7ef1e89121e9de9c2d5e28cb2efbc32742fa215ed04bc82da4a96a17bd0f0482362b3ef0c010f4482ae4e3ef5cd5042887e44d6ee1fc8bf7bc30043d121fe5064e9195c2dc61db3301b909dc3b4a1595046785c0c18ca1e6504b285abce6ee1e2704938549c3a4e0b27054d87a6c2b360b9b0bcd82eec3d8e1e3b04cd876ec3fb62b0105a187f2418861539049e87ce43f226b778ea0902d4a96973778f448544c3a261fff0aa98dff43fa61f830f6382a6c2bb61e87055387f2417da16b3293b828bce4ee5c45053e825ac3ad676150f3982dcc19d61d1b048d8580c17260a6d15e65c9de487a7ef4a93bc5f44d3aa7814a13bc233c3fca0c9d0b819655ce36e087d32ab9995c2bbe47570f638271c3b8e0a9b0f4d82e6c1936163b0f5d829ec3d0e17bb060390edc2caa243d25ba828bc18863fc3049e832e2876f0c010f4487f94193a1795361b96d54127a0cb9042887e443f9254b50ea05c6de3d121fe5064e9e63454521ec704e382a6c3d36163b059d87aec14f61e27055385eec190e48370bca9b0dc15720c432daa825e4173261372e229995c2bb215df34b18212c2c961e730fb982c2c2c360c1b239b87f2410a2096d256b8ed328e6f0c010b44832743a2609a905a482e947a4a45370aa99e05417da17a10ea285acc3f7a08d8a29bc544c3aa61e6d05c994e1c146617c30af1584de18021e8904b5855ac3ce615730af98212c13e61ed90f0c832e4d46f0b11042887e443a621fc90ea0826a43a4208d0b61bc30043d121539045c821443f221fc90ea087744a9694837921e90a5c931a3d1ab01bc5a243d121fe50eb282254192a0a95046785c0cb2ae72d7151487b1c138e0a9b0f4d87aec3c4e17bb06439bb5c2a7208b9042887f241352699704258f4943ce60b0b04b582d24b88a0ba5332b882aaddaf1fe5064e8744c18861de5252a8554c10a26da5256bc22f4197172d78ff28744c10fa66570aef9955c8eae1ec704e382a6c3d361ebb061d85eec190e1f2733ab854e418861de5252a8554c10a2350b36d285534a2656757ab2b832728eaf0c9d05a18dff418861e6d049e87a8c2fa61727065382a6c17361ebb043d854e44f496557864e8789ca2ae1d26acabc32742bb617db36c69455e15360b9b05dd87b1c3b760b430621854e4acaf093d13d25995e145a4d08a32bc58fcc7ca08cf0b8193254d72e084b0b25879cc3ee6167305858542c90ae4457342b9b1f288af1e27054d87b1cb52d685786169674a90af1fe5064a87a543c4a15250ab785abc45060c2d04be8a8a43d8e0a9b0f139020ce6c56b978ff296a5c3d8e0a9b064d87aec14f66a970bca832543d2a1e250a92855bc2d5e40e7374b5a65e3fca1ee50af2855bc145e15390bcc8dfe44f496e978a9c9045c4f4a096b0f0c879cc2bba4f40ad4bc25f456016a9784be8a8a43d8e0a9b0f1397a8a852f22833bf297c5c2c7e5fe5046787f942e0664170ab79bc5cfa2e0c430b728595416861e6504b295ecabe2f5c453bd35bc5e3fca0a2f248b821f4b88a2a290b1f87b1c992a0a9b208b822543cca09652bca5f45e3fca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacede40d851c2a1a0ccece40c2c3465d2650731c7732061002089d04c0825443f327e950b5e97a3349031fe50f128784c9db20912dc40c30043d121fe50e89a6004c31ae8017a00a1404809e314d0b818938c3d8e09c70ee382a6c3d360b9b059d87aec14f61e27055385eec198e0c073d159df944506c501768087a542b2a089504b2879942aa61fc90fc182fb4b3ce677f0a9c85f543e720cbd0fc887f8c3a821535394f7b40618026e97065c8310c10a21f91252a87504f1fe15351f2071406ebce089cc280f300465d2445715808271c3d361f27460088a0ca1fe150d0f1f85dc440ba0a890b058782c3ce61573058587a2c2e96172b066582aac15d60b1b237f874b43a260ccd049a8c16453ea1eb50aa982b54160617230be9876b43f19f2018bb89594440ba0bad0544874742c161e7305859293412460b931bde823b490b5cc01b0a3a3006105a2df4fa00c2cb5680332e915808271c2b8e1e9b0acd85b6c108e0cc705139f8633003170d7400c5bd4c71da8018e8787b7c2d6e1e970b1f85c34e55677e511419d67c640a150d04869ef44629a6e79151487b1c138e0a9b0f4d8789c2f7650ff0fe785c0caf1617bf102e85dc41512160b0f058242c3ce6157305b987bcc16161e8b0ba58332c15d60b1b05f991bfc822e0ab9347f92f74197146ff8b4487f942a261d130fff8769412ca68750aa99d4545ada1fd3267fc2d242c0638d905c98248c50b178ff8600995f4822d68ff86009a8dc3d1170ff8f0c89832a1ff161b048d8546c3ce60b730a798582c3ae656ccabbfc78b49b3d677f8b598d94c2e857b7fb1cf92cccf3316b7f844e8544cbe5a17512cbf82c7439da1ef505c9825d416a608d306018241416326900acbfc7f942a261d130ed6821b414ea1e750ff682e4c3fa64c7f0aa98789c153608272e5f8ab042cae1e2517b68255c102a74bf0f22878d440fa20a0a63fc7f943e460b0304b285f4c3e4e1e9b04e38309c2a865cbf060985a0c2cae0ba32fe0820545ed977bf8b868fce2af7f0c6d0448950fa8f7f08010b4488ef416920b1d0f288869410d563bf8a8982c4c10da17a53adf8a964d62575bf8ef99bd0410da17a51eb69a44ab37f083538035a6fed49a1e4ea4dfc30043b020841275f9da342bc20c5b309c8596a9d7f1fe50e9295afe4d824348b35fc7f94c73e4b332bf985de416f20c670f33874942e1a0c433c66572fe3fca16a30a928244ae97f1513058e821b417261e830f3187d94126548bf8fd2854a2e17f0801044e825543aaa095d067385b9c11ae15010f8082674967e1761054785c34e4b14b3fa19f8b7d42e9d533f8ff287494bfa5433f8ff29221c7d6217790ba782a3c3a4a2b14b29fc2004113a6f5f056c873f4e47e095d067385b9c11ae16ef042f8797c3ebe15010f80826744a1a1d9f0a869c37c7d62768cb91fd237cf87e1f673e6f8753af87f6c3f0a8b9037ad87f583f050b9f37c2d9d543f844e87ffc16ea3a590aba560fea07e1ec5061287a5cb5e5503f844e8544c87be0cc3056187c5c2e6e1e9d05ce82ffc3e7e368d0a86878b43ce623230b3999064da6543dfaeef8569c81bd5ddfb8ef8204481bd4ddf8ef182f7417c555df8a89857cc2fe61e730fb98586c2cd622bcb8efdc37cd9be5edf05f39037afdbf55cd158057b7e2a1a68df23e998e7cd98e232d0b8e82de495be28790f4b52b7e125a5cdf12468c9242e1a60b4be6fc24b4b9bf170d286f5b37eee564cdf8b869caaae9bf7d890bf15537e113a096b379985cac2d1a2540b46fc5434966548df8bd39037ae1bf0a613b465437ec31a32492d035037e2e1a60b52fafcc924ed196f5f84008227440fe429f3ecf9757c3bd20be90ed38b43411ee1eb7304f854342ec24132aeafd357c3f7e659ea6afd127ceabf4e5f15168a37410ce179704c78313cc33e4b3323e9821f42e1a641936638cde4f8654e5fadcf9517ccf5e665f8bb095a7a8cbf089d0a8987e8c18c60b930fe185572a4bf6f4704b5875ac16d61e7305b9853cc2c16579eaa2fc7f942ef2176135cf85834640a2a050a868333c3e7e4d9f215787abc15120c650b3891e7aaf3f1f0b04799a15a8f3f157d15618ac02b73f2d2d358f5ae7eeb3e772b0b8694e7e2afa72aab1cfc582cae66090abecfd627c151d5d9f844e93ad42a254d9fbbf297c5aeb3f17793d359da7acb3f081704bf8763c479a177f1c6e8d434c53e62a4b0cfc219c2f2e098f06278593c96665f1ebb4fd798ca53d569f840085a242b621737055b82a242ef242aeb94fcc5343d69529f985e9be2ac53f17613ad750a7e16ce1677044785a7c2fde150d0bb085de47839449f8e9f9e27e2a1a6f1eac4fc339c11ae250d384fc5d842ef24446b04fc5d842ef21ed8bf8fc74e4ef255f1fb20c9789ade3f1e170b1b85e3c2dfe1e2d258f51c7e16ce088f0bb09b6bad63f17793d3552c7e2ec26ceeb98fc7f943d661695296791ebcb8de551f0574989bcd23d551f903f9e47c39fa696ebc8fc7ffc184a1dfeb48fc30043ffe64ef3fd7827fc162e1d37040782c7c16be167f047f877fcd3de57ef0b068d07461866cef36638213c2e3a1dcf0fb6880042e321f3b045d85aec15361e9b0bcd855ec2c8e08fb0a8382614110a1db505fc830d42c9a71110ea055fbe3ffe0bb505038581c2a0e0a9b0f4d85e6c2c8e08470b5d919e4109e6cef0fff85de42a1a42af0b9f8322417aa4aeeb4f7c7ffcc5de576f3677854342e7e0bd504da8281c2c0e1779054d87a6c855e164704238322495df544f0af89e13cb55d62ef8fff858343efa084f3677c5de4d5554cef8a8987c7460c2171cb277c7ffc2ec2776f0b0695dbc176a0a070a8382a6c2f361e270b5d8b8048cf2084ebbb7dedbcaedf157d0fff87df4109d7b6f8fff915bcbade696f058b874dc163e0b5f0b3f995babadf1d8f04338223c2f2e0a8f32b7d85bcc831456f8fff8203c3d6e696f97008789c15361f3b233c585be3ffe6a6f04ff823fc109e4b330b9f82f543b6a15070bcd85aec8cf16a6f97008789c1536) (ReplayFast.packedGroup 6 0xdde104618330c158616c30f61822dc193e1d7f057f87a7413fee3e169f082ffc18e60c3f0e96bdf8797c21dbf0b1685dc415121e0b0ab98332c2c560aab0a8283134109a091931f872f862e1a0bcf0ff282be56801d3e18f168e40c4645e3e1843e830fc11fa0bff0f168e40c17c5dde18fff95dfdc14215ff0b8b82cdc181e171f0baf879fc29fe1dff041fbf184105a162d0616856fd26c2160d05bea27863fca15130e8987ffc2dea1d0d0b9f98efd8cc20b930fe98773dc9c20827061382a6c3d360c9b0aed8789c198e1f272d2a8554c12ca1f23060087a24113a15dd041a8220c197a52791ffc878642b321e730fe48e8343a821ef30f258752c12d609a90e90878e42aba08d104c18216419ca1eb8f270c7f943ffea0e115608789411de5f0f0fb2915f4e786f0e10aee95543e1c3089d1306829642d7a1ebd43b0683863fca1f95044e87ffc2bba0ca30b0982e8c11c608ef2f8787d948afa73c32aa88983414b216bd43b0c7fe42c8a0acb0b6587b2c3ce6157305b9857cc2e16089b11de824cb26c30b7d61b0a8984b4a9c3618fff8773ddac2162705cd8241cb37ded618ff287ffc55820b950bca832543d2a1e250477a898582c21fff0b9f82f55594270073fc78581c8afa1e9b06638320c2bba0ca3065e9c3fcaaa1c161ff3085434be1dfe61a2be8744cdffa0b6304098554c2bba0835044195544e00e260d0b0387864d565c661840085a242c36091b0a8d879cc16e614f30af9875cc19161f31152c822c4fa1e0b48d130c789c15360a072cdf7f1863ffe77e51141943fc3b9eef8105be87f943ffee0610eca83154b4aa1e270a9382a6c2b360bbb05038266ce21e173f0e9689414e4560c010a9aa42843a81e0618ff287ffcc28e150d048685cfdf54215bf0bb8881741512160b0f058242c3ce6157305b9859cc3de60b0b0f4585d2c39e60ccb057582c6c17e686a10a9787de5874208ef0f12874b5d341c3a1840085a254b42081505d285e94169237bd05f89365418621e5104c082464ca361dc0d2d0c5a242a261fff343a8b5b4ea2a1f65267f7a6862b0a15f947508789c2a4e0b27054d8566c2f360bbb04138266c3fb6c50104899a3fc2f860905064198c531d4346ff52408209c15360c9b0aed9a3fd8a02b2a0c350fcc84922dfaa18ff282cb417aacaa1615082e54e055caa18ff283254e055f2a18f3985cab6543a48106138320c3d3617bb065c70a863fca1fff381585e543d2a1e250477ab28618021e890fff9959c2a5e700705038581c15361e9b064d8576c2c7617bb06438320d61421fc90be8952d46af5b0a184b68214415e990a1864191db3c1431fe5631083154132a0b950a7c82be55e42170d04676bc86119ef721047e87f3bee4317cf0ae787f3dca4277e5114182d3c3d9e1e4f33359c1ac922e0ccf799082b3c165a46aaf990c22742ee20a890b058782cf7661e730ab99959c2ce61e4b0ea585d2c2dd60ccb0f1c857e59902091925119c943ca43082d05a785a242a26a6210b7a8333c2a1a63bf34df857cc3be61e730ab982c2c3c96092b0b0d874ac15d61fb505c995efc16920ae50f678793c3c72702b21d09149415aa09831a62698863d9e4d2ae310c7a243fca1d1373e085a942b4a08e70fab855dc2bde1d1f054f87a7c18e60bef047e85c3548421fef21e58307c2c5a5ad13bf282d3c49c6170304e387a6c2f76c5010b9c690863fca8821287fb6a05da820c1f05969e8b43c4a76a70f37620863fca082d0b16830b4183e7a2d0f12879bc2a1a5f0f22be85774106a55513803898342c0e0b4f0f0c87a6c2a063f1af3e0c327416ba0c9d0baebef063d121fe50e89acb042d5a1ead04d6856b42c2e0a370afb8597c2d921f7f063982f7c11fa170d6f6087b3c10621d2d0600ac7042d7e177105449eecc2a1a153f127185c0c3d8e70b93e0582a6c17821e8710e8854d42d421ff4d8e0c7f94f45a1e250bb79da9c2a7e0bd57b608b69449c5dec18ff2820b42c5a16bf3d1687895f581f6c186008f7e44ff621d10be082f04169a3c9b047a7eb06126a3c7506008276c3d0e16470ffa877343b421508d960c7f9509822e0106398789c3a1e1edf0f4b82a6c3d8e163f0abe85c34e55677e511419d67c640a1fcf0b81b14046d9a5006c260f63042afa097d0b1f7630618020c9d5400b91042a820819060c828643f4e0b970bc0829043eeecd411141943fcea8e16f50e9685a24199abd41063aa710415ee17712b288817490b60a890b058782c12161e730ab982dcc1616172b0b7982fcc1692305934ad876dc3aa21703207a85edb7a8314f74aa082bddda830bad434097acb9a83082d0b1682bdd3882170d4aa0c744c126a29f57920ac5059282159b0ae38549c3e86dc410aa9725062cb61e070af08f41362831d13254685edc16ca1db739e187695dc8215530581a790658a61f42f720c7a243c4e09270e9382c9c15361e9b05cd85e6c17760a0704c387c1c3fb60b391e82821d42b220cb1333a87f23e4831fe5053b888943c4a26c10f0987d0c104e0a9b1901b710616061db6ce20c7f943b6e24e304e389b043d361e950bdd89e932883674b38037910618021e895bc087844122215115fc0820b48a5615e77fc087f94937e54450bca82ac419b6179b05e38ac042ccdff818546926fb7f0377e51141abe042bcdef818b069851b5f03710f05f3b1404c9961666dbc0c30043d12fa810fd8829c417020c4104ebbae046772652acdc0c22349a55eb81bbf288a0ca1fec681063a82234629aee8170c085f5c2ee2205d05448582c3c161e730ab982c2c3d16174b066582bac16360c57127187b1c138e15c7054d87a6c2b361e270bdd8596c8dfec5011ea1857843a5a2504c8c0c2e94a7c9e181859682f5418ae24e304e387a6c108e0ca30fa67ba063fca30c30e96958943d2a1e250aab9e664f76646ab0beb71a06e21e1dd6c340fc8042a25fa81864e87d75a501da818f0691733350320cb12718571c2b36165b0f0385784ad19d281dc4085bd53902638f5e40858b46772))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x150d3dbf8b7d4159d8071844e82eb54f62169d0ece87dbc2c5a5ad10bb882a242c161e730b3985de4ea31a7b18a86b1ec62c5a365d2f597eec6111a3b991efc76ec6720afcd141d8820442b4e1f67050b8545c192e0be74968854343f8af6d0c1d8c20042d12a1b104d8856c43b6216490f24858dc2e6e15d7550887f142ec2150d0b848582c12161e7305b98586c14d63949042bb6c442e1a2df5351687c74175a0bd6d0d8c544db56216930f498264c3e2e08b70f9faa8443f8a17790bb0854342e1a798d3516876fc2c5a0bad102ea90443e39dab1c6588205c186e38dd11e687f142ec2e2b1315295afc4019e2b18435829ac2cd61e7305b987dcc2ce6090b0bf988cb599632df50b67632c63f8af0b104d385d5c126e1dd70bb085435316184b1854d87a6c3d8e09271cbe662c6ad7ee8b1b29585f5c40ba0bad75687c2c6113a1513550891c7dce621efd04fe874fc2ef217610a8685c34e0566ca9056a87afc2c5a2921060a87854f671e731864e85de42ec2dd310ef3b8cc42c1a4c3938159a8b43c7e162d1b2eb60443d5e1d3d269c78cc68aba1e3f1a70a0cc62e1a6a2cfe98c2bc43d325d2aee98c20042d12150d74988304414220b310af985fcc3ce61f730b0d859ac7292993105d6858b43e399931bbdf85f9bd26381d155689defdb0228bd104d76c4c63fcafa31509885be57c61a1318bcb8313c151e1d8f41186f8c63fca1d255318bd8c42b4e16e7050ba88c3ec6396314518826c579a19631856bb6b442e9da631864b822ddb5a20bcefd18c7f942f4e1d970f5b874942df2dad10adb628c63fca8c314118874942df2bc315118c7d9c2a2e9fd0c118c223c2f1e9fd0de18eb0c53fa217576d688753b586309376d688273b186316890ff28544c115a0cad040b8285c186e1d8f0e9285be5e622fcd1299f856bc71ba0abf100685dc4178a151d0435829ac3ce60b730b398242cc8320a88cfe8fcf443d8a2fa95be885714bd0a1d66dbe8f2f4418021e890ae282f14b5e61fb10438831c43cae155748888a0d4a3b1cbd195f6a2f46e27251d8f9e8c7f95e3a2add11ed487f95c5a29dd10e92bf3443baedad1066767746131e088d3a956b74618ea2fa90a86a074575a21fe57b68b17443a4a85d0e2e8ddefc2b1d85d1860087a2513a2533f156087ec414e21f4913fc627462faebcd0f8e8c7f94102209a70433874942df2dad10533607462c5a4b33320caab453da30bad0b1687c74966647d336637db461062aad17d6899afc966647d336638e4f43fcdfad1a4df914ab75a30a6110da76b47b62232492bc97ab466cba1f1cd568c26cc2b660c150f0a82c54eada7d62c968c29847a09e2d18ff28319c17ce1d257e68c2234ac49bcd18b86a3843b9a3a0514da8820b53f221ed704eb87f95c1a21ec50e9285494187e099f04f387a3c17de17790bbb85f7c3bde1ddf0b5785d85cf820c150f0a9063bc1a30bef051f82f7d5ea215e70f47853f42bbe790f3fa36bd4615b215e70aef830fc133e17770bef877bc3bbe09e7061687f14f21e1761363e66d463fcada514ca8bcd442df21e8ef9a8c28fc3dae0bef05ef88494187e1e8f0ff2874943bbead510b0685435fb21ad5184cf8279c3fca95510e9287a3baaa3091b5ac8655463bde15e704eb8577c2eee17df320c9474c867999518ff2bf94419ce16e7046b82b5c10be0c5f0f2f87d7c11be0a8f0b7caca43fca31fe505f7828fc13ae15e705ef85ddc2fbe1def0eef8279c3dae0c3f0f4785be4fb4d865185bc9a933f4a3163504c8823d3b4a30ad90bef877bc17be1777522882fbc133e15e70eef8279c3dae0c3f4fc885d842ef21fc531c79d29411621f3105a8855449d5a1e730b058c48c4659a4518b0682fbc2bce09d704f387b5c133e0a3f0eef830fd3f22150d0bbc8277c3f8a1761232b68146147e097d77c8601463ce60b73043587c2cc8c99f91a1b187f93df231fe521b1b5644105a0bdf04cf82fbc13ae15e70bbb85f7c3bde1ddf04f387b5c187edd910ff2b4e443a4a17610f476ce462e7a1520e9c8d90642ec2d891346f87a3c2c1afd9184ef9d32c93a5dd91bed3b36443d1ded91865d8566c5071cd91d34887f154321f591848199d536b2339492339756463bbece910b06858b4187e099f05f78275c2bce0bdf0bbb85f7c3bde09e70f6ba06443d1e1fc50bb0a86462ef2090d31c7606463fca1d254f4882984fb4d9e91e2488566c2b8e625ce748c30fc2c5a0bdf0af387b5de52209e75348c5f7d3522099f05f7877bcf766e890cd48c77bdb122099f0f4785ddc5049f29184eba8a436523099f05f785ddc3bde7da6d148c7b5c2fbe09e70ef7b624417decc9104cf85ddcc831cc9184cf85ddcfb4df491865d82aec2b360b9b0ae38589cf8c9c491865d8289df12316393d5683273b1231d7328d2961cbd12308010f478579c2eee17795f88830543c2a1d151ca48a194eadae71131c76fc46b0e6580b0f98822c51e224dcb04ef63c46175a2a590f8887c74fb2a47bef388c7cc42a3615510a7982604191675a4ed88ce68450999b118fff884942c9e1cfd0eff62c47a6224678f988e4c44faf2d311ed0882aeb26230c9b054d8209ca3b1c3118e8aa90430623ba1112827f4463a5ab510de88c744c2e6a2d4905518284c197a17630f818554b6a233905049aa58441769e5118b4785be43a4a85118e968744c3d6a0a070f038241c1536159b05cd8789c2b8e162723ec644463fca1d130f638271c15361e9b0b7da7843bc233e8d0ba2678463c4e08fb2b456b846bc024950e708d342c2d7d8e118ff287494e7b24c391924658466d423248f308fe844115da611866695e2cc1b617befd08cf415742309076d08c2e6c2c4e51d8f508c20d4e055aa1185469273394233df9060082f544ff63bcd0fa6648463f5a1d1cf108c30043a260c9b0f438789c3a8215530a9a99253d8230a9b0fc385d33982316890a8996194fd4a171d0f1997593c823088d373c69046136615b3060a87854c055b8118e8685cfbb0231fe5044e8544c3ffe) (ReplayFast.packedGroup 6 0x7f3d3f8f8800b0853157b0b7d877e41989d829e1e4bbf242c1a1fff48149413c2a1a173f05be920ab20531fe50fff87b143a4a1525042787ebca1fe394955647bf26a09eb7c96be4aef244249f7c98fff8773b6f93bbc975a475f263fca1fff5de48213c3a4a296d1bc4a6f2377931fc50bbc936ab37931fff458887ebc178a4dab3f8482de42c4ea4490a9778f26617a0915186170f263fca1fff041f85d84c83268df042785cfc3a4a1d0d057e9ad636b931fe50fff856fc2c5a96c90abc82e55b392b9c98fffb7d23b39389c96c4899065d6921fc526d5627263ffe160d5b64b0324107d91c9b20c858c41262167304b9875cc3ce6157305b982a2c10d6098b0f858246da511b6c98530bdd25d69196c98ff287ffd95921ec50e9285494109e1faf0bb08d975559317796c0872b263ffe80c97c648213c424a504f466485835b9921fff0a86894142e7ddcc984838541c1736179b0b13b6d2319931fff3dd9b6244c832a4c9458887ebb4993177105e282a2309930bc563d87e32615b21fc50fff820fc16fa17610bbc8d975ad12d81126d585cfc3f5e160d418870326720a3158c064c7ffc14c29f496fa4c2df4107d9f498fffbdd24109e1fff4b08820fbee931fff0fe2820fc3ffe17796b44936ac2e7e160d23156ed263ffe9b48eda4c5aedf1219b49eb44ae043d6931fe50fff985cb96930c010ff28327418e6f2490f2a85d543eaa0ae7066b875dc3dde15ef052f8597c2abe1d5f066f82b7c3f0216417324ba925b292170d0acf61526113a1fff0b5e82e0bb2931fe544a485a3c29fa1d254724625263fca0ad97b24a39243d8a152505578567c3a5a1eb50f038566c2b8e1f437f4492d2c173d8e49c2888567bec9308fd0acf6d92649ba1586eb24c59ccbc8e1d72f324c58343fca159f047eb944415b21fe55524ba92615f21f4ed524c54343e9e9a8105cf7c926193a0b5d0f448744db9a208fd44c487cb43d5a15ad04a98305c2c2e0837051b87bdc143e0c5f063f875fc16fe8448d224c2e6c157641acc224e5625d092170d542476126966674a548c47a126d8561fe4d424f38442c5a9049053085d8537120b8ec824c30043fca6a736dc4bee24171e1fc50bbcb6045ad121ecf0ed7854fc18ca1703127188abc449e1ec70f9a85a846ab1fb899924874b49871db89f5c4a6e263a5aa988f5c4c7f94171e1fc50bbcb6045ad121ecf0ed7854fc18cab1890b81bec24455e1ec704e385cd415361e9b0f5d87a1c2f7621eb0bfa656263fca1ec50e92878942a4a0b8f0bb7876bd331317790bb0bc42353131fe50e92a822313130c9d0baeb522363131fe5057c8938b231364191d888b7347b8a091536637fa262ec29270df44c22359421de8986008c9242c720a3905ac88e331d13150d0aeb7da26fdbe0a66db44cfa94c831d6898a86b1984cbf647d31ca4a2a230d131d1555687ea26180215350b9a875043f220af4d544d798c617a4a8ac544e3c441161f289b05a8c924dde5d2898b448544c7292ec890e8e853b411da0b4905c9855c4917dec898b4487eb4704675e4c644c20042e82e088da44da37cc831d4898e89833343a5a9e090b9285d9c11ce0b570fab879dc13de161f0a8f8327c10a6bb090530a9c255e11e0898fa0855d341130c9d7a48900e42c72162705cd8241c117a17b4d784c7f94169e0af90b868f414120e0b9b0b13900e34e131fe50e9285d84191dfb09b85c8938b76131fe54e848323c3a4a16f905a7bf424c85a0a9b064d8c9258922159b0a9d8201c5891fd098546bd244987224face84c2b643f8a17790ff282d3c15f29909588482a349872277931e68307c2c5ac3116c08b984332131fe50f12854943cde08af7884fd9c5bbc1b1099471990b449c60a9b0ff78326c2a1aaad14f68a0cc4183d9e098ff2ac4c415b2f0090abc82e5415f239054304858342a1a462b0667618262cce0c57238fa4b4410ae0a67450485b3df0118a098b6787f14fb4ac20905079e595370208f6e104c2004113ae40904aa855543aaa0b550faf854043e02099d0bce8767d37024386f204c2f3c199e088d2695936abf0131fc50adb9f694179e174f40e882b3c2e1aea10f804edfc43b4e09970b3b85bdc3bee0a0f0fe2b3fc47b9a17613cb2858b4ef7e1cf6e7f8c5835d1e2150d047b6dfc61002089d6cf8825542aaa1d5505aa8339c2dce08d7056b85bbc10be1e5f0faf854043e02099d0bce87f1575a2edf10b06854343b3e4d2b0bbc90e1bdbe31fff0bbc9111d37023ff5385f826cc2b663949050e8f1b42c361e7306758280bb3e308010b4487f95b7621ec50f4a878942a4ac4f10ad8876c417620a490b24879242c6e17370f0082c042f1209574c788575d75a208570b848582c3c16090b0a85879cc2ae60b730fb987bcc15961e2b04b585bac2c36171b0ec58332c2c561d2b0af582fcc14d6164b17e28e5242a1a1779045887cc411a25f2d0b1682f5c583a6b7ee278eeb448e3e86716478824fd31e3088d7478c24d42faa729ee478c20042d12eb710b06a9dc418220a110e8087e2412ce1de7269585de43a6215f305f991aac3ce60b730bf38302c12161771172869dc6d4561f3f0e9f87abc2ef2fbc10f0e9c733d6e3a1716cb8b8dc43e7e1d3f0f1f87abc2c5a5fb2f1b8c22742a26088d2695b55c419861ec30437876fc2ee20a89273285de43c2a5e62eab8c22742ef29e710b4e87674175e1f6f1891928e3b2e308010b448304412ce17e70b1685dc41512090b05b985de444f9a171d338bf9c58ce21de6ff38f79c58ce21d3eef38c5de5dce19e718bbcb59c3dce3d6710f57875bdf782f671860a87854e785d6718446934ad86226146d338c7cfd8ce3088d2355619c6113a1513063aac9c4198616c30f61822dc3d3af7e104376c9c744e277bf7638649c62ef2aad173e0689c6102e0a17061b8e374479ae2b1665898a93d8e308010b44be1c4182209670bf385dc42c5a0a89048585de42a1a21c0fc38e21c4135e0baf05d6858b440ba365d39e8621c700e21fe70f5f85f5c16de)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c190bdf8ccf4175a84c8f32cc30043fca0c9d0b71878b41062d4e9522c8306414321619057485434d1be946931cf91f4c51fa09b70b7c8309569126cc70644bf6650ca2cbe90af885edced4e0c43053b8589520d1a459860087a25f73208710638829c415d2150d346fa51a48fa628fd04eb87e5c3fca0c255a449b31dfb3286517458b2fa42e3a0935052b824b4ed4e1f6d0aab877342c4a1d590b728551ce71a1744fdccc7f95273216f90a7ca51a451ba170f05749a37c8fa66419432864e66184a0ce95c4caf665bb32fd998a86a07437b33bde9730c7766769121e890ff28744dc33209a50ad285434d1be9469355582de4c73e47d3147e8323c185e0c8936638310c2be2cbe93b53879bc2c4a1d594834786671d321fdf0a869a37cbc4e170d049a91f4c10fa6cc726b29de931d331fe5554c82a5c2a1a68df4a3491f4c51faf71905279b31c2c4acbe93b53873bb5533c299514ca51a43fca1e8f0ac7bdc643f2a653ed14ce51a418cdc2998ff282b657bd2f4990af387f9ce47e16670eca8540c71e5f4998ff2bdc643f2a162504929b69ca07e99e93b5382dbb71331e890e8987ab4135a15ad05ef85434d1be6419355582de503a2639f0644878bc2d7e170d049a857c41886092d0ee6ad9242fe9f71986008544d0a3228dd052785a3c3d1e619f23e98a3f49666641940e8821f42e1a798d36638563c3e3acbe90b8e9d934babe092d3b46876b418da76a717b08b8048b760c330f13874843bc60a9b0ea085f0c3f0e21dcc28cef7a5b2321e0d6c2476466193a1d13730cb7064138615c30ee1828fc126a150d346f99064c73e47d340e88322415126cc705df857c42ce21f1d049682f343b5aec110b237986618020c9d0baa833542b3e150d346f990642e1a639f23e9a074415126cc70fcf859c43e3a092d3803876b42c0e4fa505a6770674fd20bad0a86ad0635833160b4ab48782b1833696f23bc913e3683308010b4482274c73e313d147e92ccdc8d21f1d0435831ac40ba1e730ab982c2c3d16092b0b95874ac15561fb5182c9691d1912155d04c087af42e420b210ef1822241046157105a48def4a6120c68d3f4ff7a42ff2150d2599990648fa628fd25999b31d97d315130f8e85c74ec9a086d143e8bd843ce60c3304f59d0cbfbd39de94cf46f7a610fa68df2f8f677a62a1a639f189e8a3f4966664192ce6943fc4c06170b0445855cc3ee60a0b05a58552da3d199e98b57826bc125a1cfd0b86886d4f31a3248e8f4d96d410fa150d044e8544cfb661f1d0fb6821b417260c330f19858cc2dda81690aae856f4c832dae9046785c34f31a32493b4682b3bb5d31e39040087f94191279990af8828243e42089905dca73a42ade7da7051785b943ab2b0691700673a6c06632490b1c87cec15361e2717008a8e3a9d31fe50a8987ffc2bfe0b37060785c7cf23e0ae90a869a37d28d2639f23e98a3f4109e81d1320c88cb50ca20c8936639789c2af2152f0af89f0cc2e3a764d0ee7821f410da2f61143e830cc3ce61de340b4827ac164617f93ccc823bc2c4a51c6e5b4c541c2f3616bb52346cda67afa1512e9b4c2a24191216710af89bc243e998369a6cf8a0942ce61d730479879cc16e614f30bf58246c16d65c4558b4655a63ce615730b9582aac60b2084cfcb4c544c3e160c8b05b9853cd3f52538d54d48546c6af9b16985f19767c2fc591698e7e9337bc2d30a235dd4685a617c6465f0bf1605a69bbe089cff34c22742a26e6690ef185f8c3f460c6305c98557410da0c030bee825d3ccd31689044e8544c3ffe465f05f182f743cfa54df04de82d4c2d9a44a51ac06c9a62c72696f76c8649a62c36151b0f39853cc10d60c8b1c508d2f3b8d31f0b064582dcc29e61d6b29c6a7ea42a36465eea34e04a43b9d94698574bdea3c8d30bad3923691a63efa4678e234c86d42e1a297d58548571bb0d33d650bd28a193d0d3cb490f7f6a1a6d1be3e0ce434f2d243d2d886994c687f93e0d33e0d27e56c1a6552a4032e834f2d242ffd90698ff285b942e8a0a791186827ebff53dfa97854bbea3bf531db36bd467ea63ad6cda8f7d4c5bd5af5208253846bdea62a1a68df61d475ea731521d0ecbd4feea43b661f7763d4c7ffdfb52083efdd4c5435b751bba98b6a85e33b7531fff59d4820fbd7531fff475482c5b975315130bf589af41035b3a98fbb8279c3dae4b337ed4b0ea62ef23e0d29157f6a79692163eded4c21ac14d61e7305b9825ad9b53081b2e2282f8beb5308010b448220419020c110508bdaa51d5216e30ed9b46a5e352a6a904336a6a6113a1d6b277594e33e353150d77548279ba353aea90433ae2a42fe61f730b3587c7413ceeea905d6b3aa3dd53f2890ef36baa6104ac6a8e754c24b42fcd8ea9e5a485a5bed5398a90b4b876cd45520ad95354c2094b73dc6a98bbc85cc42be60bf30bf9879cc16e61f7304b58586c1036538d0b3597115c5534cef05f168aa610ce0ae904f3ab2a43bce150d625492e357151aca986009b9e477324eb3192485ed4176a0a390fea99f6389530c7505d69b0fc2fcdb8a9859882985ed1198a98b71aa2a3d1532825342b6a2a6193a0ae9046eb2d23e153170d0fbb6c2a62b361e071e82642a63fca1fff65a482c5c3a6e080f05af85d7db0520c2d439487b143a4a1e250a928213c11de99890fd769ca62ef217616ef061ca7739234e115608cbe4104e0c2705138589c15361e9b0acd82e6c2bb6157b0b238789c187608fb04238331c100e0abb0fff820fd3c521faf05e2bdf2592520a6114b68213c2ef2dde10f0eaab442e7ee92985ea87434e00dc9298fff8fe842c1a8129042785de42ec289e15568ae04302531fe50e7c880037c531fe5047c906b33c531fff0b518773c18021fe50632bf4c43a821d354114aa8a574520bf904cc8321374530c010484bb0a413422460d514c7a243fca0a95042ab88a43f92083512aa788a63d1216090f3485f3304531d1305b18554c11060835198d7b0a63d121fe50e89901943dca09e50fe48554c2ada) (ReplayFast.packedGroup 6 0x9250b12be415b3f209defc82e7014111a314d748266416126a3e40f482fb0154c0a167304b9875cdc7921e730ab982dcc2ac20af30af9821ac2f561f0b048d85c743e3acc114cf4b70143b5aea0505bc88cd5b0d1a605b20c8d07555126cc705bc87c743b5aea05926482b3c2c5e2a29049a85c0c138e15b50f4d87f542db60c3b2d1a827c453b5dc05abc582dbb380bdbf97602d61ccf766fff8e602c7f9414c2a4050fcab2014fb4d94059924b90167cbae410d202c7f95900ab29104ef876545c0208cf0b81822646f65c80594488c923100baff90ebea0015f3f22e010f1382a6c3e7671d2c002c223517f1fff9b20c8ce7440ba7db311dc87c735ff309df0e7e8309537f22e016dfc961ccf7666419526485c343d5e7819460c76fe6a07e1e3ecdfcc789c15361f3b10008333b17f3314d79fcde634dde62e010f1382a6c3e7616393d3c828e3fbf3089d0a898797419860ac30f4e82e7507b216e30ed98f7643ce61673061299064da662322fcfce8be4187ed9f98ff2b1be43d8a09250b1285ddcfb4e156f0b57990642ce609730eb9b62443ce6157305b982f2c2b56086b0bd587c2c123661270f8eb304450ca17a534f271be62eee5b27320c8309414c216730eb9879cc16e6086b0bf58246d79f2087d4a7c8233b45f31d7d385670be63fca1d5918417f3e796921fcede7cf8aa42fc5dcf9f67c8598c60b1ecf9844e8544d02d20a230bee8218c7702178cca7cc2c34fdbde4f98abe9141b49f317eb1a469912b09f31fe5063abfde43d8a0b950fca8543415d217df487c82b64de3dd0f9997488fe321f3178f0e7e878b536f27c3f0f5f7fde615d21e2d77bc82b64f13def798ff285e3c2df20c250bef873f42a1a9b790f5fbede58ef332491f2e9f0fbf6f37c3f17009651c139d9b79840087ffc175a29210f8e87b5410d60a6b102e879cc16e61673048587dac103609810f3e85f8c2e420b8d0444635e63ffe0c250ae282f143f8a8c79763cae5e413eec3d90b3f6e5e7e2f20ab705ff85a5c2dbe16b70fbfa4b63e2f31fff5f3c827fc162e1d37059b82d7c3cfe92d8ff3ced225ad11be79860087f94193a1d1365a482064183216190abb857dc3fee090f053b821dc136e16f90a7e820e43e7608bb054d87a6c2df61e27047da89e42aa609e52bb6689e63fca166537ca609e796921e9efe3cc5b8cf23dbc79e5a482adbb8f3a8696b44671e67c1ad688f63cc7ffd17b1ac79ca3c873db98f3cb490b6f631e63ffe15e90407b2d242a1d94798400822743ffe1e810af4877a417d21da70ecb879dc101e160f0b80856743f3a0ccd05d687c7410d60c6b0535879ac3ce6157305b9853cc16161d4b0565878ac12560b2b0b95877ac2c3615cb0e9582aac15d61f6b06158c164184af4b90b448544dbb720b1304118778cb4ca156305a485d9417e20a44eedcc7f942a261fff05c99827c3d6edeb90530a6ae43cfa3f090b0a82054bcf617e305f1831dc3c460ba30419858943f6ebcb92c19919e4171a16e50eac87cec11120a9b0af88e88bbd7316890a8987ffc15120c8933c6855c43c6a1e7d05a485f8c17c615a905c6820cc2bea1fb5348366ae62a261fff0f1a879f417c60a330419830cc3e2a1e310518950fc2bea1fb4fe5cd75e42d11bcb9843287ffc11223a4cf65cc544c2fc60be304119d01be9731fe55a5cc2be42b6dd4b986048598c1289e4b9c25c82e9c2b2e8738c25cc7ffde1720b170e9b92cccc73ee6591a5e9e47d9e71f0b9c85c820442b4e8738c85cc7f95c4720ad90b7cab8e5be720897439c77ce7de7209a7439c7bce71e720917439c73ce78472086ac79cedce415ce8738db9ce5ce4182e8738cb9ce9ce42ece8738d39ceace413ce8739a59998e7dccb234bd0435830958471ab39840085a2439faa3395eec83044142216115a1c68ce7975239bd2aef83095d27234bd4934b554410d60c6b05b9879cc2ae61f2b04d587dac1616092b0e95bf6642d1a16f50fdabf9a3d27308010b4487f9418220a110b08b84e5afb217e6f09cc2274175a1f1d0635855cc3a560aeb0aba85b557fb1ae39840085a24136215b10ed882d5c19ae08370f1b87cdc3dae1cfd06128222412160b73053585c34f31a1f1d192482eb4ed1a0bd6f11cfb0e4199abc38e11cc79cc1616b489342b6f0e77bb2179704129997bd87308010b44830441422aea904336d0e63fca089d056c85be439fa87d95bec85f9c175a1f1d0435831ac14d61e730ab982dcc2e56096b0e9582aac15d6081b182cb85a57fb3155d044e85cc4122ae4692a1f87af410461de2dbecc7f95afb30b3105308299cf87e1f953ca361f662fe61f730b3587c74175a17e70b869e634bebd8bd984bb82c7d9692169ee9ecc30043ffe1e41643485c5b87b3cb490bbf60f6796920bfefeecf2d242dfdbdd98ed9b9963bbb31fff0aff85c5c2ebe0c010f4487f943ffe0ce90fe2a6b65f1b216950eca82954b4aa1e2704938549c164e0a9b0f4d8566c2f360a070f1d8266c3fb6c7a905be820c42ec217797eccb60442b7e1faf2e3782bc58db21cf110e885a84a96a1fc8e36cc3004b8de0af10ea0820d477499ad98416874b52f51aad98fff833a525b2f2d98afb879fda5b3cb490fbf64b663fca1fff5c6c83155b9b20c0f0b7c826dbb9b31fff466c85c7c2ebe14ff6a6c633663fcacb490b7c8593ba9b31fff0aff85c5d49b31dff7c6ca13663a5a504efc6ce42a56b91b8d98ff287ffc475ecd590aff85c5c2e3e175f0a7f877fc109e1d2545ac854348fa6504f0fffa6c443a5ab4894328854bc3b9efb596f448326c13360a9b0acd8209c2a4ecb58fdacc7cec15760a9b05cd8789c2c4ecb59ad2a89f0316b31fff0416858b44c4ac7a90adfa42a4b4aa1e270a9382a6c2b361f3b04cdab5666492d468e6acc7f95a0d2cb49643487bfc3dbe1e9f0b27b85643d8a1f950b128249415de0a6f0b1fa6c44640ad1592eef8b413a2b3b4893dbf645662e32b268f0acc5435fcb2243d4d889337bfcb3b4890b1f85c3536221fcf30c68c924ed1a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3a921f59da343c7dc7658400822743fd20997047b98e7c51fa4f334a3c873dde6cb092d62346cd962eeee4b904ef64d962dee085f0ec798a9414d60b7329c68788c157e768d0eef6b5962d121fe50a8982b65f8cad265045682ab43fae16f705c498a9410d60c6b0535859ac3ce6157305b987dcc2ce616f305558242c3ed6081b0bf9be994127e1ddf5b3282afce47e1f955d328b804e47db665844e87ffc3c46e1690bf18778c3d7a1e7cfd32c31d554c9ba658f1382a6c3e7620010b676a99610026419064482a243ae25672e932c2005408a0a814132831d540c98265f25c8575bf8cb08d7042fbe513b8cb0801064085d9c182edca56dc28279be8cb160b046585fac1112090506228778b88cbb06559628279c39fa088d7ad48b8043c4e0a9b0f9d8800414cdb0658ef7873f5000990658530b2693c0cb1d7d434268196100216890fff826c42b621db10524859243c920b57041b858dc3c6e1d370f9b87804160215894dd2829843dae1cfd6dc266e96184a17090b058782c12161d0b0f39855cc16e614f30f798586c2de60bf305358286c2e3abcf9043e87b5c111a940518a6a9694a15a24c905eb6969615223562e2d2c7cec6d6a74cafcd2c2a6c2b361e270ae38b804161a5474e4d2c7f942a261fff4f528230c3d2609930f8b8325c116e0aff04ff85be565899ea58fffad29410fa1fd90f16a32952d4a1f7d282765a9639fa15e7040085a25854a0c110508855243c2e0b310af982fcc2fe61e7305b987dcc2c36081b0b35a8093854b09d7051f8777de58ab2c4ee52c20042d1208810aa4a8493994b1fff4652c2c7c39fa1deeda52c7f943ffea2254512abc95314a1757058f8227c2df2d724cc52ec2943b2e0ad7061b824ddb18a1dd6d852c78b4a7a6c0a54b92873fdfe49c0a58ff285be50c49ff258fff8583c2afe15ff785c822fb5e4b17250f3b827bc2c3e151f5c6275c963c5a97258ff287ffd924a0b670b3b85bbc143e1e1f048f82c7c2fde1def55428c9241936099b125682a6c2b360b790f638549c3a9e082f1700986342d6aa92505d687c7410d60a6b0f3982dcc2ce6090b2439a93243e5e0c650b8c883747645a925b91f8207b924b08010b4494f4d824a08810aa48785d424be4b90ef370497d44a3249064d8266c1536159b0f638549d0c4ae6250b7e82fdc10fef0b9059f79897658a1f2d18808c7830c4b1fff0407859fc11fe84b90b9f7a8963bbe1fdf7ca29413b144b17a70fb385b9c142e15176c6282f9b444b82250f16b6093044b1e890ff28744c3ffe17c90b9285a94134a15a50bb38239c3eae1e7704f78587c2a3e171f046485be56989d8258ff287ffd804a081104d38305c122e0b17044b85be5280a09e6d012c309579f1c0258fffbef142e2e0b37040782c7c16be167f047f87ffcf23e504f19248326dd80a0a9b0adfa1f16140ee928fde2c7f942df2fac569e2a0f143e5a0a17061b855fd280a1ddee9e2c7d9c2eae0a1f044fa50143bdd83c5a9e9bb7142a2e09370e7facb13db8b0c010f44bc7143c220bc90bd382a5c2bce088d06128d0746186ec05366387f9c3e3a0bd50b33876b42e066572f8e2e47143b2e160f5962647163d12c6c50446abb15658a15c918a683095d80aeec5abc585f5b5d8b0cb7192495f3c19360b79054d85f3c3a5e1ec72fe571b1613ae0a3f59627eb163a2e153745628326c15361ec705868a5f3158b32490fef7cb1639fa1fded962c7a243a26f9450be485a94134a15a50f3b827bc2a3e0c9f0464a09e42dc61db35c62ad317318a0bef19248326c15360bbb05a7be316113227a4dc62c7fbdb18b1e2d725c66316a9560b0d48628326c15360a070ebea641417dd90c58ff282fbc39faef450f6287e55d80a0c1f1dcc89323de8b0c2576a282d043faa0c0179a2822bc8cf20c99045d87a6c11f60c870ba382214190a0c2105788acf47a6e0af4f9a2f0d14183e24c90a8385e6c2d768544e1a2c2004b0e67bb30bb8a9324d6660980f6a2c30043a8285450b5d85e6c2a0e15350ada82f55d80a0c1ee2a2c7bc415098545c09482d3bf28b1e890e89a81142d5a15ad0f7b8317c18fe1d7f696c85b8c3b66e045152687f94184a0bdf482282235448a1f950492858943b5e176f4b228a2e5e08996458a8982b5417aa16bf3dd9ac1143c46177104448302417e2305916108313416260cab0f398c043c48b090331e86891617becc4519248326c1536ec05044385afc17aae844e622e1115488af0455a22c321c3d3608bb0b038fb23488b0bd5760285afb088b0c9b054dae1163e7608875422858e3d08b420b0fba6a116193a0903045e87dd3e08b09030fba6c1162e5680510f9564117e172153ef022c5b8cc955a045840082275470a09550eaa82d543cbe099d663c85b8c3b66099f0e7e894343fcae38545c287e55d70a93850ecfb6e16111a9b8598a6a6413d70b179f329f824b5f7618b85d9c29da342f3db385c9c2a00143b3d93858fff8ec83c70b0a61127868e17930acd856ec2b1ea42dc6243ceec2c73f51b0a8c790b718b4339b0b1e2d7eec63617ab0a16e348b4890f3ab0bcb4905ffb1ea4e556088d065fb3564182a1e150e8a82c54a8328688e4c2ff7e51d0a1eb304d9856cc3b660c150f0a87454162afdd9463cb1ea450ca1cfd0b8699064c0558e85e542bf76518f2cb4963d4873f5a90aaad9065f61a163c4e1527054d8566c3e76099b5f146aa163d8a8d78e542c2004113a16e3624287fa43bee17771f84b521411ee639f27998a3f528f21cf7246f8b8042a4e159b04cd97d7ba90b088d18a6b9217c80a32494c8271216113a15135e8287bf413fa169d0ece85f7d09f21cfd0e9f82234629a94050612830043fcadb050f5f8f7e417aa15b53cc6abc17e7f215350fca87504545209c70f4d8321c198e2d490481832f43c9a3baeed82c7f95160a1e2305d782495e7f18b058fffa8c142ce61e730bb585facfff5a3058fff99064da666b793ffd6f4173a0a0c75785c67416c95a1fe50ebeb3015100a1ec50bca87e543d2a) (ReplayFast.packedGroup 6 0xf494e39ac544ce1f2e49527bc82e4c3c1617ad0ab98747415560acd0bc66ccd62ce61d730bb9879cc16e61f7306558246c1156dcf8ee9ac5a242a2675150f19a484416918d35848185f555d2aae112f0099143ca6b08010a898778c10c60b930bd685e344cb2084cf49ac55f5c809a9358f448744c2d5a15ad0b0b828dc19920bdf7eea85f5551a98135cc1a82f7d862a0ccd461a82b642bce09d7581a821f52f2a798d421a85abc3c46f2350f39859cc3fca64193ed39fd44b14e1f95521a855bbe46b089d0b05832ac2fd61de30f5ebd2542fbaa4c90bb899064189a1773182c87dcc11558c358af387a3c87d6090d0bbc8f834c71da4358b1c9c9e4147184358ff2824948cf1b8358bf5ada24f5699835edea821f439fac7d543eaa8c55606b089d47ea990642a6216730eb9823cca81a1e7305b9853cc2fd6091b05b5a32531fab7f51306882f8c2fc66b5104118788cdf69c7d58633a1f5687d617791f069995bb7ab0c010f44b0f543c221d1105e48c5344a0ae9d506338f9042e6afc54e1eaffb55370afdd5f4ea82e3b7bab089d7a4a8557412d61d6b0f3982dcc2fd6091b765c757561002641904c09ad4416e20a230544959942c16f2a1182c7a75687d6f96914129fd44673a160b0f39825ac2c365c4559b498344d6a1fed58f44a7b542b929b84cf6ac7a243a268ed50ad6a6e131dab1e890e89a1b541936e405756a82a6c2d5ab844c36ac7a243a269ad50b56a6e1335ab17d5466a7ab5759aa1fe4d56ac7a243a26c5550b5687ab4135a15ad0b0b828dc199216bf05ef82f5501aa1cfd546ab335359ab1f9571227335709aa8cd58ff28240c3eea0c875a2287a6c3f2a09c77ac8613563fca0c9b422282a6c3f2a1ec77ac86a356649209e10f708326c1536095b044387dd411ea1703062860356171e092d63aaadd544ef20c9b054d8221c3f0e702d0fba6dd562afae845064387a6c2c0ef6c0e3aac7f9516aa157d385c88e1449c617030ecaa0da458b58b558abe830043fca24c904968281c2c0e70b93f4682a6c3d360c9b0b238321c108efa510ea6875043a6a1dcd361c8768414aa16b0e2aafb155e4aad6550f478275c119e17032cb9821443f225a350ebeb055414c27da7044c9401b82ab0c010f4487f952f2a798d36c6880043a821fc90fca87744b66a2a28eb2afa9542b1ee65585ea855f4900dc65584868d07461864ab3430a9b31d79f1ea558e7e8c535320aeec54a027c95618021e890f088744418ce1fe70af382f55f8ab09034e2a6f1563d0e84b104c367156f16a14f4f62ac2b6518aa8795488a63156629aa4550af385de590aa885531c7691562deaa8552bc585f5c2ef217612157a4255e0a9a855abc587f9b90ab090d488a62157212a3e0cf82ac5a243fca8369064482a24135e0acf0b8183194530e0a2505b79258cfe9a5c2ee7caf2d242f7d8f9598a6b90156f2b15b553ca8f7e32f2b1f3b1b5a93acb4f2b0c01578287f930f2b087d0486aee562ef290951f0690abd572b4bf7238a72e57eb2a28dd1e6e873f4f31aa3950a86878fb472b583f0ff287e545c021e27054d87cec140e163916a4820d42b69f595d022a4c536b2b16890a8987c94114a0b670b3b8247c113eec7978ca8207b332b082f05bc8ec14495ab68905e57c656184aa1950447877bc39fa768cd0cac5de4760a662522628d2341795de95e5a485adb3d2b0c9d0f6eb41a35d2b170312d773a5618020c9d040c830641432090f5e0a79a57b8d2aa952e22825ac16d61e730a798582c11e6e8a8d54ae2a54504a525ec54ac59cc3ae608f30f3982dcc29e617eb048d82dad42d1fc958ff28293c2c4a1ceece4ac5434121a1ecf6c4a8bea3192bb3690aae7d256113a1fff0aae8fbb43cf9e4958b0d8546c3ce614f30b058322cd0add8958412a42547c1a08cf066785f3d10d27ef5043e9edab212b1689044e8544c2ce609730eb9823cc87d61e730ab982dcc29e60bcb0435827ac2fd617ab048d82dacb88a540d0bf182f8c2aba465f2ecf85e8ca6ca0b22c58af4c5504f29115064774c57f9f293158b71a4455462b0a4f408a70c563fcab5150e8bbb4542df2911506337b456184aec150af3873f561ca0c66da8ae0455922a0c250fefac3943f1e1cfd14be8571c2b361e07760289324137dc9158ff285be5c22a1f8f0412b3793222b08255872784563fca16f961d487e3b022b0c25470a8275ddc2ab0e50fcb7b8563fca16f90e7ebb0531c2bb6157b0aec3945f51b615f60ab179561ca157d0f4769856126a092d04da618562fd650b3040d6e85618020c9d6e32bb0542bd20819060c828642b2e157705bb827dc2bee9c155e0a82c35b829bc15ffd4826dbb82bc5a5061c67057c97214f6f60ac3004193aa8150f2a85d543eaa1d770af78297c2cbef815725c82e7bf02b0b0d0acf856d4140ef9a50f036a0563d129fe50ee482f242b4e17a70b738285d144a0b0d18a68579dd80a24c90ff367f963d12f3e504d8827242b921d97056b830dd61ca1f9704eba2f94111a314d55f26ef963fca16e50eacb78444741abe5f602893242fad8be5ef9c8775be7cb83e505ab879dc13de161f5872acb14191d83e5c2f287cb4106e1ef7062fb179561ca0b8ee6f2c59cc3ae608f30f3982dcc29e6086b0bf5a7d938bcb0ad97ca261797f9caa9e50eef8267d19cae9e5856cb499353cb1fe560f282b65f8cad2650ad7824942d9e170d48ac7079739cae6e50b7b8763cc54a086b0535879cc16e6096b05258206c2ec223cd26b179b96100286e50540b13930dcbf3654d72873dd61ca158ecd72f6395d809eae584008227418eae4b931cf8a3f49e661fe9563c78b962a261de3052687e8c7701fce5d6b2a4d9559ca9ce5846b9c27c151dace5e7b2b539519cb1ed70bbbac3943d1dd4e584468c535b1ca84e56272d997c2f2d84e5d872bb0144992158eec72c2004113a1de905f487adc2ec24133304f6c3962ef2a4f961d4859cc3ae608f30f3982dcc29e6086b4fb2c246c16d65c455e7c73d9766cac7654132b92e4131e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdecd0be18788c10ee0925041c822ec3d3616db047d85a14190a08a90f7877b363fcafd99581ab4b35de9a14f7043bb1694124a0838cb66c7f943ffeb34d0b8b82cdc2ebe1e7f0a7f8213c107e41730a8687ffc2e7e92cd6966f3635606992cd8ff287ffd606a087d049ab43342f8608230f1187ebc124a9f4d0a898744c14c23249102ea62341936099b054d8566c118e1527054c85f54197a1f030aa987f4c44ba0b92e866c22743ffeaf4d77a687ebd3e9a0a613fa8b9cd43bc59f4de5b48f903de9bd94d044e6bd362d121fe50fff85894124a08ef0fd785dc587ea64190498859cc3ae61e7305b98582c15161f0b0444a4604f8d1b34d864e82d743fcafd4d063385be42a1aca4cfea6cbea53a9a150d6c26675362a1ab1750a9f8775c131e09df0e7e82274f31a3249581ab36357c9a1eaf0f11b65362ee2c3f5320c859cc2ee61e730fb9832ac2fd608ab0ef18c1643d7a0c4d0beebd2537c9b1fe50492a30633c9b1fe50fff82ddc13de095f05af9f67c2df28c4ccb26c7ffdd49a0ce705bb8257c16bee38504cfbb854fb3dea4dd626b4935d809ca4d8600825043a2ec1b505f3749363fca1fff05d382b9c122e0b17043385be520caba150e7e8279b589b0ad92dcfba753189b150d69ba8767b689b089d0435829ac3ce60b7304b58206ce9bdf84d864185f0c1979d84d8af782e7c161ad374d426e72551629c84d864e8744c3ffe16dd0f6e8230c138615c30ee182f0c18a60a53044b82a5c196e160f046f873fc2bfed0690b71a9e35d3aa0a4ed3c6c7f9415b216f96dc6873f4147ddb8d851faae35a719eb8d8418a9163571b0a614f52858342a1ae5f5045f74e37471a08bf0a86bab93471b0c750446bb015606a090d66c6b1835bd1a7f517fba73637706a91c9044e88174e1f2e49527bc8582c3ce60b0b0f4585c6de31a1de30f5e87e8d7baa17dd639a7c636113a151305118208c3dc6f49505c985af5ba6a08ed049977a36113ad7f50637b183440ba7f512b28b8234144608230f71bd2542d7a15bd4c46a8a343ce60b0b0b958586cff6230590e8e8def4a5d60ad5574a85f3b451b08010a898582c15120c8919ce82dc43b1a15f10b85826043a3a4b090ab987c843fe21eed05a5873bc3c66bbe57e86874bb311b16730eb9879cc16e6160b0f8582a24cf1a1d8d0e8e782362d12089d0a898778c3d7af4950beea783439debd0d0b39825cc3ae61e730ab982dcc2c16098b0fc582d2c17d61f0b048d82a24191215630ab8857c5ba6a083305a4aef943be215a90e9782565fa1b0b790edc6f437abaaf50d0b058782c3ce615730555ac433ea1b080106448ce742be21f21065085c2c1116bbe50ab987dcc3a5e0b4b0f758552c16f21e392f466c43616161e8b0b958586c673a305922d985e343ca21df13af267837666ad5d50ff8832242c161e0b0f39855cc2e56161b0555b73e38c1b64190b18855842ce609730eb985dcc11e61e730ab982dcc3ee614f30515832ac10d6176b0bf58262c17d61f1b0f858246c11560b6b182cb90343bc6e00d6e7cb94d3c81b1689044e8544c3ffe0a23041187b8c3cfa15d505c985af5ba6a09330b76820744a320b48f006c5a24113a15130ef1969943d7a156305a48a08c14660c330bee831a43a120c4cebfac22742ee21e2361fa990642ce617730479879cc3ee614f3065585fac11560b6b0ef18c1643d7a0c4d0bee8a08b87eb089d3fa8a93243bc6160b0f0587af43ce6157335a885cac155617dd182c83133cbeb089d0530abdd415b20a3f0e7e8c9241936169b04cd82a6c3d36159b0f9d82eec3ef60a070f63859ec3df615bb77ba9fd451faaff757e7abcbd418dea4c90bb88788cb14e160b0f05ab0643bc61e730ab985eb42e960ccb3e06857e43fba1504f97af23d43fca0c431c6a85a543b2a252d05ec83213f9eb1fe5387cb92549ef2160b0f05879cc2ae6174b056582aad61ea0c6f04fcb23d4188638d5617c85a5439de252d05ccb52e391eb15390be785c0cf965b0f5844e85dc43c461de3717287af42fba6b50ffbac7f94124afc952c53831bbdeeb578b05df6bdd6149ee9d505df828fc17aad775849685de4855e093569b471dd63fca1f1955ba858e43b2a0cbb12e28938b56eb17030f8c87e442c722b59065c74dd61002b1750f4085e9c3b2e1d770f7b83095baeb1777749aa35d55aeb157d4dc2735d74f2a15b4c6bac298464921eb71ee68c23c1096164b0f3987dcc1616150b78ba821f4629ae9290e7bbf2e4cbb5f175f32a9becb62ebb6750f2a85b9c15ae0c5f4f3a83094133e7d9f0e7ea6e133ceb099f749a8c92440fee93519249f67b6ceb0c01064eb06d42eaa1f55046a87b9c2dae165f0fc0859042dea159f0612b26d414c2fdb5423a85a3d06d2b9b5055787d3c18b60a5b0b2daba542e060a9b0f4d8566c10fa1e2706438571d1faa1f75233a8dff308eb1cfd2ba5be6d43d121fe50ac6aeed43e9e1703127188e9c3d8e09c70ee38214415361e9b05cd8576c3d761e87064385d1c180e1fc90a9c87dd42bda5c150ffaa79042cd215690bec85953776b1e890e898310c71aa1ec7054d8576c3d0e1e27040685fd42fa209ed0fe48edbcf4e9fdb58ff2821cc5c021e27054d8316c140e088705a3ae6d42d1e1cfd0f5abe6d42b1a4b4b2ae07e6d6125a1f9edcdac2b6506d215e10557912543e9dc9b5d8da95a345d6aa1b4d8dac21f439fa168f43eaaee53436b674b2b46706d6184adeb4c0dafa4d439fa324945fc77ad755aa81350530aa4d43fcac2b50af38275d256ad2b53ed3876545c021e270e9382a6c17360bbb0f63876ec120636cd0a9cbe314119dd2b5843ea3f53256b1e8f0b7a85de4c71dc2b5860087a25d26af4b50f0887445996ae9d50633732d6120617d54e2a7d2d618021e89044ebfcd43f620c71405a82b6439fa8fd53fa8b9cd43fca1de30be18788c3cae0925048182a642faa0cbd27ca85a13016be9d50fcb7fcd664928fd5043eba754fea297350ef18788c3e1e17d5574a82c3b2e6b089d739ac7af42bba) (ReplayFast.packedGroup 6 0xa4b040da41742c1aaf9d0586824fd550aee150eef641777f3ae05d849faaa143bbe38dd770aabe737f3b1fe557cea7e762df281b50eef6be763b1e23cd783463e763ffee51d0f62824542a2a969d04ff857fc162e17170e9b82cdc101e0c0f0b8f82d7c2ebe1e7f047f853fd213a173f7e3c877fd7b3a1fc504276f6763ffe15c505e2823bc3f5ebe9d70ce898943fca504f52ce83155fa21a59da33cb2da43e7608bb055d82a6c3d360b9b064d8789c198e16272d2aad7257a223e40f0cec7ffc2c1ad891041f990657691be9d8530898955d3abb4928276ba763ffe083f19248266c2b3615277d7665a76193a869d0f6e83095a0d1869d8ff28744d593a0953060b8585c106e0a370afb8597c18fe0a7f0ebfb4b65213a16e30412854fc171e16f9596285835a6e9ac9ddb8ebdc75693a0c250b7f6d277213ae49d055bb8273c93b1fe50412b8274136215a705ab8335c3c6e17370aeb85e5dac3a16f90b06a06d43dad909d863aaaa13c13bc09d0612a09e3813b0c2569ecb93b43dfe1edf0b5b87f155e3b164f6a7685835fed9f71d86128743b6e3b0c010ff2832742dc60c73463cb93b596920819060c828642b2e157705bb85fdc3fee1e0f0fbb823f5863a088d418e70c771af214f6c18ec7f951a3a150d0a7bb34742df21fc504db73477d9dace94c68ef6244bfeafe79320c92b2c29ede51d8574820043ffea61d054085a04136215a70acb82d5c19ae08370b1b878dc3a6e17370f9baf1e42dc68e1d0b06a3a243fca665f0bcb85be5c85a1ed6c70ee099418ea665f6b0ec7f942f2e16f95032698763fca089d0a8987ffd909affed0b2e8797419860ac30b4987c5c192e08b70f078327c19be1d7f057f87a74173a09ff41ec88c8c2fd6081b0f3982dcc2ce6a81d7c0eb10742df2841ce20ef1795083b3e0d06277e077d03ac5e5062785de4ff95e81d8abc9912b503b160d580e8313c7c1a7150d80ec7f942df264192c85854343e7e81b5061f7ffb610021fe50fffa0fb43d0215e90ed385e9c3b2e1e770ebb87bdc3bee0bf70407a31e42dc6bbedf9f687adc2df2f9450b0685435baea08f6f9f6c2b65b1ca160d0ff28543411eeb4b969ba60fb63ffeb16d69ecb93b585da0b37060785c7c16be175f0f3f823fc29fe1dff74f685835b12264190fff8a1757022504ef4f6c7f95c5dab1ed062aa13656b91b1ed8fff820fdadda0ad90ff287ffdbdda1525539487ebbbddb0b7d0e96824d595925a550f1382a6c140e722aeb76c7f943ffe212504278749575dafaedad2abf44375db1e270a9382a6c2b361f3b05038266c649216390bea8b5242b69e2ed8fffbf6642e7dc2edd676855dc16ee15f70bfba33b5d6d9ecedba65820e359db8279696cbd3b319db0b0d52767d3b78f52170d5276753b719b2b2c50b27793b6174eeba8d276eadb55edafdd97434baea59692cc796f4a87b7dfeda164f6876b55b4197dd0ed8ff2b1ea4c15617790abe8c535d2d9ff6d8ff285be58bca320540dab1ea35edb0c010ff28327410320c1905d382ddc2fee1ff70e87badb59d2a16f90a7eb16941071eb6dfecc853db56db1fe505cab0db4174e0b770bfb87fdc3a1e1d25674a70db7fbb2e86975d4b2d2598f2de950f6fa55b4197e320562f28593daadb17796e3c655b74ada157d0b1f695b63fca314d54b6824942c9e163f0bbcba5b62ec2a610d4b6c29bd8f52e48553948593b62db1fe5044e8544c3ffe16e35916831742dfa1efd04fe8785c2a2e09370bfb8547c2abe0c7f047f85a743b3a84f90e9faa9b415b216f951c285835c85a17ded536c7f942f1e5da56596bacb414c25ad13fa885f7dd26a088d727c85de42afa314d36c6af1559b5a0baf0f1185dc549921de304e78582c3c16090b05d185c0c3ce6157305b9859cc2e960ccb0fe5b01b43b4a1f15048285e142bf1c06d840083005b75a2a290f638271c15361e9b0bdd91db43a821d2104d087a8413028429048c87dbc2a0a08450f6c76eb618021fe504398b8043c4e09270a9382a6c3d36159b05dd8221c168e1ec70f2385e1c8eda098d0ea085f548521cdad860087f942ff2f1ad0eca8b8043c4e0a9b0fbda2ab418021fd50ecc85f055d2a0985159e824d4bc01f1ad86008a8a43d8e09c70ee382a6c3d360b9b0f5d855ec3c4e0aa70b6d85eec11f60c870ba387c9c180ec2ad0ef182e8d655acaad0ac0876642f820985159e824d55459caad8600a2ab63a821535469a6cab63fca1d130b328554c3f065994e156c30043fca1d130be1be2b4b82a16650aa987e0cb32a1f337256875042d42e210f256c30043faa0bc1048182bd3f15b0c014856b22b43a821d990be082613915b0c010a9a85a84139e1703165b642b618021e890ff28744c2caa872d05fc82a14190a1e210f78875042e920ca90a9a85a845c825387050682acc2aa5872d8ff28744c13ca15530e819f6d3d65b17df0446ab5d3965b1fe50bca87e54192a1e95060085f7dd26a088d3de8b93e42ec27f514516855f454521ec704e38571d78aa0a9b0f4d8566c2c761e27055385eec3e4e1dfb7b168778c1746c12d05928273c2e06476d0ea0826843d423a22e096c30043a260903049aa58b4e8eaaa2d0aa985a842ba62b6efb16c5f0c3c460baf4b16c30043d121d130481824d5545a16a116b7952d4eb6a1552d516c8744449e559ac516c55f465d29904d916c7ffd2c9a160d421682044134e0ba70bb382b9c182e0917058ba30b4b73e0866c616c7f942df2150d0ef38279dc85be9350e7e8c9253709842d8f4487f943a261fff4f26ba7553b9a16a504d28239c3eae15770af785c7c11920c8f05f785be439faabcd63e6a9f3418eaf7cd0492adf33ef9be7cd5be6c22bda59aef4d581a79f3796d29904d3e6c54343fddc7cd844e829851faa7f510ef187af42bba6b50d5e6c7f942f861e23045782495879a1ee1192488b357b99c3cde5b4bf665320a1feedee6c2b6c3ef6c544cee6c30043d121fe5064e87ffd2d9a0819060c85864172e15f70ffb8303c2f021f7704db85be439fa))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fe57524b6af42dc61db30f16b67f5b099b3038b448544d3c061f25045282d9c3aae16770b778787c3e3ecd030574a340b9a070c256d5e6340fb37a1fe56d5e876cd7c06088f0b7c873f5320617ef44818543533299903e61eb6af43b6694055aca6240e3fcadabd0b71876cce47e17ef0fca8b8042a1a906570326f80fb57a1db350ca6780e3fca089d6b01829743c2e16372ed2b3bf3ac071fe55d018205c3fae16f7657e82be42d9dba038ff282275e4061e5d0f8b85cdcfccacafcf901c2005b57aabfd7e01b600c2d020ce90612b77f3f80708010ff2b6af42dc60c811696833a4184a8403043385be439fac4030446a7bf38807abbd0ef36100fb57a16e3056c96e7bb0071fe56d5e85b8d95fa1579062a826542df20af90a7c8309415d27d9f6d5e878b5b57a1db330d5a6ff5509a0c750530bd854121a2fa96d5e85b8d0ffa087d2e7561ff7987adabd0ed992dd43c9d9bfd8b0682235df79abfd8400b6af42dc61e810ed38265c5a1a0ce9061287f95b57a16e30ed9aefb3bbfb16890fffb30f413620a490ad38565c16ae0cd7041b878dc3a6e1f3705eba27f533fa1796ecfec31d5577999fdecdeb6af42dc61db3332f627f63fcadabd0b7c878b5b57a16e30ed9ba7942c1aaefd0f6b873f53dfb940505eaa3e535dfbabbd0aeb73bf6113a15136d5e85b8c3b66cafd062e87bf413fa15930a8f85a743b3a84f90e9f82235cca9cafded5e85b8c3b66acfd04f78217c3ebe0ae9128683095b9fa160d4f26773f7b57a16e362f29f67b59fb16890a89b6af42dc61db353be822b4195a161f04bf82ba43c5a1d1d0435829ac3ce60b730b39825ac1496081b77beafdf414c2af9d1c6e82b6439fa9724dfbef6af42dc61db3702e7bdf7b57a1db305ea82235d26aaf9d0e7e8c924629ab794d3bec22742a268e7d066182b0c193ea57d0f9f82ba5b57a1db3484e854358bca0c4f6d5e876cc3c5a23230bf58206c14361e7305b9853cc2ce60b0b05358742c504adabd0ed98f90b4afbdabd0ed982f54111a0ae92403821f439fa0c4f041285de42bc617eb060d8286c3ce61f730a79859cc2c961d0b1f06877642bb2dabd0f169b5931cfb9fbd063a82f54111a8c7d0496b6af42dc6bc7d3955a89f4191eaa7d423e8c92354fb17b5385c8541c2f3616bb0ff2bd6443f2a8544d13ef6af42dc61db30574ad9d378fbdabd0e7e833a43c5a0c250647a9af318fbdabd041282ba43d121d13403e85a942ef2b87cc23ec326c153687c4dc3ef30f5b57a16e30ed9952ad06d217612157b2155212a0b4f0b818b26d80fb087d55ca601f7987adabd0ed9878b555a99fbd8b86adef3df7bdabd0b71876cdc472911504c76def615d2d9bd59deb30f5b57a16e30ed9aaef43fde098f65ca873f58ef1abbded5e85b8c3b66150d725c6cef7b57a1db3056c8209528d21fe5661eb6af42dc61db30ff785d8506d2e6953aaf85de43d5e1d950fca82954855e0935049682a242ce2731eecdec78b5b57999bd8e8987cb412a60c17041b87bdc2bee0a1f062f8597c18fe0a7f0ebf82dfc15d2dabd0f1683095d0920bdf6d5e85b8c3b66a6bd0a9f854352089a6bde61eb6af43b660c750446aab53b57b1fff0674bb1e5a7b28c797276bcb643fca1fff661ead4f415b21fc57f9e827fc2bfe1d37059b8303c2e3e0b5f0baf859fc11fe14ff0adf877fd8f520b2d7c6c87acc3f2a5a550f1382a6c118e0b7d0bb085de5b0221dcf0fd7b02f417aa5b14e05ec7ffdbbb2173eff9ee7a55af521fe5661eaa77578f2c3d96f4aa0f6504f2cc797eecb3e5596921edf0bb085de43f9ec7a9057cbf4f5667a4d5f065f8c81555a1b33d85ea82234a73ec33d38e6b8283867b0a6f0abeaba53fa7b1eb30abeb604414de170d3955aef24640a0bd5574a6d4f63ffea53d429eb7a54166da53d8fffb5ea4181d853d8ff287ffd987aa9dd631e827fc2bfe1d370b8f82d7c2ebe167f047f856fc3bfe084f0e9287ffdcc7af8d92d2a8789c2a4e0a9b0acd87cec1336177d56acb1ea3cc7b1fff0596820fb8c7b1fe5661eb2d253d2abc7961eca09e598f2cf95466c87b7c2c9ea3850b068c8155e3a1f95305a858fc39fa940505eab43e4629acd74e61ec56342c5adedd0f59876cc182a1e150e8a82c542e2ad3d9463cb93b5d8f223af0fffaa775607afdd9047f6c0f77bba8bdd4f4aaf1e59692c3d9696cb7a5507b2cc796c4887b7c7a4a756d1ca4b53b42c361e7363d4942ac1002cbdd04468f835482208b1043e87764f00a5744e5eee71e4197d8bdd8fff827fc2bfe1d37059b85c7c16be175f0b3f879fd49b1bddd8fff85835cbba09ff0aff874dc166e171f05af85d7c3cfe89dcf2eee7a5578f2cb49696cb7a5507b2cc79413c87b7da3b9a9dd8fffba1a429fd89dd8fffb47742cfea4d8e8eef2d2587b228655f6e8593c640aecdd0b1f6fb767c1a525cef6ec5a242a261fff6eae875242e4a1f2504528329416ce1f670eab85d5c2cee09770b7787bbc143e1e1f048f82c7c3e3e089f5eae85b8c15d2ccdd0b06854342fde1def766e8223c104aa194f66ec7f942df2e42ce66ec7f94184aa1950447a41942df2f0dd05d685fbd88ca16250492859bc3e5e1e230bb8bd1956d124e64f86ec7c7410d60a6b0b35879cc16e61f730ea7859cc121617f366528200418021fe5064e9906490e6a4c905448322440021f2f0b3882dc43e7608bb063285c6413020a9b0f4d874843e420c9b0fcd823ec3a820b3104c282c456721bd5d8574bb1e3babb16890a8987ffd1f3a1f2d0456832b4155a0817050b87f5c186e16f704fb8587c10be0a5f0fdf821fc2cfe097f0abfa5975ccba1fe505748747410d60c6b0535879cc2ae60b730b39825ac15560a4b040dabe754cba09250ad765977d4baf45cf32ec2ba587b1a65d844e85f143c461de30bc685f8c2fbab44cf52ec298415d2c3d90e8e85b8c10d60a6b0f3982dcc2ce6096b05258206dd8baaf9d056ca7a93d8bb1fe50b06abe753f3a38dcfa2ec2ba587b21d1d0b71821ac14d61e7305b9859cc12d6) (ReplayFast.packedGroup 5 0x1d13661eb488c3bfa17fd0a9b826fd130615cee911e7c0d4d7ac842f111c7ffd5e85a2238fffb30f53e06f423042782e3c18ce0c8f0fc7b308e3f2e9e030ac77d08e3fca1fff661eb6af43b668369734aad30c2e2e0b370b8f879fc29fe15bf0fd7824b59986173f05ea85de4963ec8550bb085835212a42af064482a243b9e09350af8859c418cae6c30a9787de5e386edc305d1a6f0c15360a07603e87ad337871fe50e89b30f5b57a1db34f818326c2c8e1e270be6827b42aa60a83122985a543f2a0a5523d77b70e10021689661eb6af43b669fa95ed482dcc3e161fcb0fd5964543e2a0a2905a49633417e21df10b6082304d85df1c386008744d3e06a61505038581c15361e9b064d87a1c3c4e1f9b04239213c2aa609ed05218283417a264150ea079b0e1002cc3d6d5e876cc96ea5c45053e831f412d6156b0eb59b7443ce6157305b98562c10d617ab0f8596454795a4f4d050085b04118260cd36177330fb57a16e30ed9b53a36987dabd0b71876cd337a84c3063abae33098790c30f4487f943a2608310bbcb430c2d4a1fef05a782be570f9d0c3f141b510b21871e890ff2a7c0c3b921d1705f38ba954d79df438af387ffdee86af438abb857dd29060c0efba1c7a3c3ffe083f6d5e876cc2ef2c8550bb082fbc3fbee28331c766d0e193a1d130fffb30f43dba09c30ae18770c17860c53052982a5c196e15ff05dfb8a0db57a1db34f81b67f4117e0a3f05ea822351886e5f50527873f42f9e0c014f8185c0d0c86c77540a1bf90c47421f3b0b5d82a6c2f360c9b0a838ce043a8181438bfc896bbfc870c014f81a390c3a820c9b054d8281c49918e438600821842b6a16070f4d85b6c108e092d178a6190e18021fe54f8187e5449c61ec704e38571c15361e9b0acd8326c3f360c8704238781d7d1215b50a9abea243a82094d0fc887c642a418c43ed5e876cc2ec2d774ea21f6af5df061e2d661eb6af43b669f036cfeb210d8aaa90430b0692c7b9087cc3d4f818277c3baeb3030f1f6410f987adabd0ed9a7c0d8aaaa6bd0b0687a3c13aec984f7c1c30043d121fe5064e8744d987adabd4f81877f42ffa1ffd0a9b83374137e1e2d0fefb5a0c3f1e1cfd6cfe82cfd1306088d05ea8a5f43d8e09c70ae382a6c3d36159b064d8576c1676155b0643832ec64921f750a7a8873412da1581051087f242c720c390fca832542c4a5a2b066c6260e18029f03059f8223417aa297d0f638271c2b8e0a9b0f4d8566c19360c870f038c92429ea15b50fc88b67bad071fe5661eb6af43b668369258f85d8590aa94690ae785ebc2c1a42af484a82cfc18ca0bd5603e88abbc5071fe56d5e855e418aa0995057c853e4184a15cf6d5e878b5b57a1db37b0a8583539299483860087f94193acc3d6d5e8206418320a190ffb8243c15ee1e2d2dfa87f95782adf030fbb8223439fa0bd562d2820e43f2a9440ef81eaef429ed9f03864e87ffc3caa09dd05738335c3aee1eef052f8557c3abe175f066f82b7c15d2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xe2230fffb418c107eb623056cace8ba0c71d134cdeb7e8c3ca61d177141ad88c15b2d622efd1fbe8c15b2b622f7d1c7a243fca9f0375d185be58f461dc90af3a9af5b3fa0be6e3d1f30f53e06d6230fab8307d1cfa0beef5d1f30f53e061e8f06338323d9845b3a38ff287ffd987aa9230b8b82cdc2b7ed9fd0b9f82f5482e61d0d4451aa28c14c264190b39825cc3ae608f30f39855cc16e614f305e585fac131616cb0f7587c6c12360b6b0fbe87f94113a15130fffb6af42dc61db34f81824b4126aa61521c68281c2a0e0a9b0bcd8591c2f8e16bb421a87ebd5946152f20d6857742c4a155d047782af414c678550ef1a15242b7a0c2305c987f4c3eca09330571855143eda15f10be66b28e3fca15130fffb6af43b660b7974518589411de0b650f8ab61a42f4a0bf10ea888a33d1471fff6a346a28e3ffeab230ee76228e2a261fff6d5e85b8c3b669f0304869d295ac929065320c92acd8caa6cc7043e87c742e3a7e730e76879cc17260af30b058932414da1507553285e6c3f5e16bb421a6ac8f3e06e32319248326c15360a070fbeba4a3c6471f7d0ff2822743ffedabd0ed9ba4a42c0e15070f4d85e6c198e16bb1000a10d42c4a1faf04778e40cf0aa15dd7a4a87af43bc608997c266a48e3d121fe56d5e85b8c3b669f034cde85be53c461dc90e8ba9af5144a150d05f36788f987a9f036b1187d5c3a3ecefd060f6d88f4446df42eb11f188db3fa1fdf48218277b8c47a2230e7eb67f4193a) (ReplayFast.packedGroup 3 0xdabd0f1687ffd987abd630af485e9c3b2e16770f3b87bdc17ee080f0b07873ddb0c61776deb1c7ffd987a85630b7382b5c16ee16ef04f78317c12be0b5f046f85e7db0c6099ec2b1c7ffd987aa1630b9287d9c2eae0977050f8247c163e089f040fa7c0d66061deed0b1c7ffdbcc609ff0b3f823fd78c5de63e61ea66f54cc616fd0a8b824dc2fee151f0e7f87afdb0c617ded331f30f514c608c3064b822dc3c1e0c9f057f876fdb0c60c3ec531f30f578c60a17061b827dc2c3e087f0abf82afdb0c61ddede31f6af419d20c250fffb30f5bbfa986304088269c174e1767060b8245c162e08970bf38279db0c79f034f016618f3686))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| neg 103 ||| neg 107 ||| neg 114 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| neg 103 ||| neg 107 ||| neg 114) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [27, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [27, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| neg 103 ||| neg 107 ||| neg 114)) (b8 : f 8 = true) (b12 : f 12 = true) (b22 : f 22 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b48 : f 48 = true) (b76 : f 76 = false) (b103 : f 103 = true) (b107 : f 107 = true) (b114 : f 114 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 44, 65, 72, 97, 152, 207, 215, 229] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 22 ||| neg 32 ||| pos 36 ||| neg 48 ||| pos 76 ||| neg 103 ||| neg 107 ||| neg 114).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 44 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 97 ||| 2 ^ 152 ||| 2 ^ 207 ||| 2 ^ 215 ||| 2 ^ 229).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h229 : (2 ^ 229 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h44, h65, h72, h97, h152, h207, h215, h229]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 229/2=114 by decide, show 229%2=1 by decide] at ek; simp [b114] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b114 : CertH5.Sinz.extAssign p w 114 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (114 : Nat) = CertH5.slot 49 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (49, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 49 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b32 b36 b48 b76 b103 b107 b114
