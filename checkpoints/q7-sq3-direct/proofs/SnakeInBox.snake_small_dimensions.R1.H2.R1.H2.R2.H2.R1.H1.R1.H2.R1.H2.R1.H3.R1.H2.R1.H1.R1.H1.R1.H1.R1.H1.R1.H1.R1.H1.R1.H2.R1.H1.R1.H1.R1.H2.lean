import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 13087334531))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 37935634358277) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 92919001325703) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110512261243017) (leaf 118480929112868742923075716))) (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709))) (.fork (leaf 42334217707533) (.fork (leaf 42333143932933) (leaf 42334217805837)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 112709673787525) (leaf 112710479126669))) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))))) (.fork (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269272494218) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 113809185431687))) (.fork (leaf 113810124972175) (.fork (leaf 96217938911367) (leaf 113810124955783)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 26939175854089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 114909770817673) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 46731190509573) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))) (.fork (leaf 83418980840616371656237074) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47830836371463) (leaf 84023517438318590189256710))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 1253401) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579275))) (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))))) (.fork (.fork (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 106113677861009) (.fork (leaf 125736550106432867944038544) (leaf 124805644050563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528894341157) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623549545180858433668) (leaf 126945623585576176900653188)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628540203047))) (.fork (leaf 56628003266567) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402121) (.fork (leaf 101716168319113) (leaf 128104984289417))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403964965))) (.fork (leaf 33538124849165) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))))) (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059301) (.fork (leaf 130304812884139) (leaf 130304812884133)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 61026049810471))) (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 61026049777679)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131403384971431) (leaf 105015105872015)) (.fork (leaf 131404458746023) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622097))))) (.fork (.fork (.fork (leaf 35737416605737) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 132504104607917)))) (.fork (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))))) (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834789)) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733))) (.fork (leaf 99517816152213) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 65424633258007) (leaf 65425170161703)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015642841239) (leaf 135802505322675)) (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))) (.fork (.fork (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575921) (leaf 8657575997))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))))) (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630151012359)))))) (.fork (.fork (.fork (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 127007486173319))) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 48933166964745) (.fork (leaf 57730333745221) (leaf 48933166948361))) (.fork (leaf 57730333745161) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 110514274869385) (leaf 137826103698209809360273604))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 51132458688581) (.fork (leaf 59929625469003) (leaf 51132458639373))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306960629963)))) (.fork (.fork (leaf 130305886871693) (.fork (leaf 130306155323589) (leaf 130306960662733))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 52232104501263)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405666967751))))) (.fork (.fork (.fork (leaf 131406606508239) (.fork (leaf 122609573945487) (leaf 131405666967695))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209))) (.fork (leaf 53331750412361) (.fork (leaf 53331750412305) (leaf 53331750395977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750395921) (leaf 53331750363153)) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178595473)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 64327403610181))))) (.fork (.fork (.fork (leaf 48933972254741) (.fork (leaf 64327403610133) (leaf 64327672045637))) (.fork (leaf 51132995510293) (.fork (leaf 64327672045589) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 121510330785941) (leaf 134704470319253)))))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (.fork (leaf 121510330671253) (leaf 134704470204565))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 65426915254295) (.fork (leaf 52232641372183) (leaf 65426780905495))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 135804250415303) (.fork (leaf 135804250415255) (leaf 118211661586583)))) (.fork (.fork (leaf 135804116164759) (.fork (leaf 135804653068439) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))))) (.fork (.fork (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)))) (.fork (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 1843297))) (.fork (leaf 70925010329693) (.fork (leaf 70925010280529) (leaf 106390194929471084095537232))))) (.fork (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323)))))) (.fork (.fork (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718396003))) (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 16309379299) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 59930162520133) (leaf 59930162520101))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820840) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630988) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 61029808201775)))) (.fork (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192074417)))) (.fork (.fork (leaf 132507057856721) (.fork (leaf 132507057856689) (leaf 132506789224625))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052)))))) (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))))) (.fork (.fork (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 113039213253971786519593046))) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 140204444672231))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (.fork (leaf 2039929) (leaf 66528440393833))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8389615675)))))) (.fork (.fork (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019))))) (.fork (.fork (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768245) (.fork (leaf 141304224768221) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975))) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951)))))) (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241))) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 154751987681179281534091488) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4210951) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))))) (.fork (.fork (.fork (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4325661))) (.fork (leaf 4342045) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429))) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4309353))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597))) (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4292989))) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424073) (leaf 4505993)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4456847)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4506001) (leaf 4538769))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))))) (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4424097)) (.fork (leaf 4489633) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4440491))) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4522423) (.fork (leaf 4555191) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 4407763) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4538837))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839))))) (.fork (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4506087) (.fork (leaf 4424173) (leaf 4440557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506093) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 4424193) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 1335307) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13690830859) (leaf 13691347020))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 1335315) (.fork (leaf 1335443) (leaf 11274616851)))))) (.fork (.fork (.fork (.fork (leaf 11275493416) (.fork (leaf 11677319187) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 116558433779736))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896)))))) (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11678277678) (leaf 12080930868))) (.fork (leaf 12215148598) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1335363) (.fork (leaf 13691543628) (leaf 14228414548))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 16107462768) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16644333688) (leaf 95668786282536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 116559507521576))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))))) (.fork (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 112161863598126)))))) (.fork (.fork (.fork (.fork (leaf 116559910174766) (.fork (leaf 11677687854) (leaf 14698266670))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 112162266251316))) (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 112162400469046) (leaf 116560447045686)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))))) (.fork (.fork (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 116561923440716) (leaf 13690953804))) (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))))) (.fork (.fork (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 136353133035596) (.fork (leaf 14227824724) (leaf 14698578004)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516)))))) (.fork (.fork (.fork (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x191b91716040045eba3ffcc8dce4c132a122ac81566055a055b01d701d760776077781e601f2407ca07d981f680fb80fba07df21f800fc20404020302f780aec655307a3a14300b420976bced646e430d01684c8dc8696057b236690d9c8d9e469b81a781a7c0d5a0379036fc1bc412deba79653c47cf825d8c774646e434b622087ff994dc0ff80fe603fc64e285eba335dc906652645f18311c0ce80eca03b301df81dfe0f3707d103fcc0aec64c104bb626b866bb9429190c0ce6076901da81e0c0784079d81fe8c774646e434b089bd1bbc8d3706ad04b78c92e6510428608ed47a9d8ee8c8dc869611da99304c4483d4e123e8cd7727122e78173e0762077b81e681fc40fea323721a58c9f48506028618ce03d3593d5c960e46e434b0152b19c41e9912ec0bd77237233280d2c64c105e93883c0dbc8dbf7116034dc0d3c0d36036701bc00b424c70c35f097602002247d1ffe64ab3262221fc08800441074f83a980eb40ec6076583b3d1da6080604931925c1d7ce4ca323721a580b43860ac8dc8cca034b19304c92c05a1c48d646e434b01686f44c17b11ffe055802fd03ae81ddc0f9307db03eec0fbc0fbf43f103f1812ec64af428601e91b47191bac8dc8cca034b02e2f11b41001123e8fff323721198092c075003b701dd01ddc077c077f01e051e0e08070249192301dbe8b8b324b22c2f242c1684c8dc861a31dd191b90d2c0a13021a0c4e86ea38852c8dc850c05c5991b91994069602d0e1e5b23721a5ae17419b10b9c067c076301df01e6c07ce03ed03f8c0fe40feb03fb025d8c8dce4724286168e07a7591b91994069605c5e22b87ff9907109745c2c2de198ab8b52a0fff322ab917c0ff8078107df03f980ff15c46c8b4876e03cc03cdc1e776446b85e5b102d85170acb60d5c461ffe64513216b88543c1410050bd88fff31dd025fc0980076e079781e600f340f3703ce03ce91e76079e079f23ccd96d0079443110143014b459f244e7366f0172e0e2b4717237c81bee0e93074316534bf3a58eb5ff88f3287ff98dd8c84407fc03c083ef81fcc07f802e30219c0b42d63eb16a62112e1796c40b86a07e4c65963b80200a12411ffe63ba31f181ff01ff4076803c081e081e740fa303e903ef81f7e0fe607f381fe01fe40fdb47fda1e4514b60b9a04bb168ddb622dbb6034a02a7c154c0aae1985a3d491d26874a474b23a5d1be406fa06fb81bf81c1e0e1b0388037d81c34511745c318f9591c40946448388f7ed1ec3ffcb6061fa2c7a60fab07ff03fb80ffc0f0b07fb03fdc1f8e07d603f201e181e7c076c2d82025db19658ee81a6663bb2ca321db81e5c0f2f03cc01e681e6e079c079d81e781e668f0e452d82e68c77e850c2d820794aceb167c90c4459ad0f290f36b52f0b4e05c3e3b68753025dad0843ffcc6e88694034b0152015260a96054b96f0cc55c5c2c31cba1db81e5e079803cd03cd81e6e079c079d23cec0f3c0f3e4df918cacc402da34052d01888b3e48b96b5190fff31bb18e4db60c1fe20b4263867108970bcb16a5b10310a96c28b8564c6e03f218ac13ce321421ffe07fc07fd01e040f0407d207df03efc1fcc0fe707fdb31b8b46e8b932c7582e583c8c3ffcb47e3fca123e8cd747ff98d191266052e052f0297c0a600eb3075b03b9c1dd40f2e07c903e4c0f9c0f9f03e803e8d1f4c0fa731a3a332812ec05a1310d81e89c2a8050c31a4217501f2ee17d30c4a1e290a50052a03e023db9193408df30c7b5b9d677428493d9425dae164247d19ae8fff3194a2e78173e0762077b81e681f6607f007f321fd012ed8cde0b4366cab6208bd2436f236fd1a6e069e069b01b880d9c341702d0de88b1510f568286170b43ca425d808008fff3189a10200ea0076e077701df80f028f062e17a33280b4261a5458598c550c340a13021a2646876fa143309fc2f5d1ffe6235317a22f981da4076a03c203cec0fa807e203fd01ff1b614a26f46ef21bc11a6e069e069b01684c5f2e2fb428662fab0f3079c47a9d8bd4c3cc0f534509c8498283472a87ff989fcb78662ae316681e081e7407d207df03efc1fce07f807f903fed1ffe511702d083d4998dc469b31680296898e007917168acc2d1d2c8df706fb039d8409c58db2ee103d9d1424eb3a172d63ce98dc469b205be1a98200a17b1c570897f026003cbc0f300f36079b81e701e7ccb683149a1688c57a89bec403079442860188814b447ce139d5b062c5a970acb86a5a933158a168b156d70b83f556a48bd2e3d5a1d4d6842c52462a12d83168fcb42058b52e15988540fc862a2288b8f56828662228200a17b112fe04c0075301e601e6e079c079f38a4dc402850c031117ee84e7570b879942a9cc5168ea603cc03cdc1e7c8a5ac4035b062d1f96840b16a5c2b310a81f90c504d11732c70f277135189b87ab42f5d1ffe0cca3134a17c8188e0eca03b303bfc1e6e0fa207dd83f8c0ff0e26d44df014300b4377c61e9e85769f3705a1bb1b05a1c42d625a44870168408008bd747ff9897515640ab303ae03ee8c4743efabb74840070c2091f82002247d1ffe62434407821fc08800441074f83a980eb40eba076303b2c1d9e875142d097c1516165a0103aa21430c2a985f608008bd747ff9888d15640ab307dd03ef90b425e653112b88b10c3453de1f2d88ae0bd88fff05f9832181da607e107f983fe9c44368da1857889ac4428558075d83bbcc444902e0b43883a25dc2bda0b437a5e0b437a8e0b43879a0b4375aac43c5c2e1f2f0b0b02d0828491e1c284c2f44a87f143aa7a606c74243ae15562d43c34c178628c92b6ba7905ec45f9da3682d0e1548200a17b1c34461fe44bf813000edc0f2f03cc03cd8c3fee20142d16200a88b8794afdd09cfae130f32b0fd215601ddc0fb6bad561f643a803aec1d8f75aac3e48466077783beaeb5587b10ee807ca07cf18748bd2e3d1ac3c885ce03be01f68c3cc61d21e9d09bebd1f09bec35161bf30e10902cc38ae1dc2eb523b7d14273dd20b481edf30e99875db8503b7ec3a40f0f6edd05a5c7a5c172ab6cc284cb9065a06469b234ed1a7e8d37034f01a800dbc0de706e509ef2e9e58694b84c51171e950ef707d99445c3d3426f8c34861a8477b8a7c90dbc8dbf469b81a781a6c06e2036701bc017aecc701a0b82bed0afc8ccf4334230680c00908a4d8308e2bd08e1a54585e13fae130ef283bb03ecef47c1001123e880e0407821fc08800441049903a7c1d4c075a075d03b18be0a8b0b2d0081d51137c617dc3050d5306c30377812248514451b0cce82002247dc3025e9744078110008823ffcbdab0eb303c533609188d76da123e8cd742961856d14bc0a5f075983e48c2e48c2b05096163b0b283db91424054c51e1a36390d908c9a069b81a780dc406f01a0b8668ae9bb69f880748f0d0a988d8e4364234dc0d3c0d3603674f8982002247dbd2e880f0220011040885854e10af7e0a0b446145075738538be8b709e18565fba04e92261814240a6a04ef2d05d43d21af2142404626fa2a30acba6eb4c595f90400448fa3ffc0810046604670233c08d008d2024b024b8125e077403be01df81dfc078147838202c092404942ed01819910ae3ffb42961826d18560c3f061d0cfb51ce6873a473b239dd0e788df2037d037dc1bf406fe03810383c1c360e2b071b038fc0e50073003a083a280e98073203a701c300e340e96071f037ec228e100e3053817a917ace0ac05d381688c18ae0d3469b836281b7406f22e9e2377d1a7406d8306e02dac19ae85e26d3d174d00d100d13034601de943aadd27028f016b914e60ee642af02abd121645cb5fe38cfdd9224335d0cd88c92067f019d90d100cfa594c029cc687c335d1b6c0dde2e9e219a1199e8de6467f0344c1a7405d846dd8325cb466178a1dc6e0be469b836d81bbc0668464d605986dd01bc8ba788ddf469d0361c0cd88b6b2d3d017890ef4865803440326819f4b298028a214d0687d69e80ef4c2151baf24af7042c2f5d0dbc8dbf469b81a780dc406f20378019a1b4f4077a6d3dc86782d10d338688a5fba303bad314228e09d242742403995f80986026803a591dc68df70f34239d81b0ca73b069b97f5077342f5d19ae8d9a06db01b781bbc0bd64334233f80bb08c9705a982f9d0ad82bda0b445fba139cb74dc698a09d2427421d051dc6898606f9079a11ce60d866fc8234dc0dc4d05ec0b00eda4487a354d1aac86ac469b81a780d4006e20379036fc1bc774f6192c17620802852c2fe3a30ac187433ed4739a1ce91cec8e77439e237c80df40df706fd01bf81c1e0e1b0715838fc0e500741074501d301c740e47039901d380e18071a074b038f81bf61147080708138c00205a22ff1a34dc1a8c06e203791808c0cd08ccf7006b001cb4300ee3477321368121769820de08de2434f034f81a960dbf06cf017a917ac8afb42bf22ee846a28ba7056b01578088c45cb4509018e0118c88a70b3906684667a3248800e0cb32d0c03b8d1dccdd3404858875568ba149abfc404e66ff1a34dc0dc406f22ff903b89141e08af04632352d0d4c869e069f5f3e833637fa5bf608cfb067d22a2cb46a8aaf427904ea83342333d19665a18077322a18c2057f6866bc335d09a05f850771213601dccdfd4469b836d80dbc0dde2e6c02f59276019a217ae8cd746c501b880de40a3e465d032dc17ce86766d3d01de90ac37a1ebd665fb85a0ba1b891a6e05a206c30d314bf7409d244c3079a0bcc03b8e1c569e108f9d5fa60991238ad1c5c8df206fb83a4c1d0d7e7a1bbc8ddf4378234dc1a74069e0379036dc1b7e375e47555eb22fce239cd1cec8df206fb81d041d2c100e02d1348982d117e41201ccafc0749a3b8d1be40a6a071582749130c273bbf1356e62e9b827491dc68986139d829a8144c8ee646c3b15f19854283c115e5f45118d0cd747ff97dd9190c0ce6067383b480ed4078403fd01ff10a197a5e1ffe5f2f46158272c09c80b8b2fb1a3acc1d6c0eea03e803e8d1f4e0c4619f6a1cf1976e06fe1e9f078a87ff8f9a0bebe0ecfbd8d0c462fa6a10050920887f0222022281d8e0766076703b5867da873a437d121ed1c740a0f11f8075682002247dbe7884400220824c81d94046143522352d0d4c8d37034f034f80de406f003705d3caf9ca3be81dff7a42be6c8fea07f9de90af98a3f8867dace325e9f873caf4ba311ef4943ffcbdca5eeb2f8a97c991dd40fa347d381432f8857c811d3e0eef077d03bfcb4be3bce17163fe81ff48f9a0bde8850c2f8823fcc1da60fea2d2f0fd3829701d680f940f9e07d15e91af7f17c29171c1e790f9323c7ee1a57c211d66fede7cd05f0447651709875f415d81ffe3fe92f4c17a3c976e1e4610f40b8b2f788f9a07fd03fe92f7a37bb5188e5a5f1f9f0fff03fc1697c3f443acc1f240f9f2dd60f979ff40ffa6f47c21fc1d6c0ebb076381d98b4be3afebdc60b8bbdbd052e03ad01f281f3c0fa2bd130400448fb7b29101e044002208126012640eca0230a1a911a9686a6469b81a781a7c06e2037901bc00dc174f61ffe5ec407d183ef81fcc07f8bd21050c2f5097ae8bd5085ce076383be81fd45db82f59ce32875b03ba80f9c0fa72edc12edc0f14a04e437c237d91bf68df206fb81bf80e820e96039e04038d05cf9a0bd208766077f83fcef4bd75819f2ed05e1d9c07802f4d21be11be4074102d121cd8b3688138976e1e42bd1e87ca07d101f50bd1570d617177a42b4be1f32142521eebd0887da07f183facb526869605c5dd6aa63840f085d502f592560c82e08008bd76ef8a2ac81566055a055b01f700fc00404020302f78b85685762ef9a24380a58069605c597994bcd48c2b19f6a2bd99d8e44ee0fb15e0307d737680bcc85df50fb108572c9312ee243c13b2510af797e95f974debc88da452b72108610dbc8d3706d581bc8bc965e51466ba336890d485e02bcb0cd7433b22efc165488ae045fa5a7866bb79210c95001619ae8cce42d621a28853c335d262a34c51a228d338228e0a122f12974dcadcc273943dc2274909d08741464d029a81be40e732c8489cec0f5c87c25a4c829ec199c854c53d9232dc1b1c8baa257d04014248217b1154c100e469903a4d0e948e966ee10437c1be406fa06fb810451c360e2b03a08381c1c540732073b0274909d08837020e026684e7604de592228f3c470286140483cb9a848fb77e14904af2e66bbb3b4d19340dbe4252023891a74353e0fb0a1bd442b82e4830b256aeacee5cd31e2f5da142e117790bbca5dea2eb4a332903ec14b0ba1e86962c5a97432eee4311aeee42f5d17c65b066ec6a2e380b880f1f6edd87ec85c5962d40ffc5dce02bb175a5baca05c605c3814b01fbebd5405090f3cde5ec215cbb8e966d443d176dc1e4eda8f3e4d5d69429617594ba1ed6df0fd50e93474b237c81bee0e2b06fb039dac84c14b2e3b5083c816f76d62cda9fc0969b05a4bb6126c10fd4a7ecc8160970b17ad1edf1a62919e1201ccafc0749a3a591be40df70713038ac1cec09d2427425b86329415daec9503886ece8a9f055302aa8155c100e510183a591d2e8df7037f037d81c350392bae45d8d2ec1175a50d2d75aa17ae8cd7431203128189606262d83233280d2c5c812e730fceaeb2975d51a540d2b034b0152015260a962c5a8e74837e407ea66383c8caeb5162d4b7601faa19ae86722d8521a58bad6dd652dd60fd291b0079285095d49ac5a81ff840fa5cd31e4f052c2e8597464ba3a0a12bab712ee2107931c0b9b0a1e981e15d182ea9b6c298b68cc70469b234dc1bbc89beba9258b52ea597484a458cc706637174ec7efc81390b44cfc68b68cc70469b234ed1a7e8d37034f01a800dbc0dde06f383728682e59f30cd105a21a228d33896e569ea0b4427396330a74a83362ca610c740bc62e9721a41a16412416916b2ca02a301510128c8a1f686f0993204e214e009cc89d644ffa0de86158cfb59f1844ee1fbf069602a402a4c152d744e81c4f2260b845d0f434b01520152658b503ff06fc898e12142171658b503ff5aa285c3daa0834a040391d268e9646f9037dc1c560df6073b0813867da27422c84813a113a484d004c309cec399a0a122e7aa1709eacd15ed98e08d36434e234ed98dc0d37069d01a781b1c0db6036f036ec0d5c0de7b1f10bd7466ba18901894062605ef819b8b60c869605c593e6c1e9e850c05095cd286cd01b781bbc057e624f8bd68433c2c5a3442215c98e08867042d834d90d388d3b478fa34dc1a74069e029601a900d780d9a06db01b781bbc06c0036601b580d5c05ea45eb22e9cb91e100e2e5a0168ae4d4247d185633ed461d01ce90df4074e0bad812690bb08bbe0fc08257c096005700231213f815ec844603d92157816a645cb433322a2c1966d22eadcc04e844e921340130c175b0fb40905c0f7887b26d34b4238749a3a591be40df70715837d81cec33ed2167827490f7889863ed10dde4f4c472aae3c22a9c12ec057605c593e6c1e9e852c2e248f1f84bb02e2ee384311810f41ee01ea0969d93d736926123edc4e44df171790a0c0a1603d9216802f78c3ef422b079c51a6c8d3b469b81a780d7806ae8e4d4f9b6e29240a90e7886fe06fd81680b8aa970fb8a95c5325830f1fad84da4b82d012c181e3eda778cf90f4f42861711d121c0576059f8219e10dc3c7db61205a02e1c028483d3c4688442b931c146bc8d3644c3034dc089406bc09e133ed5ea08924c3f6562d43eb479ec3e4a4af503c501e4ad82d62d4785c1682e13479c689043ffede3562d47e3c15d810d50a4a96203b6a1424118a0800891f47ff815d8b7f2887f022001104110c0498049903a7c1d4c075a075d03b181d960ecf476903b4c9da65a106d3c01d810ea8850c10dea215c7ff8852c05c907afc3d7215a919f68284846bc932253a11642408c4a73b075723aad8d041d62123e8cd76de4b6f54b7ac861a2df6a297814be0fa6021a0284d43ac100117ae8cd76deca321c1e0c05ee02f8089bd1bbc8de2469b834f81a6c0d9e2637815f90ac0081242842f0cad0b23bdcb62ca7cab79b6f4a1e5c079a079dda0987ff81ff00f020fa307f35a14ad8816c28b16a0fabb4f10fff2dd616efd1e5c0fa36c5a8fab8200a3ffc103c5a3e0ed15bbb43b701e681e776b661ffe5bb003fe01e041fcd6b661ffe0fdb45cd168ddb486bca866175b102c5a96c281e176a7a0800891f47ff83328b6f8846604670233c08d008d20497024bc0ea0076e03ba03bb80ef80efe03c0a3c181e0e0edf58d3814300ef48b6b2dc80ffedfddc14b017243fbb5ea08215c67da1ebf0f5c88d796fee04e86464826184e760ee2426803b8d14d40ee6453dce86adbc23cb80f340f3bb4bf0fff2db981ff01f460fe6b49d0b6b066bb6d51190c0ce6067381da80f0807d403f103fac0ff40f536d87a1430b6ac852c05c90f50467da5b5c442b8284a2da47afc3d7204e844e932324b21318460f24bffa46a95b5143e803f8ad2fc247d19aedb182d8d96c150a5c0a5e053103ad81dd407ce07d3824ac19c607a2428616c80490405ea47cd36ce80f14bfea8437052c05c90f50467da0a12022516cad10ae4c704f5c827491a6c8986069b81af04ef4920d0d488d4b469b81a781a6c0dba037101b380bc4b417914b06de469b834d80dc44c70424929f25fe6b3b5436f43e4c1f6d697e0dbc8d37069b01b8898de84921735690eb16a3fba17ae8cd74643832285e5c1fbab16a1ffa0b840b92124a07ecac5a8ff6834b5a5f84bb57478200a3ffcb46e8a9f055302ab866168e9343a523a59b48e8df2037d037dc10ae0e0f071f839581c8e0df6038f05c3cb4f085a0050982e1c1fb6d5b413db16b7996ee8caa1e2b023bcb4f2041144274ae687ff83ded143c3c032adb0f8e87ff96b550f04d94a0f0d0fff2d4b16b151e5e0f3603ce03ce90f3c0f3e65b401e511e1c8622028612e70172d67ca1ffe5ab207fd01da00fa40fbf07f383fc81ff68f5243c8b2e70172c5ab604bb5a3785570cc2d1d2cbd4fb48f5a9704bb162d4b46c5a3e2d4903fdc0fc807d607ab23c9d2efe052c2d4d815d8b53c8b871eaca3f7d7a82cfb67fe24c700509522882e102e487fe24eeb1fbf59461fdf04bab5210f3607f3b62d47f7d62d40a183d5a0b8d69f2b16a05a0103ed6e98200a17b11ffe097f026003cbc0f380f3a43cf02fb81e7ccb6803ca2296acf7c3a5922cd2bf20b415ba643a4335e172560425c2017b2137d68b22c225c3eb4e28aae135c09afd3c245bd232f017f6439621cb91be40dfa037c0384ead8410051ce6873c46f901bf81c560dfb027432ed84e9491f192242e2ed2ec2cfed2e42cfed275696025bc48935061341785eba35690d5c8d37034f036681a760dc710770d05e004425d896224c70437b0e764ad3d8b78f6ca23ba47043a4d2fe04aa21bbcc8a80de10fff07fda296c33196442b16a3fdeb16a1db208028e965064a37dc106457721717445eb22163ceb16a3ffa15169926152d68be17ae8cd7432e032d92fdc15201526593391f75a19434a01a58b44e8b3fb4130400448fa3ffcb4200b3f2bb82233811a40eee03be03bf80f028f0b66bbd1d482d05a1685ebb681066bd6848b40e5a092d08577087ff968383c0c3ffcb4043b3eb4125a072c5a968081e175dc21d4c076eaee10434437b0a130f38c85b865d032de587d62d476bc284c08c486a446a5a1a991a6e069e069f01b880de406f01a69a1b804f784aff199f0cca2ce116752cf6d6520b2f03cceb290040142f63651912fe04c0075301db81e5c079803cd03cdc1e760f3344bb01684a22e4c6e03ca331c09cd409ce63e70f3285c396514799c10050bd889762c5aa25fc098004c2075303a9c0edc0ede079701e600f340f37079d82e1cb26c3cce167659a82cdd225d8b16a8f0e45c516520799c25d8b16a8ea603b703cec1e1c8b460433c2b985e7a1b79582c8d37069b4c6fa88ba4b79b32286ae51fdcc6f8200a17b1b290594a2ca32104012fe04c0075303a9c0edc0f2e03cc01e681e6e0f3b05f703ccd170e5990421a166441426a9520a94cc0a0cd8879444e7238ad0e2c8e2e4717a37c80df40df706fd038581c9c0e66039b03a4c1d160e53074301d20228e05a6066b2e48033543c3909740b8a2cac218841726596f04e715c443ca419b11c5687164717238bd1be406fa06fb837e81d260e8b074301d2019ac9e770795a32c91a0e0642459d931b8816e26c1b1db591103ca21888139c8e2b4717237c81bee0e930743163b116760b3f1a448f328200a207eca341720b28a0976b16b040142f6225fc098004c2075303a9c0edc0ede079701e600f340f37079d825d8b26486222ba387948df94c6fa132164850a0c054e028602858b23e879447953448114f656ea0f38a3c3937e4cb8b05350f2b84e7164743ca4659096341e5aa24088571a59b603822ca425e43a323a491be406fe070b01c2ac084171a88bc3ffcb16a0ecf03c083ef81f7e5908b205050a6fef574707ff83d4914b458fd02e3079187ff963e40f228a5b2c6a2f504b1f442d9332b58c10bd90867b1d33ff105eb32d940a988a6e2f3b0fff07edb639c0f228b8a0433d8ea846f848aa63713c9a5dbc1686064c15d80b432ede14b658bf2c6c22a780aa411475e3b083781c3486fe074b8add50bd88fff05c3d8c385c383ffcb18ed8d3288b8f5282f6281390df08df646fda37c81bee06fe03a303a580e7858c1255505ec47ff90b5db16e511707a9230ec0c402fda0a0c0aab02d0962e8170f0bce10ae42d74615cf8d8739a5fc094a410050bd88d332bb121560156e055c055d02aec1d74075e077701de01f260f9607db03edc1f7607de03f103f18102e081b02fb02fbc0b4258974283014309e921e92b010d893431115d1c3d2522e51616059105a302d1cb030580f44870296cb102885726382ffc5170e0fb26c07161d422cb097aadbe587d07d922e1e5f142d38b01c119a2c3a90979b0b80e9364db9165833621d191d1c8e8f4749237c80df40df7037f038580e6c0e930735039c81ca6070a2c083607416cc941442ed0771119f48d26033005bea12f27f590cd4cb140749a1d291d2e9165464901980198e0f7246f901be80dfc0e2b039401cd00e700e4f0399039b81c34581d1064a2d99282888f6048382de8128e1dc4453d02a3918e60c7e459d2314c114e050104e722618b0488d37196aa84710a6c1f2146f5237ad1a74069e06a501aa00d88581e08c306a406a703618118c8461454901120a134124111d6091604a322f1c5bf41708aee45811688b931c017344e6a1f6557730f191ec3092157250f190a9e02a90451d78ec0e1a4f77c25eaba381e910c440a5a2bbca2e58af10045e2bcf95ea9170e0fb248cd0d3690c848c532bd695f810c600c5f203ea37c81c560728073f01d180cd4c25e43300331c0e9486fa07150393c0e640c7325d581378155ec0a8139d0a121f9b95f101f5ea483422512ca80d488d4a469b834e81afe06d0037103698af940584063982c4d1ebc85600c1638679ac712ec841c08f72429a032aabb75021518bc0caa203ea37c81c4c0e2b072581ca00e680e8a03a30267c0cd4c25e44e72331c0e9486fa0715013790a044b45155f0a1215aa831cc7af55ea196235e82af4cce6aaf410fb25a6d231cc1ebc8a0f2914148b07d7c215c98e0d78f45c383ec922ca119a1a6d309790c8487464747237c80df4407d47351f19a588931b81f5e8fb248b28d3690c71023a0cd88a9e02a90451d78ec0e16470d219a919ac8df2037f01d041d2e06425378064183c635dd8974f5c960b84577225d613c9a10dd31b80b903eca7fe24c6fa23f08ef02da21cd11cd48e6b46f901be80dfc0e3b072903a380e44e6760bd8866c6b75a17e0188e0c4e0627818a019ec0cf7076583b381dfc078003e803ee81fc407fa067795d2914b40a5b03d435c443c855d190c4407a8421a5120ab9221708ae4e079045cd82e681fb485a126371445c98e007a8673510e081f9e8c7e42d101d050e848e8646f901be81bee06f8072b839881ce40e2e1027090019e80274a0b420b930433cbb7ab8601e41ae3c8506028615ba83d4431f90e828e8646f9037dc0df00e5b2b882215c0b424bb74b3681ea114275baa2f0a05c6043381686162c2438adf81bad07ed35bfc18fc87414743237c81bee06f8070b03848f23414180a184f830f5108572b7ba14180a184b700f510c7e43a0a37c80df0170f1026081380f5085a1288ba284c170f2e260aed5b5e10cd2dc27d5a3ff196251b2d4d830e2b4f0940a586d7a1b611a6e0d3a06df42c78695034ac0a900a93054b0e749e4645e112003219208028490433634448a70c85c22a541535cad4288d3023502358127c093f07850205810340937077b217181db68a5b24dd955143018891a422f01548937a087e43110f1e9376826b243a323a391be406fa039b0395c1cd40e9a2b532e42c19f492bc063f22c6816362d9a0bd896f14569a4ad00c0831faace08a5a05298296caa5a56772b3c02dacacf2d6942b4a8d4aeb49c17187934171878f55a310b8c078e078f81e280ea45676a24105c603c703c7c0f1448f94789a284c0b420434252c323ec161655b653db21b891a6e06a40463a9a3a4724171a5ce417183a8c171878bc215c9c1c05c6078f154e4168ed3460920866c6aeea12880a5c0a630299029980eb40eb703e503e781f4407d407d50127019e40f9b45c3017181e2cd626442b815e80af00af305eba335d08bc0434263823d191a6c869c469da34fd0c440d37069d01a780d401bd40bea065819698367746e5837381bce0dca03e0a284838688c632b0ca39cd1be40e2b03a304c8913a49fd6433521340130c0c9206598307817ce8c064535018a837e48a7e0ced55f407a321888978a1bd40bea12d306ceea04e0509070d118c6560a02f6248e17ac0b54643a4237c80be80dfa038a038bc264489d25bfb82668abec137a080285ec4739a1ce91be406fa0713038ac0e8c0e2a0991227493fac86120653957e0133e88133509101b4265020f80b44762a0b420a1325c3323ecabd08c2b1db4b56d80e7487c1437d0391de01d2d306cee87c16adb29ed90dc48d37035201688118ed5b10f9905ec433635729190c06460647033cc1dac0fea0669a17180e8c8f2646f9078d90df0204e03d52284e9eb412410cd8d57c42e7017400ba205d2076301d900f9c07da07f183fac1fae85c6078f21684ab580f4e4509cf519d1e323de4dac1b891a6e06a491cd16d991c90401448f2123911dd2d3a0c444b7507c526f50409c5594091c356190e90cc7046fd034d91a768e2f0509034dc0d3c27421bfb836381bce0f7747b1a5a1e443410051ce6873a46f901be81c5607340737027492644d5870208a10a8f6d4d3d8200c48e10e908dfa0717828484e8437f707bba3d8d14d52ed2aa9e55642ab803d4c0ea807a207a783d2d0b8c0f0f68e6a215e5c3c18889a9e3d616a96856e06cee8b3b02e301d440f1c0f1f03c53d798200a124110fe08870222022281d6c0ebb076381d980ed4040c049d81d851d5485c6031101d49375a8a12042bbbcd84df1551d10fe0eb603b301da80b4204347875552c2a96d53e8749a3a591be40df703a3039d876d248920b8c075103c703c7c0f1554be76d28e73473b21cf11be40df7037f01c100e180dfb856d05a1021a3ac982e3079285eba335d121c551045f30321c19160ce6067383b480fdc845e2a6d810d093763b550509816840f68c85c1d67235291a740d87259f01ef996ba8a9a78a154db048fa335d086849bb2a6faed54142454e8452f0297c14c40eb307c903e7c9ee68f5a545c0eda50b420e73473b239dd51868df206fb837e81a6c8e3f039401d180e180e96071f034dc96be516806b783db978fe1f0217ae8cd76a70a17c80ce80eca02d0c84e82d09364e4df41d800fd80f9a02d0cbc6854f0154841bc3b6978e1046603a801dd00ef80f0703bd217181db48a5b1dae126eca9943b55a9910a9e02a93c40aa5c2eda51ce68e76473ba37c81bee0dfa071f81ca00e8c070c074b038f8a2d04b5f3d0d12244c2701d191d1c8e8f4bfe837c80df40df7071d81c801ca638a60f432ec211216ed5a0800891f428302aac0a9c055105538285c0a180a16050d15215081004660467011a00ea0077403be01df81e0c0f0703bd23b7d0b8c0434076d326ec96ba0ee345350261c144cb2f959178d8685eba335da8d08be606430321c19160ce6067383b480ed4078403ea03fac0fdc8f5343da21718086805a103c92ad5493763ace65ae835290f7c8d3a06c3cb3eaa02951250b9c0762076383be81f3c0fb303f803fa81fac87a647b121718086805a103c7248919376074665ae837c81c760a1e195232d300d3c07c446a58134470f8eb3a0800891f42e313d449ee6540929eb150bd10fe04400220811080eb4076043aa21d45086849bb023032d741a948eae469d029a8130e0d7a13bd541407a383d3c1e8c0eaa07a5a3cfd1e1e85a10cbaa48919376085703a332d747e6e39cc46f901e810d4c8e3b0535034f8143c0d9225a6063203d0c10d0a7b8540a29c732dc108008bd74559015681d772cae0f952dc21d3e0eef077f93d243b8430ac0c3c53fc474f83ba81dde0efa077f93d24cb8c17189ea253e643b103b1c1f3c0fb303f803fa81fac87a643c723d8908683b6942d0926ec1ce68df2038001d189474ec26a7ac53df29f034f8408694f761d6d4f7a1d554f7a10fe05a1a7a353d945eba17c80b43213e0b4253d1475dcb70876983e9c0fc20ff327a487aa848faeda51ce6873a473ba37c80df40dfa03800383c1c4c0e3f03a30391c1c7c53b5424c01d681d94076043aa21d451d56d38a2513128e81d5c99c40eb153b0429701f281f444f491e8d091f466bb4e28a71cd3a6452f029881f240f9f13e587a2a9d103d2d0fb007ec96e113a9606012ddc143c539107a383d3c1e7e87a05f9b8e73178060a6a035321e851a7c0a7b37e732f125b832cf43dc43c5c1e3e0f0f43c54b97842b810d01e9695a91e1f52162982a215ca6ee8aab0553814300f540f4e07a303aa80ee00f4b443394454787c19b1a6de8cf307ef21ea90c440a5a0433d25aa9b3211980ee8077c03bd23b7d0c440a5a1e533ffba9a994d010b9c0ec603b203bec0f9c07da07f183fac1e9c8622052d0219c98e0cb11078f21f990b451ad60a5c075a075b83bac0f940f9e07d101f501f368f46431102968a68a08671e2d0b9a1b3bb31c1962205a20f99533243110eda532e899710755039d91bee070c043392e701e1e8b9a08a393a9a996a2968a6588e9f077d532783d35324852d14c99794c076007eb0168698a54c910b4338ca0b42531c443f83a7c0ec08754452d0fc45ffe54c6910cf2e72a62807a2075501dc01e96bca6a60f530e448714c3c794c07618b9952171ded3fea298514c2510ce3b6e10ce1d4aa60e08671e3708671f9c3ffaa97a21d701d760776077781f280fb407e003f081f611e8e8622052d014307e2205a121490f1782002247da5ae846604670233c125c092f03a801dd00ef8077e078303c1c0ef48edf4311029680a183f11076d212211aa68d37037905a1c0b90367742d1406985eba335da58a8c8606730339c0ed4078403ea03fac0bdc07ee47a9a188814b4050c02d08fc45f9554ad8a55e852e075b03ba80f9c0fa707cd21e890c440a5a0286016847e224bb70f150e9f076303b4c0ea88a5a0286016866c9c11780b424bb721c112e70a44c529d078da3d2d0fd80fd6077b01d841f360fde0cba13b147d5c3f2aa4c007aa07a783d181d54077003d303c3d17345266461b8eda51ce6873a473b239dd0e7895a946f901be81bee0dfa037f0383c1c360e3f039401d180e980e2a071d01d380e18071a074b038f81bf611471ccd12d7c1e7e87a0450790ce473988a6a035221a991a6e0d3e06ad036e80de406e025b2b9d29b3ba16881e94bead290d8ecec79fc1888a4b4524c476383be81f3d48620bd8866c4323032380cf40ed6078503c9919a48b9a03a3260551be406f8409d04014248348f8a4648887022202228094007660206024ec0ea48b9a05093bcd8200a124111a608d6049f03bfc126e0edb45cd09ac97d5c05a21de7522f47d10fc4478fd48b0a4523f117d650a12290d2fcde29c4fab83e65221d96545a1e0b9c0764077d83f8c0fec0f4e478f218888d6a85a21f5707e68507b4d685090fcde4514fc4671942e6a656c335d137c520f433a033a81d94077e9f37091f466bb47650a5c0a5f053103acc1d6c0ee7077503e480f9c0fa607d383e690868040042d08284c95e6cbb70615830dc76d2878a61c1039cd0e748e76439e2296c17340df2037d037dc0dfc15a947078386c0e50074c0715038e80e9c070c038d03a581bf611471ccd03d69517829cd16230812a8ea23b180ef807da07f5d11782d0947390eb4077403e501f5288bd446e8e654459b2041001123ed191428302aac0aa20aa7050b82858086851ac420402338092c0750078303c1c0ef4b01518e123b691856061e1db4a2e681ce693a946f9038981c7e40c025bbd16aa8d521d728c3c335da3428ce6076901ed190b831c25d67230ae89ec1001123ed117422001104100c046143522352d1a6e069e037101b384f6c36cd184531468509810d0a248518928c3232181da60f07a22f075c03bb03ece43cc1001123ed1674467012581e0c077a58e12c05418563b69476d239cd1cec8e77452d82e681be40df706fd0383c1c7e072803a301c301c7c114725af83b8d14d4cbe67504ec2219aed137467303b480fdcaff54615830dc76d28e73439d239d90e788df2037d037dc0dfc0e0f070d81ca00e980e2a071d01d380e18071a074b037eca2700792452d82e68228e13a95ccd01ed10800a9cd289e823191154485c102506a446a5a34dc0d3c0d36878d225a80f30400448fb445d0880044104031017108c28a5706a52352d4f24b6cd0757234e80d3c0d9606b907f5c563c21fc0ea00ebb03b5511782844b709a5aaa89c152c27b691270466074f83bbc0f08043497b515a976d30b9a0dbaa4ea5db4c17b10cd88b4e2878232180c8c0c8e076983c1c1f4e07e107f503fcc170e4f9125ed01ea90c440a5a0286033490b420e8f6637037dc1d0c4e6a07e9a16880c828c7307b5228487e6f2e669f048c2b0311030dc0c3c3b694739a1ce91cec8e77439e237c80df40df706fd01bf81c1e0e56039801d041c740732073701c300e340e6706fd943191d660ee707c903e7c1f4c07a245c3810d0142605a116230c28481f8a1da50b50bd7466bb420517cc0c8703220322819160672067303b481e0c05ee02f80336c0ce00f5345c3810d00b4250840509942ac41d843340ae08a12c27141001123e8548054988970539a2a872846142540934c38e0409234d90d388d37069d01a901b3406cc046322bed595a15c2123e849105d59421d1a6e0dba1650817885e2017a2123ead3f42488b54d1a6e06a406d78b290463c2af856e692ad0afd507642e703b180ef807da07f183d39170e4bda6637a168663741001123ecfaa420401198119c08d2024b024bc0ea0077403bf0202c09280edf42d302e1c9aee0ef26802810d00b420a1316300c0541db48a5b08a394145842a376046cd21b391a6e069e0379036fdbaf42f5d0b44503c046333f240d4886a653c923b891a6e0d3e02b0831cc0dc406f203700c8f517ce8bd6434402ea8b27c229ca066d0250771231cc0c80b23d431802a2d105410050afccff206cda1b391a74069e1e3ca1b601b7e0b5a42f522e9c9fb140460802855e02b093f3417ac85ea45d382ea8177450061e3ca2e58a0220afb456b0167116fc863a048507854f7ec36690d9c8d37034f036e81a96349b4463a1a20088c32980b214ff419af0506055582a9c142c0c7b063d031dc1dc485a1021a0c05458c00eda67d913f25114e4fe478f3312c42ef12bf866ba15f91b348d9b4367234dc1a74069e037901b601b7e0b5a42f522ea8870c10059fae057e53c90366d118e8d3a022301b6016b48ba70f7ea10682b5410050abc056127e682f590bd48ba705dd07bf53c2c16721b7eb123434f027d9243c2f5d19ae88c643522352d0d4ca792469b81a781a7c056106bf836e80dc406ce037002f9d15f685ea53cb01838182e17ce0bc508af210a823191a96a792434f015840d9ca82a0800891f67d02203c08800441076501d51170e0a139ecb0cd767cc219d01e9e8b8705098168408691a2214253e420dc48dc7469b81a780dbc06ae58a305a198e34f8807a381e98170e05a1263713b1c98e103f2170e4f8547d9cf83a7c1a10d2435c10d25a7d3d210a0c054e02a882a9c0a180a16048fa2e1c9ee64f71424b03b7d0b42043463db07a2421a485ea7b6a3b481ea685a19eab0400448fb3d8d101e0440022083b280ea885a1021a3761a7b021fc00b433b9217aecf5a42f903d3d0b420434909d05a1263713b1c9ea8909e9d930434600d4f522638435fa79342a882e703b180ef807ce03ed03f8c1fd60f4e421a4b70a717a17089e7e85ce07f582e581e3c85a19b21330c080305a12799214b80eb4077403e503e781f4407d42637131c0976e0b961e2d4f25423303a7c1dd40eef077d03bfc0f084c6e263812edc172c3b6e80bc10029e32887f03a803ad81d760ec703b301da898dc4c7025db82e583a94335d9db04f102783a33a80efc0f4f421a0284d80341001123e880e049903b4898ec405c452d937843a8d3b909dfe877607c901f801e8ecec7021a4ec9848fb3bf1125d35969de04ee6277ba10d095e72f6a1e9487a22637131c0976e0f0f422f4c3f855f13b989dd407a22637131c2735410d095e64ec71513a7b8866ba339e6fd43bdc1f6607f414f921e990dbc8dbf469b81a781a6c06e203674e1184df029688b993a121a6e0d3698e105d4055f02c490da48da6469b834e80de40dbe0b43a482820033a205ebc36693bea4bba080285ec4336216888f9c408b139cb3aa10e828742421d037c80df4132244e9239cc1d260e6207458265c1076083704cd02fd996300c271926a7bf50d08bfc60802849042d111f38811634ce139cade64688a287703a0a1d09409c041146f901be8264489d24429039cc1d260e0607070395c1cc40e8b13428ad986488cb18023d2cfdd1f642ac815662bde144c9cc114754e32273d939c97ff83ffb043383c5c1e3e078a98e30bd7466ba2f9819ce0ed20783017b80be04df40f254e64078b81d441db40f1f03c5131b89cd2ccee97c30f1a5bb38284890a212ee8c150400448fa2f5d19ae866c6719a1020119c08cf046901258125c077e0405812219aee0d5346ab2355d1de48d37034f034f81a8c0d9703790352c1b7e0d9e0b438dd7817ac85ea51a8a2e9c1754044602d109ce50cec87414344017781be40e93067d231788b92855e6f41405c846b0762077b81fd2709c247d19aece0f42e702e78173e0762076383bdc1df40f9e07d981fc00fe80b8702d0817a10dbc8dbf469b81a781a6c06e20367138440f4c8a5a26a781e3980070a4a522c4c6f81e105a19c190f4644350f1685eba335d9be28be6067383b480ed40f0603c201f501fd605ee02f802e1c9bf20792452d9353c9ac83d4e121c4df407a9adab88126c7b6137c086707ffc0ce82002247d9ae2890e05c5136409bc48408046701df89bca8a5a9b910edf44350284d80ad37240800891f66ec2203c08800441076501d5110d4dd8a9ba28bd7466ba17c819d40f4f443540dca1492dab098dc04004431810b810d40f4710250a5a9b3d0400448fb3679119c08cf046901258125c077403bf0202c9b00cd77042b83bc909108d534355235591a6e0d3a034f035180de406d806a5836fc2d0e375e05eb217a946a28ba702d1011184e30340220458164119ac855e064905ae8200336591d3e0eea077783bfc98dc405e976f4d88442b90a49123e849803ad37db820023b180ef807ce03ed03f8c6b1ecc6e80bd4d80048fb36050930075a1ffe37db9ff542bc8433c29282002247d119c08d2049701dd00efc4d77265a8ef282ea02af8634e8b5a4b43a4af46d7c247d9ac48466024b024b80ea0077403be03b6914b60b8726a783b7d1426043463854d58452d92e711e2e0b8703a883c7c0f144c6e2637cbdaa63d226f89aa80b879a9d087f074f81d681d8c07515e334c9ba656133e99a784d4426a3135090f9c07da9a6f0eb6075dcd37877503bbe69bd34f978cc852e03e54d37878b81e2a69bc1d981dfe0fa207f18f19878fc124198dc4d2e449f024fc1db6ccee25f08bfe4779c1005092085ec668093461110e088b02500102899dc4be1075fa16884e302739604587c1d0e848cd6460581be81cae15aa08bc4cee25f0934451e2c87cc667da04e9e3303c690b4447ce1bcc8cfc44e72a72603a0a28481be44851071901c7025dc469b8be90764078f2813999dc4be103f32168a35d532b499424ce543ed03f8c98dc045e267784bb8142445388f0d0a967e6f040054c7122a8913a4c3925f593045152c4c172d0f4ce243b303e8a6514124198dc4c7f266ba12800ea4c8b604e93332c97c24cb21d7f04904336333010a640a67266592f840f9885a2050911b5d90ad1a8a531c48aa244e92fac98724c114695034ac0a900a93054b2724a64d932dd531c48aa244e930e497d64c11454b4851a5f083c690b4447ce04e9216888f9c2726204593200991532a42484124110ae4ca7449f024fe64c53284993e876607d103f8c99363c7e1d6c07ce993b4c6e263fcc70829701e29916c1322664689d2876da6031916c0e0f438524c8913a48df2037f039cc1d2532020802c8b8264021d191d248df2037f01be01c2c070a08a382479975a123a6fd817b21d760eef03e501f688b983c5e98d88b87263b0427a63ac10d03aa531cd08681e8a98e284341e9f4c6e1e5704009a5a0400869daa896107c2e1c98ca8ec603e701f681fc64bda1e9d0bd7466bb2f6008bc4c5643120312818960626067503b280ecc0eff07d110f9c78fd31490a5c075a25ed0f4682002247d9890887f02200110408840886024c03a7e5e452bcc988a8a1363db0f0f65ed1308d98724be207a52168814243f3709771083c8a711e0a08008bd7644e922a8531c0ad705dd92fac15ee8afb42b08158817ce8c120f7702049115608c6459722a581b5690a68431040065f2322749154298e25f5930450a900a93054b05a1d37e408c6437a222ac0d40081246afaa6e82002247d17aec20f210c322590dbc8dbe46dfa34dc1a74069e06ad01b401b560dae036c02c1c2d9e4bf34577815b015b40be7440922fe858fc05ae4230a11c13bac100117ae8af74b2b215881824081244559052855f07c490afc8a9612413220d96361b7a5ff20f4a5ff88fab497b28d2a06958152015260a9679190a1369b72a27910b040045eba2ac81566055a055b01d701d760eef07c901f280fb80f1747a3a4e61152cc7b61014092a6ecb0f9b97154bc203a903c5a009c12f808780490433626eb514c60532075b82abd32f026891ca705c685ad099704d90411853d86fca29f429a841c09e80462b0315cf6a421489ac42e4e5d3c1241151cb3fb04b5859a833622bfd0e588e5b4397237c81bee0dfa074983a180e909bd214b60a5a1e1f4b4b128d2b55234dbacea5cab2c5478742e1c0b8c05a103a901e3076d08a1603c42ad546c84eb3a11ded3660b8526fa170c4ac694b105a17875049043362298c14cc0f6f5a6db2d3c0b840f9b4477832a832c085185db4a784871fc23bc195428ce198e090b18920b7f8555926d08a3d23ec6548869e06a581ab80d9006dc06dfcb5b87ff83ce91a663cfa123e8cd756270a83c0bd4868c63df399d454d1f108655023be5574247d69b685a1124182e1c118e88c644490126912be095e0bcf0bd385c3b4db8485041182d228778663cb468248224d8095888bb058b8b36a58cbc038336233591a14053c4659223ac3b882d9a14d458d617160b8707e3a1f6114b63b69461b81ce91cee95a9437d037e81c7c05a11db421538142c0a6a741705a125350400448fa1bc91bce86f4469b81a780d4006a4069d8357c118c96d90463b23a024d434dc6d74149140f419aa0bd88c5b062f40a982d0b53f86550295c66b49b05241c1681ff8c219a586c19d919262f9e0800891f446703c181e16848a4509caf1876501df81e9e8ff645c7021981427219a19ae8bd649e285ea880723a4d1d2c8df206fb838ac1cec9d0a1e168b8e1db507a24509a8f386a9a355d0d58a3dc469b834f80d4006e206b98378c4f79238608028e9346f9038fc146685184419810451096042605e583a4d0e948e9646f901be81bee0734074f0391c1cdc071e256612b24143ebc770d35066c4341034185b5419b10d1c0d1b0b8305ec433623138189e0c5205f503fdd1fb4ca8e24c81289d11de0caa254b92ab91c1e87084385237c80df406fe071d81c801d25289a0802891a448f22428954a8df20380038fc65b021fa080286f8071d8104508343c56439021c890df406fe0747039ac19a685bc0b690a9e08a3af1d81c2c870c46f9037dc1c7e071e944d053402a902a6894d40f7a647d929e00f8c890b0663929f91c1e8df2071d83918143cf00e123488eb1936a37c80e00074694753bd4247b83d9978fe8c2b13db231f90dc48741469b837c80d48071c247188c68477832a80a7049f9470b21c312fe48df206fb81c001c1e0e26071f81d180e3c4a3a20600287c519417b10cd8c9e546270313c1d9c078007fba1e411fb48fcf46998296c94288df203800383c1c360e3f03a081d1818fc8c2b2516214d00aa40a9a251d01f1991f7279e0802890b0663865b912348cd3447702d7c10fc884e0213017010a4cb4d41cdf4a214386237dc0e3c4a2624ce0f7a8477832a819a6851846638a1f8200a1241228e16f5650b22428120e0916043f2251908307b9e123488ef93cd06f8070b038ec228e49e64477832a893f24a03028c2287d12160cc7048d2334d0e1486fe1d250490439021c850df40df70384038782dea891a647111488248214d014e409465f9b8241c12348e124385237dc0dfc0e860749031f919a68c2b066381f199324994a933a3dea93860f1a476d83c9d0ea40d331d64a2a6c0aa048f94529923ec1e26c9b564d5830ac4f6c86e246e5234dc0d4006a4069f816884e7288c7446321d050e84844606f901be80e380e378e47040164d6210380ed88d33052dbc3a8380326e6431c383d78da8df20739bb6986f901c0043f526add1e438590e188e1a46f9037dc0dfc0741073b2484a4cec99186b7a1ae11ae4ba3e069b834e80d3c19af46db836fc14d6053602ec084705e9d2640123e8a6a132ba261c0d3c09c64f452352c0d5c3a17335f3a3e335f498653db21b891b8e8dca469b81a780d4006a40357034fe249c10050bd8866c42e101718170e496a45f901918191c0648078502fac1fbc8ffe479323df91a6648f904778334d1d1c9815437d0389c0e4032db44198a3282d0810050bd8c9364699923e492948ab7055d81de00f188fb247b9223bc195405b4439a239a91cd68df2037d01bf81c2c0e3b039b03a4c1d360e52074701c88228e3914733b04015db421178102c081a076da3bd90ee48ef342d10a221659c0c371db4ac8281ce68df203800383c10fc79ce0fc807ea47bfa3c9d0f0c0fdf42d10295811de491f2492235bd1ae48d37034f034d81ab40d4b892704e24268124804cc03dae18e7243e08028aa605570403930b28e93474b283251be40df704850383c1c7e0df6038f0f158208d24144ca407c8448582a184192347a123f2451c1be50c260c60053803202cb001d0ca3e748a3837dc12140e12123516875b208de7852b8296c78941001123e8d6f46b92e8f81a6e069e0cd7a34d81ab40d4b053581269118e88c6422a0112040945b64118e84483eff08a714150bb37323488a09c5040142f63230013a484e84a46123411be406f8038a0dfdc4e760411426f220ec0c2816061c1e0734039c0247912f409770bf7b4b88477923004e8486f846fb237c81bee0e0f038648ba8715a38bd1be40dfa070b0384c228e247a0b443ebe1cec95a732f10e2b4717238bd1be40df706fd039cc1d260e8603a4045003faa31fa1b3486ce469b81a781b7f21c243b80afb456d453d8ae0883b0790243342395484883712371d1a6e069e036f01ab81bcea83e25dc420f210ac0f085ebaa89c7fe22a3e05eb217a9426a8d3706cd2a3785eba19a17904333e2b83172214f6ca8625dc42cd81e10bd7455f02bdd15ae056c11a482f9d17f4bcba8a7015c18d4707e090d70cd7611721b791a6e486f466d121a9177c57960b3d0b1e19ae86f211fb232d833b4168619ec2ea80c9415dd17a50c9717cf20ec1e40c680a4308401838032150380c1609160c8ae72d910eb3147987a295aa87b4a29c10cd08e544849434f3c8882a402a4dce9437c81bf40e73380307927e6f07fe7e6f0a1605eba335d0c480c4a0313450e835715bc8248217b10cd8c82c42990299c1d6e0eeb079783e580fa80faa2417216908dae0f9b42b202b88171e0aff43962396d1be40df7073983a18bf451db058103d1a0b4405ec433631fa517e40bf3064301918191c0c8f067983b581e1447fa640821a998d360d3e07ef21b80171e0564057102f5915fe8ba7072d2b11c2d951ff10e828e8646f9037dc0df00e16072d83a3c900a46801e4d170f08a3919dc5fe20fde47ff31ff48db61eaa0a5919e63be43ace1ed52c08216b11a8c0f548f2647ff214b019a487464749237c80dfc06f8070b01c28409c114778f3040142f631f3112fe04c0026083cd81e7647db160410b580f288f0e63e747cfa3eab1a6c1e668b8f02b202b8a3ddc2319114e3ace0795277c93f908fc20a58273a1c56c0891c5d040142f631e4d156e055c055d83edc0fc40817040d817d817de47b863cd31a6c1f648b8f057fa1cb18112396e8122c2d623518d2a40f1887e4604591e698d360fb2612f22e68810ab4da48cd03a4d0e94866a4655031cc0c848df2037d0331c0c600e260715838a809bc099f139d08c644539124d759c40b047af22ee95b651e240aec478d23c711c923c648d503a951a0076dd1db058103fe11e1f090e23b311e090ec80efb07f591db219f51dac8ef8878423518b0208ece1e1a17ae8cd763b611dbd190e064406450322c0bdc05f0066d819c05fb43d4e581046a323b38f5684df46d683b511a8c5810076c4cb1ac83824831c948ea684a103b50a1e450ee273943a0a1d091d0c8df2037d037dc1cc60e730749839881c5d1c6e0920866c6395a17400ba205d205d303fac1274474207a731cf51a96869e1e4403fbd14b71cd210f4052c135c119388e6e08c65d670229c1ec68c73235d9df2a34d83f5d171e5f861fdec6ba05cd91ad52e1e2737234d877c8759c3d8e50ef1ca21bbc95bf0de1170f237f27398bad849a83c246fda340079284538f1640f108c730505a883109a0063065450401424831bfd110e0444044591c080ed8c70803b0b1a6c8e12852c043d04c892dd88bba20584493a36d8eaa82f6217300ac80aff4f83a2b8c88ec296c173627194ddf170f02e527378200a124111a608d6049f89ce58116074143a123a191be406fa06fb839cc1d260e6a070911a001db6c6da03b831b790b98056415b202d990b68878645d3832483bb8d34e1decab7503c329ef1323414b010f405ca3019469b8d454688234a91b498b6917720920866c635a11a590ba20ba607f591a8c85ac45c807f7a3c790fcc8d3302d111ad58d3608c644538eb381ec68c730320a5c3059bc1be1640a8df2063701d04320d1a907ebc12410cd88532053381f5085ac45c8078b21f310b4446a303eb234cc8d44c69b07cda2e49b3bd15862c542319114e469e1d670f5b8639828293f9019060d4886a6469b834f80dc08a468d0d1a520fc10cf617ae8cd7633fa321c191445b403ff31a2c46a81e4a8d12af2e8c413f110fdd0bd742f9453685ebb1a0d17cd15ee867b15ee14d40a7b37ef1f843e514647633b221e8168c34ce08a381728bc95193a3304159143dcfab8168c33f10b36919ad8c9c0f1a4fc20d2d81f94c0b73e514660078d27e108926bace205823d7d17741df24b79278483a0ca1e44e72874143a123a194ed40df2037d037dc1ce60e27071704c8913a4a73f0b468267d1596160246a687414743237c81bee0e73071723d69f57118dd0d4886a6469b834f81ab406f2037002f590bd4aa2422da118d18c4446330fd508c64463a111a319516d23074fc447e5516d008008bd75242a223c1024c49361ff010840d5c8af7434f0157817f61656430445da82d10b20e2d843f490b4433f1139ca81380e828e8646f9037dc1ce60e2e1bfb89d2813a484e844c309cec09a073367f7ca35403c908da50b4433f1139ca1d051d0c8df206fb838c80e380e7307170de648be886a44353234dc1a7c06e0144402f590bd4a26b1e3708c64463a229c088c040045eba13a88926c3fe04478eb380d5c881243c421a78107c04211bfba8fc12caca2d7057ba26cc17b5176a14b4052c7f7d449346ad234dc0d9406de0563a2f59174e16ee4344117388b968da68b9607ea45cb3d49994c01688680416420800891f4fe0917057d5a08c64b6cc581820022f5d1024844802b00231d15ee857e43522f6000c140d3706cb8570834b092002b8245388b4f05a219f889ce50e828e8646f9037dc1ce60e2e8ad9040045eba335d8ac2458a4322032280ce0458d04632231d8926888f06ad2356d10248d37069d010841156083f036f01b681b760b731a4d85ea86a5a1a780de089be682e248542bf2352d0d3c06f005eba2f9d0c0019a208420454057ba12693d3ac5861a74377e0d280aaa069984039490015c10749a3a591be40df70715837d81cec33ed229c02f5d8ab685f022b08fef9409c37f704e929d082644a73b8a870bd7430b0921515f68d4b460d216185ebb1555409c3fbe51aa01e4a2a5c2f5d6fee09d253a104c89130c04d0139d873348a868be75a0b892150afc8d4b430001a780de019a20f908f7f47b5a29ec14d41bf7759d040045eba204917ceb417541b06e250750dc785eba335d1ffe0be306238189018940c4b031301d981dfe0f3707d103eec1fc607f847f982f6c17be066e067110b5887040f1f61f3a26f80a5844852286a40391d268e9646f9037dc1c560df6073b0813867da37f721f787b2820023ffc89aa44ed4352235291a9686a6469b834e80d3c0d3e069b035681af406ce06e901b801024ab7107e725d6c8900869607fb230d80b44062202bf2ad900ac41fb21724f506118c88c7445382248123ec4d7024d211580f648c7304eb9124d2dbe220c507623f391be4069602d101d041fec86220c8304004ba886ae8200220f8080444cb434b03fd90c44448342a902e59e38492002b8209d721f781ec989208d3706ad1124d1a948d4b4353234e80d3c0d3e06b5035e81b6e06f0037002f59174e175b2257a112813c484f04535099287e721005123e849a42ec2256818e605a219f8881380822c49e4615818880afc8ff645a9866882482d3380c82914704a321d094ee6844e023a01be80a685a8a123e88c761ff15da83520a345118c96df06158229c1f9c8c7302d108831261c190614f40a9f88fd0ff6431102e59e564247d5f2e126a1ffe43ef03d922a2c150c0f8b621ba1a5815260ff64311111591a6c869c469da34dc1a74069e035201af01b3406de06e78351c0d9806ae0463a5b7c186c088f044903f390afc8afb54688b4d453ec34c5139ca81393b9c1001123ec44904632231d87fc088f04490204909348421035721a78b2b410010d488d4a46a5a34dc1a74069e06c501bb81af4165644f12223c1024884702b702118197628fe0800a4800ae090fe914d40a6e03de3107d185633ed5242a15f915f6bfda035221fb11a6e284b02b101b041b140812450d8211851d5106d1a6e06a40b6fc40382002247d1ab406b603608362809348a1b21ff235290d4c8d3a069f035a81af406e002f5212b8147489ae42010264809e0844a07e721688817e34c51027274a820022319118e84547595054c53d9236391b248d93469b834f80d400d5a035301b84ae1cad54759c86a446a5234dc1a74240646bd175b87a7a284c63da8c2b15c92eda50c3c0c3706998296c1ce6873a473b239dd1be406fa06fb837e81c7e07100715038e80e9c070c038d03a581c7c114721e189200490a8d4b434f01001539a2b4210250490433621520152629cd154390e3d153443ac02750cbc587060a73053901ec919f4894646390282937ae2649425b0ca504ddc247d0920866c429d029d8128c8cfa44ad0126957800fce431810e700f648c7202d1240d82002a2f010248d36434e234dc1a7406a403600231954e008a7196a0f8ba1c520de95a1211500d3c0d4b118d049043362cbc5870607b2454582a19c84cad55461c100117ae8cd747ff814180aac054e02a882a9c86cc85f20312031280c4c0674067501fe10a180a1607a7a1ec956aa2b631d67220490d4888aa069bb2c587ff90d7d1e5c0798079d2143058101e5285e6850c050b10d4086b0852e03e8434da19e902448672433e160401ea00f540f4686650cd7467583ece154c247d19aec344452f0297c14c40f9203d12b11946650cf481224339219f10cc958101eaa58103d3a08008bd7455902acd7ff41520152639d216300e73079fc35bd2b7e35ca8610ac080787a3cfd739886a44353234dc1a7c0d5a037901b80172c0bd642f52a8a844d60f4a47a5a168886263b69157b048e10e8c8e8e46f901be81d260e9b074d177e8336239cd0e748e7646f901be81bee074c03a703a59e3c4383c48d4b0201e7e8f565ce62570441d806a446a521a991a6e0d3a069f035680dc40db70370083e4682e0bd642f5303f216d43ffc1f460fbe07f30b0201ea4850a07b3aad54759cbf370352235290d4c8d37069d034f81ab406f206db81b8017ac85ea5515089ac68e10b622b70813a2baef25e172cf2a61ffe090e216283e8c1f7c0fe603fc358f84e929a1427442f5d544e0abe106ba2bdd0bf901561ab406f2541f42b1215a90af0857c358f47dd01f861494311c1fe70a4a0a5c07d007d3c28d879781e700f3d0a36168e9d820f340f9e07f103faa1224335d0a0c050c050b10aa119d60fb303f80b0203d350a8c85408f2e079b8b1dc3ca43e480fb8160780b50bd7466bb0a550c4c0cea11aa21ec91e9eab5502a402a4d461d0a4d1f27062658ef0252851a852e03e503e781f44d63e080285ec6122225fc098004c2079701e600f340f36079b903241e66c26d434a01a580a900a960b43ad39481c0ac60079f21bc91e568c2b03ca234dc0b90052a06a988f75a6cd09711856422a210681e511e7c8a5a04e7234cc1c568e2f46f9037e81d26074803362172089cd08c41e7c85c8069988880479434f2079921688849c0794431102968811709361426b1de2334066a466b2190532c88caa063983cad7b023caa846a8fb314f921b791b7e86e0469b81a781a7c0d3606ab01a981226848a4509165da113a1f380fb40fe36b1f0bd7466bad1b51cfc2f590bd48baa05d5b2d793db2b1dd152c8f2a08008bd7610da2ac815660f9203ee02bdd1b348d37037905a1e02d5082d1dd40eff6b1f0bd642f522efe06441b891b8e8d37034f01b781bcedd7a1a76900f58ad069611e53417848fa335d81cc8a5e052f814c014c40eb607c983e7c124e092b066f8338c7f6e8694034b02a581f56c18944df0188814b4418507cd3078c17aea255469b234dc0d4806bc03650366859c2057e4b6f82b1d0c040bfe13bf0bd760e5a34d91a7e8d37035001a901aa60d860365036681b94048a56708ca69839c0af7430502f9d17f405fe144f0bd745fd85b7d0ef506a508008bd76096906e0102485601670a112015ee8d370463a18280dc40d4a45f3a34e80bfc05fc4f450bd75659b04181a6e0af746bf836280dc40bfb05f3a9ecc182c0c122074027e87ad4100117aec12d20cc82bdd17f6419c040922b1d1b2c8d3a06a501aa9658410010828082b59cd040045ebb04180c1408125670a34dc0dc40be742ff017f08318a7a30d550913424529e90b2ec1e89588c28f34615c07984df0188882c08d36434e234fd1a6e0d3a035001a901aa606b4035e036680dbc06ea06dd83728091488de046f83ffc118cc16b20b2903c82bf41750157c05e8570782bdd164e178a17aec0f5430502f9d0bfc9de217aec12707cba8955825a414246a9a1aa91aac8d37069d01a781b1406e206bd0352c82940af7430502f9d0bfc05fc47f3040045eba15840ac40be74409230580b44a2560800891342452597511bc06a446a5a1a9910248d37034f034f8108c06d006d5836e80dc00af74583816a8820617a20d9c8d9e434f034f81a960d573e5105d4055f0895517aec111057ba36691b368d9e469b834e81a7c0dae036c037681aae048a53b70237c16962b7345fd0c9e85eba182808008bd760830204911bc04480e16a231d0bfc77b60800842104231852820022f5d108c083f023f0595981a8178a0800c0f042bf21b890ac40d371468881287ff82bdd56d6056104c92ff8820022f5d0afc8afb42b10158410248ade17cf07c0426c3fb6a071a34cdfde42d29986d0371fde42d28662ccfb61a540d2b054982a5a03743328814640d6204a302691857024a137c40d36b1f0c1220a50bd747ff82f6c17be07ec51aa22a5844b4225c53b20c36a05bc0c782f016ee8fd987ef8091492ee05eb223780b54bf6e68f610060cd88e73473b237c81bee0741074b040d83214354d1aac8d37034f01bc81b7e168745230d5a46afa34dc0d4006de037a05a1c2f54c9345fb417b1181409e718c50e2b4b618e2e85a71025c813489be1ac7a2f5d17b6fcce0a70099313d54091204a2284d8e1430ac0c4440921ff0a2a591aa4284d12e43eec0f488a135811066c467d22ec9a5141d191d1e8df206fb83a4c1d0cd2260b90119a1a6d233590c848746462f037c80cd8873607498791067d41001506209c642712c7b91aae8d3e06cf02bed0afc884758130cd7433b26fc80de48d374f6b0bd7466bb015117cc0ce6067383b481e0c079247e922cfd1b04218c085c204a123e84986fb7040045eba2ac815660f922c77060a17cf0400448fb011d119c08cf076d23bc912248b3f06ab21a781a963ffb2dbf091f466bb00ed173c0b9f03b101e391f968bd2459f81b818006845e19aec033467503b281e3e8fce459f8ffea004c1001123ec01644078110008840498074f83a980eb40ebe459f8fff06fb68a5a052b81d511d5c850805350261c13bc86bc46bd234dc1a7406e2035c09ed84e3500441f2e0fae46d30622052d3ca5a00722cfc7fd4fede801885a07ff5400a059fbfdc82d007e10b6fc88145f3c1930192cd2ca0cec8d1725af0400477b83ecc53e486de4431810b8d974219c3a8c219c76d4100110ce0f1f03c903c5c1e348862042d820491a6c8d3b469b81a780dbc06ae06f3aa2a8433878a87d9bfcd87650247d12640ed2076ba3af90d2c86f61ea60f4f03d303d1c1dbed4fe1db4078e7d65066c4739a39d91cee8df206fb837e81c7e070c074b038f819f4865671db0ef703f801fd01fdca9f250f58fcb8248219b115340a9e02a202a1c19f48946462f3400878583c9d3f8e8d52123e849603bf0868077942848f9ac1005123e85ec466ba33287e223f8e452f029887d3e8e9343a523a591be406fa06fb838ac0e8207460723837d80e3c0e76027422739130c08331ec281045143c084b0525a291d198c0a8605fb23d6918140a0f1f0c06429f890f9907d4e3e9b5fb9afd100ec40ef707d98a7c90dbc86e04509034dc1a7c0d3603530eb38118c8f62445382a1843f6a34602e40fba01be4f5820800891f5faa21020119c08cf03bf03c18100e0eda42442354d0d548d57469b834e81a7c06e206cb036787e240bd75f320fa6d17ee3f1045f3a2c2c158e0af74305057e820022f5d7e243e641f4da2fdc7e8e8ab2055981d700fb807e00b210f179f950df6c7e66fce60cd889960317027391c5c8df70743031f918e606380f7a235d9f8821721bf0434a81a5605480549bc8d820022f5d1ffe2354454b0581d44b40bdf1f90225c820022f5d1ffe0ed202f801e4946a88a96112e28968186c8dcf4374237491ba68d37069d01a781a7c0d5a06a78352c1aae2344457b05c835c10b9a795504014248219b17dd404e84715a1c591c5c8e2f46f901be81bee0dfa037c037fc1c2c0e7a074d0394c1d0c07480669233590cc20cfa462d031f90c848b2f05998f78c181e899a0208a21590a4404861a0189469f340fb59f6ac10050b901e3a4663856e00e8c874846f9037e81c760e46071782739106604cc0208a28781096292e1734f19a0800891f5f6622338119e0eda4779212212c5c5b7e17ae8fff1f592fb191da405f06b3937db11aa22a582c0e8fce45eba335d6a7e8624031305b7d08940d4a46a5a34e80d3c0d7a03670278915268d021e3e079203a883c692dbe86a44353234dc1a7c0d5a037934d582e10f2a80b8c0f1f03c901d441db4078e70cb3e3a42e10f2a80b8c1e2a0bd8be920274238ad1c5e8df206fd039cc0e90f60a7c3e04014248217b10cd886f8070b038ec1c8c0e73073d8872017ec8cc61a0e23a390e9086fa06fd038180e1c0e9a0717827391066041144270212c1854a2314525a18d815340a9e0543828790a2c0cfa5c8582519132605da2ed7040045eba2acc1f6659260802866c465501948194e0cfa43308151043f28df20380038981c56072803a3013a1139c866a4fa6820cc1734099f5f2301045087c901b5a612119046e289e7155f040142f622138109605264723a1c910df40dfa039d01cf83b9a4382123e8cd74336229780a600a62075983b9c1f243e2746550194819f4866102a2087e51be4074602e4066a9f11013a11c5e8dfa03a43e1d8fa68ddb07c388df203a30331c66941be01ce6204e1f0b078a82d1078b07cbc17b10cd8bdbd05fb2329c7c088e8f43a4237dc1bf40e860717813a1139c84cc06050f72c207031fa0cd891fe46692f65c0cc20cfa462d0f76809d08e2b438b238b91be406fa06fb81be01bfe0e16073d03a681d0c21ce463f2168818e60b33059783e5d1eb48a0f1ef18303d130c78b20802849042d802b481a1e8411453b82159090c251a0802bdcb04e7238ad0e2c8df2037d039e81d340c0f42d808b5d1a1e884b054d1ea48200a261813340a120f1603e5d0b440bb210e7258b568108741442582a68f52c10010802866c46630f68c19a48c920655019481edc8cfa42a20b3b943f2846e06f901c001c5604e844e7220cc130c043e4513a20f8365c361a0802874643a4237c81bf406f8073d838bc47de84e844e722bada55417b10cd88cd65ec283349139c8661066301c5919f48bf6437d029cc18b40e7a074d0303d0b605f1e0bd88caa026606058669429a9a3e41a910d4c8d37069f035680de406e0589d2346091c21d211bf40e2f1eb92215de1d4274909d0a7421bfb89cec1424040042e303c491e268f171d64a1e2110b608620535029ed03dc171878dc17b11c56074604e9233590cd48606223d090e05c382e2c7aa80a127a9b0d33080723f7d1d2c985946fb837d90274f34516163d4507efaf19878da3c5e42a93c709e5503f1c79e63d3d439e256a50dfc0dfb409d3cbd442b8813910dc043a037c237cd1bec86fc46f901be81bee0dfa0707838fc1c960728073f01d040e20074e038603a581c7c11471e7c0f44d7a360aaf5e6a2f3e4207a20b51a6b0f6b833622a680a740a761a5c233e9178e06387957044a0b6fa35291a7406b006bd036981bb40dea1e7c82abd7a0407c84cde21758325e094e7943090b048d223ac6970b4e605e3825bd18fc8b330c850a7a73a505ec447787c4112348a9a79bb05ec429a0f321409c86f846fb21bf11bf68df206fb837e80dfc0e0f071f839f80e180e3e039e0451c798888ef048d2242c143e0a2e428c2264c0998065605fb231891b8c31f946f68c6e20373cce5e5503f1de6643f296fc03f7e79543cc243f52f30c2b521ebf0f5c89d0814d43dfe797c813a797aa04e5e3301fa90b44a1de080095a90dd687afc46bc9eb91bfb813a11ed6a73b03e4229ec73a41bf21d672218810b6204a78ccf2a62da27ac278ccd90278daf17a409c91661d2d0b9a6c810cca02e40d9dd2b70dfb6123e86a443532e7491a6e0d3e06ad01b80093484b017a7091f435221a9973a48d37069f035680dc0049a425805ea9ce9270d8463a5b6408907d2e1694c7c217aea7bc0f9c2d34d199e84e24300b2ed86a9a56fc6ab42f5d138c84e2536321319d1c4613891c42e58f214e42ddd24331c29341d191d1e8df206fb838581ca68362153c1147506f17fd8707a1c291be406fe073983a4c1d244aaa409c86f846fb237ed1be40df7037f01d04fd8c4a04091c890a094a04aa09554100109a208aa3e2d04014419020cc12348a2e44858a1f8477829c8788abb694739a39d91be40df7070781ca00e187c420920984e0a5305ff42290246a41bc3b69091c25ff41d1e91473de30401424822e1c0b8c3b6844438111011140ebb0763810280818093b03b0a1d4914243bcd44df0eff576d28e73439d239d91cee8df2037d037dc1bf407000707838fc0e50074603a6038a81c740e47074b038f878023bde42a9012f810fc3c094655023bc0a309ee2143f0eaf450f0ef8d151e19cc07592331c1216292a14f40a9a054f0e675df1c613824709bad4a5301d191d1e874846f9037dc1bf40714038e038ec1c8c0e530380821f9097c3bde453d02a6877c688ef0bea224690a40287e1d5eb2a4453501a780d906fb6155e85341dec83ac977a86742198e090b0525224691456287a14f632354268866bc2d0e84e259278de7875521888309c12384dd6aabd8294c0746474721d211be406fa06fd01c500e380e3b0723039381cf60e93074d838dc0e400e7f074d038bc76f007565dcc0ee881d648a1f053d8ee9c1d5ebb6a1a6b0bfe475fc19b111de3447067d21981a45c331c12160a4a562422879138e0caa0477828cd0aa4246a14f40a9a054f019b17712890b02a20246919f488ef1c8583abd14d40ebf5ce934d682f6219b1151c8cee0349031f90c82bb7b42fa0edf109e889c70575111f82d10c6282f622fd909bc822e0cd8a3ed453d02a6815160a86067d23ac9143e390b0bea03afd1d5ea48345351bf78af405ec848fa335d75928b9e05cf83ecc19bc078e47eb2ed700f4c8a1376b106220c27056e02ffadf8a137c3b5576670a8775bb05ec5d9da1878186e0bf64739a1ce91cec873c4ad4a37c80df40df7037f0383c1c36072803a6038a81c74074e038601c681d2c0dfb08a3b99a8c27048e1375aaaf603a3237c81d2637e070d1040047b12ec2d18560c3313db26138247086e246e5252982ffa0746474723a3d1a6e06a008a3837c80df40df70352036180dbc06ec069f838ec0e400e530463a231917a6864e1c53022a815260f7644092262c104c28aa75d63b081d6a07c486638242c75ee87464747a3a491be40df7037f038581c760e46072981c28228e0a4a4f880a1e82f62334d0cd48ca7061b82fd90e7495a9437d038a81c8e21fd0a4d05ec454f0eb500f888a8706638242c75ba3a824669a19a91d2c8ca7061ba211824821d191d248df2037f038580e1409464475891a82688138970f80d72434f0352c080088c74463222a8111e204a0bd8b8651c9da30ac0c3c0c3705fb239cd0e748e76473ba1cf11be406fa06fb837e80dfc070207078386c1c4c0e36071f81ca00e600738074501d180e9807100715038e81c8e0e4f0399039b80e9c070c038d0397c1d2c0e3e0733837ec7300ba14078b83c3d14263a5904eb01e2174e28a7a1d4103c4d09a204e246b7a66bd1a6e06c106c50ea101e248a1b0655028ed1966334e0a6c0a6b74fb066c42a20331c19f4865219a7091f466ba3c4d74788d6f469b835680de4049a433b225680d102a3a74d60a1e07892e9b033883c4e198ed2ba0920866c46550334d0cc00cc7067d2287c68920a731a23a28bd155e894f04790882408a21855133d09ef0200a12410cd8ba3f46550e3cd19a6855203300331c19f48a1f1a23a28bd129e08f204c302519082289c64f4522568107c0d6f469bb7f19d120f12853f014f9d1a42f5d4d8c84e24feb834fd09a806a006e50be7848fa35bd1ae48d37034f035681b740d4b06df81269118c88c744a58dfc517a688ab0bc5091f45350995d130e069e04e32352c0d5c0d7706bd866bd13a609de44490231912bc126a228e15a95ccd0e76d0a680a9a0f880284873c48a1e1d02a1eb90f70b9630ce207c29cff83d5d72c6266043db229eccd7c335d73dc1e6f04e327a2972c626711b28235bd335e888f044901eb11a6e1e59453f018a833b4e7a10a900a7b053f8261c64fcc98608009bf20cd78271909c4898b4ee90f3f4f880287872c607a1453d86fddce642abd14f4399d05090e7281e7e87a045350e7310d4886a6469b834f80de40d92335308c6422b16b49ce3279b80f708a6a531f04905cd78251911d6091a5c9fa242c17660a8e434401644736cb9b80fe48f5f93302c950cd7c3d5d0f6c8f735a6b2e35964a80c57337904014248219b10a8c090704b7025ac19f4891a43290e42c11dc0b0a0208a21382486863c031d0b378655023bc653c334e0920866c5cc802abd15160a8a067d225190bb408eb727f0401454d07bf008228832048d212410cd8b90404838242c09d4094644dd829dc4c9233ea080287d807a5a3c6d0b4c11470f212284c72c48534054d0e45064920a1e03dd2e5993df8041144c38d9410830041a0f452314c3dfa044a1f9507b05cb18c8947c3c242d91c410050cd88aaf453d0e52872a004114419020cc12348907048582a39143e0cee0330028b81964334e0802890a042702df90b808cc767f70490433622a2c15140a86067d22519143e0f875c828e4f43dd410053e0c12b214d419af4ca5066c5c8aa39cd0e748e76473ba9c991be406fa06fb837e80e500741074501d181c9e0e6e038603a581cce0cd64335261381e3685a608a3878e80cc00cc70f3b832c91a140d070557a31f918e60a8e448392b48bfeb8e68248219b115340a7205398e3ad128c8cfa448392bc85d90194929dc2a28143e0cfa44a3223a9a23c12410cd8b8fa454d02a2c15140cfa44a32194818be5db60920866c4557a14e814ec09464fb60cfa8336232a871da0aaf5c75a29ccf21c124115347c820920866c4557a29c814e687d60b2237e01c6383c6d1e2e0f1a4787a6ed02470874646f90284c1d263826063f2314c089424834ff8a5cf00d488d4a5c388ad541a6e0d3a06bf81b400dc40da602c2386788a38abd870eab677491c25298375a8746474723a3d1be406fa06fb838ec1d26072007298e1a0142438a61c572100117ae8ab202ad12709c560e29c7a54e29c1ebe8f7359522a895949ce205c50c32a83e2088ef17fb82a68f3842f5d19ae88c64352235291a6e0d3a069b035fc0da006e20379036980b083882079fa112870ce8c53062b8315818fc867645f3a318c165e059802a0027f9625009ab0f4327b670ff38711b218f3f9241a352d0d3c995e1a6c8d3f469b81a801ade0dca13db04e283ec03d2d1f948a136c8734d64352235291a6e0d3a06ad01b401b4c05846ffd0c7353ef058a4be338338311016446ed837e0097b8e1691cec984e06fb83c6d0e18dfa62ffa38571c2b0f1b88a3b7e7848fa6ed02470b7e203a323c5c1e348df2038e03a4c704c0c7e46298daa940e0078845078d3590d488d4a469b834e81a6c0d5a06bf81b400dc406f206d3016106ffc2926024d229fc0894040045eba335d1626858a42b002afc0bac081245f3a19d909ac0c6613fd0bd742f62335d0cd88c63031c031cc18dc0cfa43c422fd919f60a0f1a6b22fdc0d488d4a46a5a34dc1a74069e069b035681afe06d0037101b980de40da603670161017ce867642a00dff813fc8c1603070306c315215f2123e982c422b015800890049a45d70b128200a17b109d089d244d9826c8b44c1001123e8d3606ad271a9bb3b6be866b219a9184e5bbe228e204e32f1204e0f2124a041c1e929555a7204e08a39baa82d109ce56cee2726157b0f1b82002247d101e087f02200110408840886049903ae81d94080a0493024a86eca86221be121708170e05c603b021d452b70184e102717ed85eba335d1424378c075f211850d488d4a46a5a1a991a6e0d3a034f034f81b2e06f206bd036dc1aac06ce037005a1c17ac85ea5bceadd781754067642d101778590607514245216a815ee857e43050570866ba17610d000cff4ceb06300200a12410b4432ce139caddac673ea877044f82278128c96bd67c30cd74585811850d4886a6469b834f81afe06f2037005a1c49040bd642f521d810bac067643460345809fc05c808cd03aad2b70184e0639848e118fc87465b55237c80e388192168ed08a0b44339f444f822799d742d28662cd2220ea8b75345c38284c6eb411860afc856154150cd745eb217a917544b4e17ae86a446a5a9e491a6e069e02b0b6c483b021721ba641bc91bce8d37034f0371d859417b16df28c2b030f030dc17ec8e73473b237c81bee074103a303a586e2a8a131b7e05a1c0b2236cd466ba19b10b8c0b86023121a911a9686a6469b81a781a7c0d520360836281b740d720370023fc6e440cfa4344019d90bc4445219ae8cfb0329019d919a68cb3066381d6114fc09c64cde214790a22286e1d7c85a20509811890d488d4a469b834e81afe06f206bd0dc0d18c623cf4639879b50ca40cc719a70cd743202c8f518a60688033b229bd33ac1bc91a6e06a408c336774adc016881d7cb6ce03a8a6eb5142604624352235291a6e0d3a06bf81b880de40da605eba335d3768184e091c21d191be4071c1b69831f918a6206402c522c4d1d5685d6055f819d917ce8540063304fe86318166018e60b2f18941e6d82e302f5d1426046243522352d4f248d37034f02afc0dc40d72036702f9d4f6c313b15f721c81b5da31d9b5541005226c18030d55231f90e8c8c631aa3237c81d261e2544cd0d408208c3d4d10d41e4a0f44886a0f15040142f6219b16d22367a46f9039cc35548e8e43a421be81bf40e270735039fc1c5e09d253a10302818c4899f43290342c0838083b16d5040143362754c18be066a4d55239cd0e748e7646f901be81bee0e2b0e0021cc81cbe0e960274210a808500b0a067d2347c59d41d186bf6865219ad34ed1b18a25d8142604341b2fa17381d8c077c03e701f681fc60feb02d086ed00c84864146298d8fd1be40746066b232a86ca03dde6cba87744d2b05a1134aa14b80eb407ca07cf03e880fa835954cb026ed00c848c531952229a8130e069e06a5835dc1af606c806f3823193ed096870be609d39241a352d0d3cca92121c6eb60bd887360739848e11d1c86fa07350d8d10bd88c0703021c6785fb218400c225f960920866c5afb217380ba00ba6076301df00f9c07da07f183fac0cf00f4e44bb0d87510ae35140dda0d849affcd8596a28a04e078f217180b42160746c30a121b01ad8490b42d7e208029bb403212190518b635464739a37c81c56073003a3027493b26883702b40b1e83f3216806bf01bb403212d7ed1be40e73383505ec4715839f8e09481386a7e3c7a6b1a88571a7e2813812ec35d6048fa335d6bc235bd42970297814c42887134003e5d0c848a1202250920d18a69b360800891f44670233c0ee80eda5443817181de484884b17248382002247d088004410221022180eb40806144389a000b420ebe43212118514240c5306a5234e81ad40d7a06d3099d509e08a6a0f4e099285eba335d6b4e359542f9018901896067407d109c98510e268002d083f390c84864145090767154be074643d9237c8f8f42f5d19ae8fff05f3033980fa805ee02f801e49510e05c607e92284849068d4b434f089711ba430da4d2a87ca07cf03c590b4205c60b03a35484579950934aa10010a5c075a03ba01f281f3c0fa203ea03d1912ec350142d08d45014d40a120dda019090c828c5306318d57d10c4085b0409234d91a768d37034f01af01aee35674715a38bd1be40dfa073981d208c1413a113a484d004c30278d13be8892120b89d38200a17b16a7a07cc462d8d4fc1e2cb5464739a1ce91be406fa0707838ac0e8c0e2a0274227490cd49d9343090107010261ee445231a8482f62460917ec87484309037e81c5e13a20b8c1e0f480f044a10702920d56aa06a446a521a991a6e0d3a069f01a881ab406e20379035e80dc0352a15152171878b4100108028bd750702278d130c098f0264027491024982c05f3a38bd107c04d6056f010911bf40411447b0384c11dc7b920bd89d53066b219a969e88e7346f9038ac0e8204e844e9219090c8286120265018c018c6101b441f1dc19a7d83dbd195427424f110cd687a326958739a9c991be40f6f43a31951841d810705b349c012da45b86547c27b545eb217a91a6e84d60df08dfb46f901bf80e820746039e181989b3066c82a402a4c2d0e9bf2037921bd11a6e06a006a98357d0f04168560444668320c32a819ac97d0146505a03bf106e0545506fe1c950dc7037834c39a628d33869809d821c2c870c470d237c81bee06fe03a0839d81d2e873a1bec9fbf2bf327bc0cd10df64fdfa1c683822382d1be406fe037c03a4c0e88100e6445040148b4849085c79e14859fabf8842f23be84330f0e85eba335d0dc406f26833040142922292910a426ea1066104614b4052c029501f910f188f72425d348a83362d22519f48742462f01be81cc4163a123e895f0bc50cd746ef21bc16828b410469b81a780a800a7f06dd01bc81b7e05e21a250676831c2050834b346d9394066c93a80872069008df2038201d044eae9ed62d490e16074989d5d476e5a92141cd1221066267a1c2c8e174386237c80df40df703a081d381cec17740c810a6f0537017612064335d687aa1e7030b0333d0cd0b458032d032580cec86f246f3a34dc0d3c0d53069da1e0824822a68150e0d0f45db094685eba335d1ab486ae46afa34dc0d3c06a006ef0371c0de80ccf433423259a0d42ebc5e943179954c29ed9fac29cc194c14621c1e8e1246f9037dc1ce60e9307430cfb50e742f5d645c21e71a0b82f9d0c9819a2080288ea028c228b9122ea0cd44cb82ecc082284ac4427b2a788a3883793c848a7202dd02dd80b388917423b33eb99f6a74a999a8cc8c67da21ce4749a87b5996434cc0c44334a0c980676432d0be785eba18600c2c2f9e0de0b410434f025ccb8b4247d1bbc86f0469b81a781ab406c8096f117282f62cc6d17ec8742430317be8ee21e4583982cce073141005089c0bb60256220e8f7ec12410cd88d2604b70a8e8248225482284153137e406c84bb626ca86fda57e50dfc073c02f6230e998bc100509208e76439e237dc0dfc070c06fd81045116e251a0802849042f6219b10e8287424743a37c80df40dfa037c037fc1c2c0e320731839cc1d260e37039501045128c89d608070cf1118dc063805fb233e9132c78860802866c59dda154815340a76067d2c90917948f2e092085ec44f5226582cf40bf645758167112dc096604b502abd1394215a0802849046398ce850e828df2037c038580e38041144a3222dc13647e8218fe8c3a442d339219932cc6d0c80864246f9039d918e60c3f071b037dc479e871a4f4b040142f6219b10e82874246f901be80df00e16071901c701cc60e73074983a6c0e1c0e37072b839881d34334119a70cd7518e6336804f721328132c167a0208a2fd945b48a0b461d02a6c151623d4067d216411a1ea3d545b1856a8248219b11534053a053b0251919f4b24245e50349d16f61672080285ec4336227586568985504f5a33e909940996031c02f2808228bf64575859c8200acd2013ac32b444f5a22dcf50c10050920845c045d01045128c84ca65510401454f0154809ec89ee44eb213282cf40c7344550df2037d01d09993439cd1cec873c46f9037dc0dfc07040386037ed98e43a591d2e8df7037f037d81c34cc721ce60e930807331b83a0a1d111be406fe037c038581c1621c84ec105ec432021909183e0c3f17ed0e73473b21cf11be40df7037f01c100e180dfb10e42757841dab669950066c85eba335d0cd08ccf432603258196e0cba4bf7040045eba3a980edc0f2e03cc01e681e6e0f3b65d90400448fa233808d00ee344c3827193350289a17ae8cd743120189995c4306c5f3c4b791ab486ae46af234dc0d3c0d3e06b7836681a760dc713db0271909c4b2a605f3ac7ed218c8fad14648538133d08331467091f59680cd79969891f8483324386ad0359812c4126a0bbc0bbe29e50e16590d237c8186e9d0209208a9a05390349d1794251a08008d3606bf8204909a427ee1c2c8e1a46f901bf80e82074c074b88d7d0eac1ef13bc62b72524309c6824821d050e848df2037d038581c640e3704a3227580a7413da14e68d7e0a7427ba0b182cde0800a4bb17af0dc713db2657994d84e08535054c834c034b867d42abd0a308521143f098613dd0d4e06a99f1a82f6219b118b60c5e3e1506611a4f091f466ba3ffc130e0a6a0ce20c9850922327e461989ed90dc486e4469b834f81b0c06ea1933a1b080c58867e3703091f466ba995d4cc0b214434f035bd0d709b8746bd834dc1a74067e04f1a1b041b0e04a443d10490470b038ec1c8c0946450f237c86b781af01b1c04e055b9213e02a64247d64b627b6132ba99810d3cc872123e86e246e3a34dc0d3c0d8e03571172866ba29bc0cec8de75338a1a781b8e9eda0cd88cfa4659032fc669412410cd88bcb04ab834385dbc451c48bc2f284b7c19b11c3e0e9304b7a2f2867d417b10cd88bf65206a7bc873b438a81c8e21fd148f0a7b026881531335e04e246c7287a53db41b891b8e8dca469b81a780d400d530357034fd0f0429ec09a219af09c510424320a39cd21d80df2038227608357045c4cd7c38590e188df206fb81d041cecc7ce123e8cd7532ba99c40d3c0676435701b200a809682193616b20bd88dfb4afca1bf80c3c579a0bd886f846fda37c80dfc0741039e02fd90c3c0c5b0c85040045eba35cc1b3c04e244e321838082c2bea0bd8a739430f0bf6943ba8dd825805e2941a840085eba335d6384869406998c78117cc0c87033903c180bdc05f017ee07fe85eba335d63b485f2033a01df95c84c73c481631d5477b8b0594f941001123e8bd7552a2201c0924c56e08008bd758e322ac815660fb307e3a2bdd0c34840a63888ef757f12a4a50de8f0b82002247d600c8408023302338119e0468049781d400ee8077c03bf03bf81e0c0f0704038202c09240494180a83b6958c0315e58d1a2afc4f24920e490485d4055f0431c6df4335d437a0f0b452d8c629185e27b64371237191b8ea10c069b834e80d3c0d9a036f01b301bce0bd642f5217580cec8bbf02b80c58457bc2f5d62e88d9a43672367d1a6e069e0350035180d8c06e203790352c1b7e06ba05f3a2f590bd484e258110269808b0231a17ae857e457da2b5862c28d3706c501b8817ce860e060d01389147c0d72477321a7862508dbf05dd05ea835201b7844ce231e17ae8ef2589783c2d0c342646189d097b017ac85ea58a3236691b3c8d9f561f834dc1a7c06a0037101bc81bc406ba05f3ac4ec9e4c2f5d0afc8afb4563a1b291b2c8d37069d01b880d700be7430704e285ebac2290d3c0dbf05eb2c1bc0cd08de2469f035cc1b3ca04619940a5b1885b09a85eba335d4f2c05de4bf70b9606638242c0b829f6e0cd50bd7436f236fd0dc08d37034f034f81a8c0d7f0371035c80d9c06a613db02f9d541408c7446322bed08b0860e060b827e913b4138617aeb0a1187e02f590dbc8dbf4370234dc0d3c0d3e06a301b881ae406ce03532801866ba2ea861b6a7b64371237191b8e8d37069d01a780d480d6f06c701b781b160de70463a17a90cec868c0689814780a988b960773213b80b440cc7048581381590684d002a72c4885eba335d61600be743040c2c91a6e0d4606c501bc80cecb0c602f5236fd0dc0869e069f035c80d9c06a613cd88c68200a335d0d180d13028f01688172c0ee65641a331c12160aab02a7028580cd4ac484cae21d19084c0df243e10d6f06cd2c37866ba1b891b8e8d37034f01a901ade0d8e036f0379c118e89c642f5219d909dc57361866056102bf2367d0d40098a035d09c685eba1de91734306745ed030cc50288d3706c50365c0de4308a434f036fc17acb0870bd50bd746b901b39408c335d60f086801828a28581dc4985704c503b99138caff7035c23b8d1a740d87144d0cd742ec219d91b6e85de05df834e80ae00d9b15f70bd7466ba180019fc057e42ec2366d1a7436de19aeb05e05eb2c15119fc064e42ec2376d0d3c1b720dbc8dbe46dfa34dc1a74069e0371036580d9c27b65fed30500771228580b44a21e17aeb04813db02f9d134c303b02712776c2f54335d0dc48dc6469b834e81b0c0db606c58176130ae0680077321451819430bc134c04e246b7a34dc1b1406c606dd01bc9818cbfdc771c335d604405a215b2228581dc4985704d303b994f2aaff7056d83b8d0bc4868c33650cd750ee215b0177e06ce53caa19d90d3c09a6026a01a000d9005420a990bd742452354d1aae8d37069f01b881ae60d9e13db0271909c4857e457da18096194100117aeaff5455902acc1f6607dc03f002bdd1b348d37037905a1cae0c1689641c18b04efc2e693d7c2b1c2bf4bfc1190c0fea07f9aa54852d8cd285eba335d58f28c8703220322819160672067301da80f0807d407f581fe80bdc05f0066d819c05de624075fb52f0c5f8b22d215ef079242002247d5e582f8717dd2570441d8081242b00112015ee88c7435221a991a6e0d3e06ad0365c0dc0232509350400430d019a1488c0dde46f1234dc1a7c0d3606cf0a9ec4094100149000812448fa57045f54049a4f070356917ac8d370352036bc1b6c08c7563f05d882002247d5f2e86de46dfa1b811a6e069e069f01ad81b140d7203530231d118c882704af0115812b6a6ea123e8bd642f522ef80bc0095f046321a911a948d37069d0365c1b6e057002ec2158857bc247d1ffe083e178601ff914b62f6407e92bcf908a808c6435221a991a6e0d3e06bf836281bae06e002f5212c00bc004ae028f031a81f1e8cc705cb0242c0b442c8342a702858589097690f690401448fabcb80fdc8b9a0adc09a81082288ee020c0bcf908a808c64b9805eb40d4886a645eb217a91a6e0d3e0258012b81b140d9202a6214780a680f8f4663819a90e8c8e8e46f901be81c2c070e08a3a07782002247d09348d5a46ada5cc11a6e0d3a045581084107e06de036d036ec16e605e20bd5248249582b73848fa12445e062f2345d702f590dc08d3e035316d982002247d490008124ae08bc4017ac85ea45d58252c118e86a446a5234dc1a740dba06cb02b1c5ab02bde0dc08d3e035302248463c10010c3406685223013891bc48847069f0367857dc100108042ef5044707838118e8bd646a522eac1a7406a106bd036dc1bac5d3a175c1e0e17ad091f47ff81a580a900a9303ff2b939142c07b455aa8a30d5d302ec1424882248118e86a446a52352d0d4c8d37069d01a781a7c0d7f03680375c1af40da606eb01b380dc02ec942620278d0c58856005d702bdd0bd08b1242c90584820023ffc5aea081256a9822a809a40c6a13fd0400448fa3ffc5d520812445501348118c973003522352d0d4c849a469b81a781a7c0d7f06d58375c0d9c06e004ff231a95af2b4fe08008fff020101310111e08c746a5234e81a9e0d7a06c381b601bac09e3431622c2c56e6b7020800891f47ff8b9b8102484c41670a223c1a6e08c746ad0365c1b560db306a52352d0d4c8d3a034f034f81af40dd606ab035c80d9c06e004f1a12291226a31b0270218b108d8082b04f98126915eeace20257015c10bd08b0e0b2d091f47ff822a809a42cb355ba023192e600d3706a52352d0d4c849a46bf8375c1a74069e069f0224813fc8da606ab035c80dc00c6a4245213815a46894a04ed81629164c17a25aaa8b0b16f72b80c5c86891f5659a34dc1ab4049a422a2b7482002b8d914ae07be5677211b810248d36469da34dc0d3c0d530357269d82002b7bd08240560166b81fb95c148ba71716234dd670c247d092085ec46ad0126912b405c80c27048e12ffa0e8e44a321be80e400e5707350b85c59dc07be4655011e1709417b111ae046e03df232a843ae8b6a46070ad386a9836680dbc091356738af782c88b38508900d370463a1b405b94352a123e849105d70b7ec5be08896023608fe824541001080405910b6cab2cd0d4c8d37069f036e859da06e058ff0400512d081282002247d0f248a5b16d7a10080824056016e3a1244128e0bae044b0b5591a6e0d5206c501b401b662dd655b9a11c01b6498c7129d040143f722e68375a95b80208a1098109616d95696235295a5c0d3a02c2036985894b6f4089008c746a5234e81a9e0d87026207765144e11ca123e85d415b9a36bd0db08d37069d035681b2e0d9b06df0126915eea3240bd12d7516ce234dc0d480d4e06c3036bc3bf02b7303da21fb911c60c7305cd06eb50a2807be46550a7f466b41001123e8d3606ad020490934883e04ad01150118c8d4a469d0353c1b0e06d815b981fb917340401424821fb911c61bad4adc061380a2804114bfe848e10f7c883304a323a39195417cf43af0ada02f002bdd43ec17a20800891f424882eb85aac8d37069b036e81024ad60044985b651a948d3a06a781ac01b0e094e4473214403bc2289e157c05ac436c234e81b360dbe057ba17a10adc0ada0bc506a42db30fd242d12d03820023ffc1a6c06a206a9036280da00dab06d98375c10248b071697022ac15b410524635a13481476048008490400448fab4d51a6e0d3606ad02049093488ab02f0179c848fa1a902dba88c6469da22b80d3c81e215ae0bbb0b710490447f861380a3c17fd07c7a2519198e0a875891225a168a2b3851a6e0d5a1537235291a9686a6469d01a781a7c0db706ab01b8153bc10011024acb3445582b681a6e08c64fb8a35291a968d3a034f036580db006ce166882b1c57bcb3700fdcab6403c92a9c40b900f8f5443a295c0f7cacee446d0b3c91a6e0d5313652404134ec247d1ab40d8a1672849a9384048a8200234d81b660812423f015b85b9c2db82f447e7c463ca9c41f1e847c0a3d08fa4d11040043520354c118e882609150b4e1669a158859ae2cae0f2508de0245216b925581aaa595c2ccf0f250bab046d8b5b8200289681024acc45659a294c14ae0d371384a3628134e28ee0800891f44092b2cd1a6e0d5a163da1aa91aac8d3a034f01b601a9608c64463a11505948126a080086a406a982319107e244e14b6b20e0800891f44af8115012b60b72440921b691a741a72123e894b02520b5b82002247d1ffe0d3606ad035d81afe0db306eb820490adc0b7342dc220fc084408fe02f302eec118c849a46350352913fc0d3a04e9835e80db00dd605ada18b0f9b42e584e4c2af6144196a482f105e8820021588104c16ba3f5228880fdd2a6a15f9ac08960b0b11858c00bd642f52590458d6ac31469b835bc586ea3d044210400550f820494420961c469b8355d0dc40d3e13db035cd51141520152616874cd781bc91bce8d37034f036681b8eb0de1a6c8d3b469b81a780dbc0de705eb2a8902f542f590bd4891f466ba1778177c584e2ad688c60df439aa1a6c8d3f469b81a801ade0d9a06e52c3785eba366d1b3e8d3a0350036580d741f67158f0bd753db0a05009c48afb43070be782002247d19ae8d5a037101bc84f6c168705eb217a95842049a45d7812980cec868c58350400448fa335d092204b0108e21a000a9899af03642a7204e3410010dbc8dbf469b81a781a6c06e206b901b384f6c057e55a102719082c204a0800a9b515fcaa45853e486de46dfa1b811a6e069e069f034d80d9c06a6146708129529040095252a45853e486de50f4aa3e85eba335d188e062406250312c0c4c067403b303bfc1f440fe305ed8338856deabe1450b0a97c3d94100156e22bd6436f234dc1a6c0d5a04092247d2f5aabc03d410400448faae4d57340ff64c1601ec957602bc0024d235691ab68d37069d01a901aa60d470f8901161107e295b15df295a94932224c846c10011ab486ae469b81a781b340d3b04092108418e60af74320a2af857361fb20800891f44af8256c08a805e844092175018e60d36469da1fb10c828d37034f01a901aa606ae0b178a56c1e3e8b9a4d01091f434b018680bd48bd655438257c876cae3c1fec8696124029dc82002247d2e6008c64352235291a6e0d3a069b036981024a926024d290180f648c730320a1d051d0c8df206fb839cc1d260e8f15ba8add078fc296d569c23dcc29c2af93ce4261cfb441120211aa6e21f9c859115b1ab5f8639970e820021a901b3408c7420a0af782f6230382b54296d46941310111e08c74be084f082002ad31142c07b255aa8204909a408aa04fda77684634247d1a6c8d3b469b81a780d4806ae0463a576c4634100150ee2b3f07fb21a580c342a9255a121a781a96921608008d7203672a2182002ac551ab486ae469b81a780d480d9a069d820490800849043362231d118c88aa02230229c084207b2457ba31cc0abc064143a0a1d091be406fa04eb838581c64071c07498398809d40a0a454582a2819f48946462f02ed82c841001560e0812469b234dc0d78164b107623c7d15260a5b04efa778d172c9c960802883e0208a1001552e8d3706bf836e855e4884604238108430a609fb078fa1ec914b6ab720e828e8646f9037dd56ac247d55da86e0469f01a9954acab40118c8d4a46a5a34e80d3c0d9606ab01b3855080af7478fa2b1d14b62ad2120301ec918e6064143a0a3a191be40df7073983a4c1d1e0b962555091f4248aa9a82002247d09208bcb0453820fc08a808aa024d21ec9128e0c730320a1d050e848df2037d038581c64071c071b839881ce4094645450282909d48630044f0aa741e3e89134355235591aae8d3a034f034f81b2c0d4b06b9836783cba8af744c301578158e89ee42c822d3814ec2ede14b628d203f622eac0bd08b6b0bc5091f43520231d118c84542bb50812469b234dc0d940d9a036f037780afc8bd6433422d4c563c10011ab4aa300d5d091f42452244d11ee08fb024d23e2d11b62a710fd90400430d015f9082c271a123e848a423602378093485d84e1505c854df0a7b4d030a53510f091f4463a2319111c9dd617ae8cd755270a821142c2a5a43120312c0ce807b2524ba77e12f78982c422b01580fac4a95153e486e042d1034f84f603f2e0800a9b514c3020491a76aa2549010c4707f10a9280b443f3e544e27b6151f0a9111ab4aa41543f2a2a551a21bc90ac00d3706cd057e85eba1b791b7e8d37034f034d80d9c220502bf22afc5f3c1001545486f246f3a34dc0d3c0d6f06cd034ec5444204a123e8cd74b43a0b986e3a83090d3c789a123e92e219af0400457da211c2714100117ae8d5a4357234dc0d3c0d6f06cd034ec1b8e081253db015f915f68ade0423a8f58b438a8305eb42b182bf45a1c2c2e17aa17aea7b64f6f29ee469b234ed1a6e069e035201b781bce29f212402a490b43c1d191d1e8df206fb83a4c1d0c203d18fd057042d103f39422a9e5e123e8cd745cf02e7c2f441001123e8cd754e80a770536a081254c322e78173e0fee548b017a10d2c0dbf52f621a781ae4a06e08008cd7433a03fd90d2c061a1242a5704539a0d4b457da9220409433285318a9c0536b040054e28231d3d148d4b420b01a780d9c15fa08008827020a0271943b415fa537c29b6118f0d4a469d036985370925e09c0851e135f044802b0234d8224249794d4aa4584f6c86e246e3a34dc0d3c06de03570379c2d0e22dc17ad0400448fa335d53348b9e05cf817a11b7e86e0434f034f80d9c06a602bf21050463c1001532aa792420a01058f4541001118ea485441381520152619af138d06a44efaa368820022049107c298147cf03e88524428d1469b81b880de4a40617ae8cd75487a30cc522c29224312031281896062603b303bfc1fc6066e149221a911a948d4b4353234dc1a74069e069f01a881ab40d4f06bd0361c1b4c0dda06ab01b380dc029594577816881f9c844a469b0a5b04898f1f857ba15780b44091f47e722af80fd8864e149301269480c045403d9231cc528c8a5b05298295c4d183c7e123ea93e05eb217a9161e04ae0212226fc27842a4c52740f1f447b89138200a243817341bad4471856e0082288ee04198a4b80bd08b0f13c5091f425701091233409bf063f228a83ecc1ef211260bae0b1505a212418fce848fa9ed90dc48dc74fbfa34dc0d3c06a4036f0379c118e96874445091f466ba2e78173e07f002f4290653db4100152100afb42108211c118c9e881a97040043672367d0d3c06a006a581ae93cf4100117ae96871242a57041a96a792457da1a78108e0ade06b902f9d0c041386123e8cd74499814b814bc0a5f0298029881d6c0ee707c901f381f3e07d007d303e9c124e092b066f8338c4f7a8b0b519504be102609240439216a44739a39d91be40df7038201c313abc2e69443c10010d480d9a04632108457dc285851863d6a50f0a87f07d5a34cc51588a16145c0f5a82002a2f01024a7774447835e92116231e09a408aa04632776827e410014f6c85a10371237291a6e06a0035201af01a7e08c653bba7be87ff89ed9186606e246e3237291a6e0d3a035001a900d7806ea06c5834fc0c5805a202d08a2650988277e0800881244efa26fc080089d70463222a8114e083f07ad228e818e607c04320a2a18441a1d060b9026801393019054f265a921d26a67d46f901988ab541a584f78854c4dbb06e282e605c3c58347b9839649f75435c37ed202e9d420d2c054c46c721b211a6e069e0371035c80de027bb3e71040045ebaa0d95076284602d08a1691ade86ba469b81a800dc40d9f05f3a2bed0afc8ade508f040045eba271909c4a84b46cd21b391a6e069e03710352c17ce89aa04092209c463c100115f6857e44238158840942f5d1a6c8d3f469b81a801ade0d9a06e50138917ce860e489505611330a1ae90d400d9f444305a1505709134245210881054204a1ae686ba469f01a801aae0d9f448104005407aa0511a6e0d36140da35c90d74869e03500352c1b3e08c642bf22bed158c8b4e08008bd744e3213890c04098e13c9207985eba35bc1b3409c64301057e85eba9ffd1a6c869c469fa34dc1a7406a00352035bc1b3427a106a383728118ca79b17cf040053fb234dc0d480d6f13d08231d138c88271025040045eba36e80dc40be753f48271909c489aa04092209c082c2792118f06b846b921ae91a74069e0350036dc1b7e0d9f02ec017a14f2c87b20b8427cd02e301e2917160b8707d5a34cc14b60f9a4c27046682470874646f903a4cd05c9f2d179c999608008a1607ad2995d4cc0869e06b7a352c1af60d37046329ddc1a6c08aa102527891f2f184317af0bd752182180433449ed82bf487705f3c9e285ebc354c1b3489024d982f5e0a989f1417ad06a649070cc70485823bc0cd487464749237c80dfc0e16038520c384eb185586a5234e81af48fe6080086a406b7823190840138a0ba816b2185e21dc02712269822c42c3c2f4430bd086c138943b42bee3bfa767217ae86a446a5a34dc0d3c06e20367015f918669df217aea4834352235291a968d37069d01a780dc40d7a06b90995d4ef60c2f17cf0bd744c5027190bf8277e0988088f13bd08ae093504d210250e8646fb838b813a4898613bf040042452244d11bc5ada0e828e8646f9037dc1ce60e2e4ebd0dcf46e9a34dc1a7c90da0802a75d0921166d4e8522090465a23291166045a0a7704118200a1241441216990465a2329492c251a0df08df646f9037dc0e820e962d4926b809b2a37c81d2616a44743237dc1c5c1322534289d283a0a7398200a2b28133426fc0b0104014cb385ec8320a9a1c321410050bd887414743237c81bee06f807398396c160c8582456502b2c17ec857408230641481b8642937d866c938c2723859f270d832121d051d0c930d06f9037dc44700e930747a6dc91a28812938a244a818b60c5e11e78641832127c1d0e82930d057f037c81cc62cda118e888f04491f4b82f005e887c5a7078fb5051483db23e3c1f0e8f13446f85a1d2dee122a0bd88641432121840fd0c10a8208c39cd1cec8df206fb81d040e8c0e960320a190919ac866a4683911182f629b611be40e93137223a3d0e908df706fd03a180e5c4c5219ac866a48a009b7d37b019060bd88b065368858282f6219b119aca6cf0cd505ec439601d18160c8582466b219a918160c2617ed0654065311f88be089e286098305851dc100109148913423721fc820021389138c89a704c588128200210b1359c10051c56072c027422c190b04842a2d7d06f846fda37c80dfc073c26cb085f1025066c45e589a000c8286424ece21d191d1c8df2037d039cc1d260e6a073905a903b9a0b67468585dc83c92296c35b465d6123e8a5b052981e491f1e8913446d011f024d49a000c829d9c43a3237c81ce60e9320850f1a42d016d990f00244d08f81eda1bee6ebe177c2dca18bc0c5b479f040142f62265c099859da09a227ea225418034986a23882f623a4d1d2c8df206fb81d041cec111d0c850400448fa11000884278a17ae86f246f3a34dc0d3c0d6f06e38995d09c489c64755a2698bc9c3acc2f44a657434f06c884c509c684e32262808008bd744e321389098809a60269264a869d835c81b8e09c644c52648820022f5d138c84e242620262809a809a7121c8be786390a0785eba90e85f3c90f849840400448fa2f5d4bd28408024b0202c092825ec1303898811a6e0d46036301b880de40def05f3a92a4138c84e2460d813500c1809a60667a1bc10d3c0d4b03640153149c684ee068d22efc08b0118217ae8cd746b7836381b340dde027121531199e866845378306c17cea4b746e32371d16a60d3a034f01b301bce0676465b0344c492417aa17ae8cd752fba34dc1ade0dde02712333d0cd08c1b03450192817ce867646e3a1a786f3c2f5d19ae86c6037102f9d495204e2426a026980a84868c48ff0bd7436f290a86dfc100117ae8cd7527722ac815660ab603ae01010080c0be21288219281934257012cf896d94b9c0bd2436f236fd1a6e069e037901bc00cec868a199f091f466ba1a300cec86f246f321bd11a6e0d3a035001a901ade0daf06ef035b81abe04e245ad2333d09348a370252026bd13ec118219aea5a705e9296b4199e8d13033b25f2c36ee1bca1bbc86f0469b81a78423886c82f89091f436f21b851a6e06a006ad0364c2f88126a123e8cd74248895d44af68d37035b035fc0de4211c033b22f491b7c8dbf4370a34e80d3c06a006a781b601aac0d7203780364c16b489c642712333d0a9888e24689032dc09d8091344d7a256c27f435381b5e06de05ad22f492dfa238a123e8cd742580150434a62f4a19ae8bab05ab095a80ceca54c0de5091f466ba94e8199e8d130345032d81a240cb712af012694a98356a4ab204e2435d21a801b3e2bea4a9a09c646b7a35cd1a6e0d3e06a9035980d6c0def06ab895004d7c95291a6e0d9a15f50d5206b301ad81bde09af529e015310d90869e06ab012280902251844f9096282762406862f0d0f848fa37790de08de246f1a34dc0d3c0d3e0350035481ab40d66035b01b041b140def11358352c0d900d73035601269143609c64271212280a82054c4276013b84a308cb7028f2256c2304335d135ea5144689240691fb03469090209f712c5091f466ba19a11bbc8ddf4378237891bc68d37069d01a781a7c06a006ad01bc81a9e06d806a581b201ae606ac02d62271917560baa04c3812690ceca44942a08244d0a98895b0277046082002247d17aea4df52548138949488c1b022001104497a333e19ae867642a1029bc2a641001123e8bd7466ba911817ce84e24371237191b8e8d37069d01a781bbc0d6e03600379c199e86684325019d90d140d12065b891ed088204420405013f84d7c2f5d17cc0ed20783017c123dc1bc10d3c90620c04098e057d2211c40942f5d19ae8ccf43342325c0c940be743712371d1a6e069e036f0379c27882f4a1ae6a4a0469f019281bc419a217ae84e2521d2306d07e4335d1ade8d73469b834f80de40de2033b21968667c16887e74226811641046167e0abe2587059e02b80afa8749a3a591be40df70707837d84098108520d108473d110d7209c517c00d7105a146ff0e972d4905a02dbf05d4059f8bd682d0a0ec82d085ea871901c70f70c11d8208c1001123e8bd7466ba9118138c84e24262091551a6e0d8e036f0377844de0ccf433422f9d0c940dc646e3a37291a74069e03500359c0d5c0de7069f819d91024868a0689810880840054c45e922588094c126a08008bd7469b01b8810248be74423889bd1bc48d3e06cf0168457dc16b10b5c8bab11c50bd746b7a35cd1a6e0d3e03710378844de2f9e192e098a033428ee04e3490d020043729102486a01a7f0d5a06ab9fa984e321389098809aa10250bd747cf83e982f448d8e4364234dc0d3c06e206b901bc017ce84e2460d8ccf848fa2f5d19ae8b9e05cf81fc00fe80bd245f3a87a436f4352c2304247d0d388d3b469d01a780d8006ae024d2115814fe27fa448417b242382f4a1f6607dc03f008e087e3c57051a04247d1ab40d7f024d229fc08ac13fa09208bcb02c722c7d12ac2ede0d3c34ee30381aaa123e8cd7453109df820022f5d15660ab607c903ecc872c31cc282431b8198c30aa18e6282a09547bf60bd8866c43230192028c410050e82874246f901be80df00e371116041184258212885e4235c2454354d1aae8d37069f01b881ae67ce22cda5b86113e12b20cd8889f05db08f2067d4403c6e3c17b10cd8863806371f0a8429859c8371288786e3c7c0c477a86fa0719838dd1034247d19ae893304938337d1d8c10c8409419b11ca407420557a1a4863f44ad46b9c1d110dfc382e0c340a1302d0810d11d4c5e891b1e8d93469d01a801b6e06e102ec0bd6820022f5d2b820afb42bf22acc4718841603010897d13248880448286aa46ab2355d0d588d3a034f034f80d400dda06df836781bc60bd642bf219a119fc06000ca10a1302d0810d0138c95c106b922bed0afc869e06a5a26482d0a0e582d1031b863fc570415f6a2640afd090614950e2b071b01d0413a489ea51390813913ac8df646fb871a833621be11bec8df206fb81d041d2c102018fd23561e3506a44353234dc1a7c0d5a0370059d02f54215d1aac219d1aa42ec8be3c7ae44e9438ad0e2c8df2037d038c81c6e09d613d5086702d08886d1a0418c00b48190a123e88c74230a283d10bc2f5d19ae862406258b1385eba335d19142d2e0b90613a111c126a0800848a518d82098230c100117aea269516782bdd0c1422fb420108c543f082210469b835181b2e232e0230a8c6d46447e360800891f4413022380914849a46ab21a781b7e05ea42f002ef82b848c6d1aac869e06df88b710bd48a0f462d091f42452244d08d8095b093522e8123f0400448fa35691ab68d37069d01a901aa606de06a381b300bd4a30245078122912268826025708b9c230c1001118c88c74593820980ae08b6e091122ee117782f591b7e86e0434f034f81aac06a602452244d142457c23f088b9a1ab486ae469b81a780d480d3b45bf095f05938458848fa28482b8408c64463a17a912968a6a08008812421096a586a5836fcadcc1241128c88b644fb0401420d010f92c6210460842204a0800a22011120913820022f5d17f61f84115422af80ac022b6436f236f91b7e8d37069d01a781a6c0d5a06a78355810248400448fa12291226a1e0041f9f2382002247d17ac85ea458782eb808c2895f1110012691ab48d3706a985964489c8a3c142408c64463a224845340bd642f5256d91ab48d3706a981b2844c02b1e123e86de46dfa34dc0d3c0d5a06ab0126912b6244e17aca26b0bd50400448fa1008105604140463a1185141e048a46a9a35591a6e069e06a3036fc0bd4895f02c884588248217b10df00e16038e039cc128c967a05fb22a2818de282e1c560e360f6309ce85eba335d190e0644199d0bab05d5211c857da89982bf42c3c5eb47e10142404005076023194492231e0b54122a158e8d4a469d0d9682d0889551a6c8d3b469b81a780d5c59620800a24846ab2355d0d3c0d3e06a583678118c88c7457da15f90842888e091489134b2ea352d0d3c06ce4481223817ed223e057da88a02bf436690d9c8d37034f035681b7e883a1ce68e7646f9037dc0e820e9608070640871d839180a4c8a4e45278a1e84cd822784f74282d08b810460800848a4489a20ac108c204a0828204a12962f5a0b4215fa1a6c8d3b469b81a780d5c88420d9c9626034f036fc2f54257c22c417b10c808c7f4807230fcf84c65945fb4354c0dbc21d317ad0df2071901c7009d4282a092084bc04bd894684eb04f6820022cfd07941c111c148df206fd03a4c0e5487c643b0100611f6204a1c64071c3c690e3b072302878292416185954251919f4866002f20d2788070aaf838a039181374149a1be41c1243b8178a0dbca124469b86e282870a2686ef2378d1a6e06a0069b035680d58048a4f9f09138200220ac563c16780ad82bee0d7486a01b3f042613750a72023c0a33833624038effc58702f54333d0cd0865a032506768807104282f6219b1189c0c4f18ff107a20e9040144399961837c237d91bf68df206fb81bf80e820e96039e102782002247d17ae8cd745b588681101e04400220811850d488d4b4353234dc0d3c0d3e037101bc80d9c06f00370083b817ac85ea45f3a17580c2c067646898ccf82002247d4286840804058125042308bd750c502f590dbc8dbf469b81a780dc406ce0378083b817ce8616057da3068667c2f5d19ae85d610aca2afc161e2173430b02f9d0dc48dc646e3a34dc1a74069e03520351c1bce08c74230a19d9141e0bbf08b10bd7508102bed42cc0be74371237191a6e0d3a035201b3008c28b270ae10bd7460d015b042be8d4b434f01bc0667c231d08c28a0f0667a11613f44377a42a8057e436721a781a965b7e17ae8cd7430b0186017ce86e246e32371d1a6e0d3a034f036680d980de7057ba19d9177e15c208008bd75061084cd15640ab3057ba36690d9c8d37034f036fc17ac85ea45d70175908e42f5d42480bd642f522eb80bac211c469b8366841dc0be7430b015f915f685604203040045eba1b791b7e8d37034f034d80d9c83d6123e8cd746ad01bc8970473802f5434f80d4c5b7e123e8bbb05df01269112608c74230a283c22c42b6c57dc335d0dc48dc7469b81a780dbc0de705eb217a90bac43864114335e08008bd7456f0306810248ccf469b234dc6ef4100117aea0ec0ae0883b817ce8616057da15f915bc056010250abf030c057e869b234ed1a6e069e035201b780d5c56ea08008bd7455902acc284a3d1e2dbe844a3ff10e73473b237c81bee072803860451c557c100117ae85d4055f04b0d17ac855a02c221b791a6e1b420bd8866c46038341c65743a4d1d2e8df2037f0383c1c3411471235091f466ba1b891b8e8d37034f01b780d5c0de705eb217a9175c05d625c104014248217b10cd88411437c237cd1bec8dfb46f901be81bee06fe0713038ac1c960728072b01cd01d140e3a03a701c300e34073c1024813a8411e860406038316819f48a8b0ee482829128c853c02590aaf82f62267c17ec89b3139d0c0a139d0d9a4367236791a6e069e069f01bc81b7e0de205eb217a9199e85d6278905c605c58f278df908128fb68e468f2d08128357049a848fa1241174e0bae02560126912b4251a40c88a9b052d0295c14a61e190787a58d11e248f13450981049027c10050cd8984e091c21d191d1c8df2037d038c81d260e9b073507e3008228832020d0468c19f48a8b033002f18693c1128de64100508747bce0802886b043904118248219b10c5c0c5f0f5822b4c19f48caf033202a2c3b921f591a4f040142f6219b1225406415004a1d191d1c8e8f4749237c80df40df7037f01be01c2c0714071901c701d36070e073f8394c0e1411470fc6010453fa6043a04190106009d4091a5008a2a680d0c0a074505233e918c48b3202fa0349d148c26ee0920866c4557a777c15160946467d2342c256417b10cd89fd54feb239cd0e748e7646038341c1be406fa06fb81ca01cfc0e3a038607fc863141a911a948d37069d035d81af45efe228e7f4e08008bd74b6fa11280d488d4a46a5a34dc1a74069e069b035d80da006e206bd036981ae409d302c2013c13d380b13426202f9d15e41e9a10250c333e9d0a5b19ad066c452d910b8248219b118be0cfa454582abd0a7409e604a3222e850541128f4bc7a7c3a0c1a58152c0f2747d581ff81fec783e3f3c61421bec9d94201d0548054982a582d0e9bf2037921bd11a6e06a006a98357cfd4c1b793f5c36fe0e8c0e96039e1fa3869b81a781a6c0d5a06ab01001123e848a4489a236c11bc7cea14b4598a1a6e351a180e2fda1514282e2c5c122a0800891f436f21b811a6e0d3e069b035680d4c08c7446321120112608ae0455812691f24204a3bb8355a0802866c4213021283c328504454587b1027541a993be20d3e393508ae02f0175982002247d0dc48dc746e5234dc0d3c06a0035201ab81a7e08c6424d211504094247d1ab41f393841073646f9074682f2031c8b8c41aa91a74361e14d4277e0c04271a17960a570655033591d1c86fa0390039a81ce40a3348d182da914e417720bc8251a123e86a446a5234dc1a740d5a06d3012691626894b0b1104c6138d0a5a0b2f166d82002247d19ae86764df901bc90de88812469b81a800d480d5f0f5008c682002247d08dc08da0409223dc24d42f5d3d32271a0948278a1dce0f9203c525e891b1c86c846c9234dc0d3c0d3e069b035580d4c048a4b2e89138bf487ea83a8a2e3876bc11850948239e0bac1a06150c0a8a3e3b0e9320650946450f811e028c4239c245419b11a160d070b65081244c584e08370a1a806c9c23191156788209208a56047782abd12348a7222910cfa45fb2659474b4780858fc10601234884b08230c720545831f9155e8e8746fd072a82d105908200a19b1084c084a0f0ca281918e404ea453b0cfa84370411862f1d9586fb8394c557c1bf874bc1a711a768d3a034f01b580da20b070b290bb309590df2073996c5848da155024642948dd7413a8503c14b0f26c1cb11be40e73074984038b62c24285bf410052b52148c3d810e97437f0e1a85eba335d115608c64352234dc1b5606e2037902f9d0cec8adf05df818c8597431f90a0027aa18be33ea123c848e447591488208a1be11bec8df206fb8383c0e185bda1c568e2f4b42237c81bf4097a037c038581c26790a0bd886f846fb237ed1be40df7037f01d041d2c073c0807181a86f9038ec1c8c0a1e148f04ca0823045409350df20e39087a3c290d371ab50bd745ff9bcd84d504e28f199e878d969e71848fa29a8130e1e320b6fa118910b41e71434e26fc91a74095e06a384588463a6b884e346b84271430c85f3c1001123e88cf076fa3b8d130e799e080086a44f19234dc131e77ce1fdc8b8e0f1d0fc745c70f178336233590cd48ca622450a560c061e468b940400850f851884c38f5784c387b882002247d08820eab481a075885350a2682002247d119c0468077123b8d1dcc98574535073045134100110b404e0421008c682002247d17ae8d3606ad01b881024849a45f3a216808a809aa35c9072c4397237c81bf406f8070b0384c228e790a14ee343e3c5019b218e433ea08028490424722479120e090a04a3211d0208c19b119ac866a4328912283a324610940c13a8503478a85ebc1a911a948d37069d035d81af478ae08945f0e13a6277a138c8c1609c10d1e034885be86f39687852d02749228097d61c5f0a7613d50400448fa231d118c84480449822b880941005109404261417084e020c04118bc2a7844efe437c8739c1cb1252a403a2c045a1e0800891f436f21b811a6e0d3e069b035680d4c0812424d22238463c19091cc486fa0e850cfa431c0640894a87468b7225e151ce68df20e5908c7446321120c16434dc0de45a1e1a6c204a18e660620d4c9715069f01b802f54100117ae86a446a5234dc1a7406e206d302f9d0ab42c4a1e9e89870f790f5344c387be82482258c09682abe25562f5a255635ca212035fe08008bd745f303b481e0c0f5347e9210d0385a16df440926cb4352417b10cd88ca70329102182482771016d4895304a78aaf8248212a012ae2abe123e85ec466ba28483b14852e052f0297c0a600a6203e703e9819be1d9c43a321d211be40dfa0739838bc13a4932244c3013400c2409b205fb23d6917ee04cc04fd23db91afe8d3706c301bb00c9c289e0cd88cd64335246090ca40d1e073b233e91bee3a5a19ac918246550329c1ce68df20713038ac133e274a0802866c422f074d93aa60cd643352460919540ca7068f039cd0e748df2037d01c180e220e2b0394039580e5807340727839b82644900b026d021480854178505698759d3ac085ce07cf184e8248219b12cd4184e4e36017400ba42d9a0920866c4df122d7c16fc85d10c2721d680ee80fa203ea01f310b4075360e8c874846f9037e80df00e7338a104014248219b119ac91824655039cd0e748df2037d038ac1cdc13224429010a837c48b5f05bf21744309c87ca07b7a715c3e6474b51ce68df20713038ac0e8c09d2466b232a8df1c10050bd8918243a323a391d1e87484749237c80df40df706fd01bf81c2c0e4e0749838381cd40712072983a181c5e070a04e924c89130c04d0026d018481364085205fb2329c09980c0a060701909167606380e338733439d61cff4c0aa1d680ee873760800891f4336259a819f48cfb0e780737d08800441076501d611d5c8462453519bc877921df81db48ee64e680ee3848fa335d173c0b9f07cf03f2d302a078e42e30219c0bd0973e2dbf1cdb4c0aa1f281f44718e17ae9cbf42f903c7d1f9c87b24bde21ef110ce182c42371c2d8433829a833785b7e17ae8cd7464381910191607b447c7a1ef914f60a6a051da289d1b148d371b0d066c4e58a1f281f5c87c243dc233e9302a0a6a0225033ec1e2e99bc043388c78248219b138c60cfa4c0a833ec38d80b6a45d381768128c895a0e4c83dcd1e2487b642e30219c2dbe86a64cde234f8152606e017ad091f4e4103e190f588f1342250219c118e86a446a521a991a6e0d3a069f035680de406b006bd037681bd40d92024d25a1cbb541001123e9c76040922188111e08c74352266f11a6e0a6b06ad049a848fa335d1a76869e03570379c093486764535829f8df94124111e6893604a98253c957412410cd885d002e905b28200259a91ede87cc43e0a3d6d12368a6a053d8235c37e41c2d10251c4f08c121d190e908df206fd01be01c5e5b8608008e7346f9038ac0e8c09d249912402c19ac89860268013681eb68c9203e0a6f8914f608d70d28a70b414d60812480b21a7108ac0d3a036009fe8200a6fe0382088130e14a37c813ae6f7a0890056004310708c463c1be01ce61c1c4b70a38bd1bf47006105e8d4a469d06a1848fa35681acc185a09351c1a0df60c7e82f6248e11d1c8748437d037e81cfe0e2f0631230284e94100538008df2037c039cc082288ee0dda031f937801c0146fd038bc0e8016e118c50748247105ec471581d1837bc89d24991219a9184e406e37686f3a0d4c99bc469f034ac1b2415321a6c8d3b469b81a781b1c0de733530742474321be81bee0e27071703a3c13a48cd64653899f8739a37c81c1e090a12370e7e03a081d1818fc8cd646538c628b5a8e868200a28290850281e0df08dfb46f901bf80e8c073c247105a20c8306021627040044c3840b10d788d7a469b834e81a6c06b8040922168134e13820bd88ca705690316c1814062e066b23a390df40dfe07030229820f41d051d0c8df206fb839cc1d1e48e21216246e35b41baa476b195a82f6219b136ea8c4706270313c1d960ece077f01f401f740fe203fd0605419ac8976065503de9371e0c7e431f21418142c050c07b321ea114d46e260e828e8646f9037dc1c2c0e122ded0b3b0dc0195586b7a1ae11a6e0d3a03608361c0a1c289e08008a7b0ce22216808601754040925a1c1a6c854c469b8d8e8200a12410cd89975443f8221c0888088a044581d401d6c0ebb076381d980ed4040a020606bc01d649af10a530600c123c88ef0757a6bd023fc8746474723a3d0e908df2037d037dc1bf40714038e0398c1c4e0e37073d03a681ca60e2f0d88233b819f606520d9406cb01d548a1304bb06bdc0800866c463f2190518a60686062f02cec1d7e8a6a04c381128338489e3442d010c00d788812469b8d3683362143018fc8686354105ec4d43017b11d548a1304bb0422918b41b1a450b81544099c0d0f45b10c0f8c2a81909099c0b3b05350303d33780acf075fa10d0b6fc19b119f4863802f6219b135fe850c04e924c8918fc8c0a05fb2267d0c2809e70557a349859d43aa9142609760d7b86be109b88a8b1415050435ed0a1603ab210d0ce243a4d1be40746247112620cd9066c4d7006b991ce68df203a3033590cd4865203308cfa8a530242c2474231909c08d4b434f0d728749a3a591be40df703a3039d8c0fc1005092085ec425c02a780aa40aab0cd3221fc110e0444044501d401d6c0ebb076381d981d9c076a076b0102808181a3407552692830061aaa43a321d211be40dfa071d839181d260e2f04e924c89355a89b605fb21330143c090b052521984d41c69b835401a8e18fd05ec466b219a923fc8ca70749a2fd91be40c2707159322833621d191d1c874846f901be81bf40e3b07498389c1c6e0e2f050f833e913a497d40c2a831684cfc17b12304874643a4237c81bf40714071784c890c240c7309bd05ec43362607d0e8c874846f9037e80e6c0e930717833e9264489b605fb2316818fc8642459781660198e090b0b8311fe43a323a390e908df2037d037e80e28071c071d83a6c1c4e0e2f050f82749264497d40d2d231c80c6c137a0bd88c7e45050302809bc899f45e31808833b24af436f428a91b0c8d87469b834e80de40d8f335305ec4336239cd0e748e7646f901be81bee0e2b03a3038a81c740e960991233590cd48c270329033e90cc20d1e050504de83362284c343c8e73439d239d91be406fa06fb81d180e980e3a074b033590cd48caa032903abd19f48661053506730759452983006123843a323a391be406fa038e038ec1c8c0e93072b839a81d3419d507592681d0cc2090b341505a22d49091b4525223bc50f419b119f48cfb0329066f419ae8ebf42d0011282bb004340b6fa1a911a9486a6469b834e81a7c0d36036801b880dcc06f206bd036980dc01687033b2677418fc8d0f463182e9c0b220c7305eb22f4d0b080756468982c4915dc62a60cd88c53062d0342c20580ad30757a23bc5b541468143e17d40757a29a8ce641d5914148a06463789bb833621684086819c2067d267100eac8c72141504d1053d99b2867d81948337816df075fa3178bbac335d0d4886a6469b834f80de40d920b43819d914fc153214d409870270235bd1ae48d37034f01bc80d9016870a990d87469d06b882f6219b132b4181508a3a38590e188e1a46f9037dc0dfc0741073b03a5c23fc8c4e06278c7e87ff83fe80ed007d207f906054331819754cbe91478200a19b1155c0d2e034c033e91d268e96474ba37c81bee06fe0707837d81c345cca0e188e1a46fb81bf81cec5fde1ce6936246f9132789d4971b87ff83f6d0c443d2e1ffe077043110782824821239123c84840483023ac2a92251a09b409b62d130df71ced0cc70f2d0a5b02960f56821b04118248219b114c60a662fab0cc70940866a82f6219b10c8c0f264c0a8cd683c823fdd0f8c9815206b0caa19ad091f466ba34d80d440d5206ad035981afe0dab037101b980ddc06f206f7864151b7c86e1469d01a800d600d7a06d3037681bd40d930c8a0649c09348a6e04a7264bc0cec85400a990bd7462b8278d162c868142890180816ae327e08008bd7466ba178014fe185a4c8b819d914de0c5704f1a2c59082c0602040922118c1fc2f5d0c6819081a35091f45eba335d0bac0bae0be30585c0cec849a431a0346930b48b2e44ff22dbcc2e4247d19ae98504c7b0637d17760bd342eb02eb82f8c0676424d218d01a3485b630b5091f466ba175017a685e005df812690cec97cb062b863891a7c06d4058b216a0169e094e4340a1ac90d4037ba1ac606f60bc3094e82002247d19ae98bb4b9321780177e1617024d219d92f960c570c630204909a405c6042f02b6831068424469d012011b1e0a7b0a99069e1ac5040042620278d0d7c8d7e469f01a801ac60daa04a7220ac58b4247d19ae9890453f82a3c14f605400be3012690cbc067645e9a315c31420b1642c521648164c040045eba2bc8157e056005f3a204909ac307a08008bd746d3a1b511b54869e069f01a801ad60d63037b035f8129c868144f1a18040a246212123e8cd74c3381269175c0a6e05e9a2efc0cec8c570c3c061d4c41c20a84c94353c0d600d7a06d3037a8129c89e3458b21a05105c051211cd187304a721ac11a740d8f0a990bd74236023680a988d8f469d035a81af40dea04f1a1a050c02264a17ae8cd742f00616917a685d6033b218d01a3489fe4597214700c1c32fa0bc0258a155c1165201d04d1053d8a3a862f829d827b421981226962e118d05ea42f018428336239cd1cec913646f9037dc0e8c0e960335233590cc0442618645f3617ac95d90bd5090b0a4d0cd74c1a052bc17ae98340b4382f4d0dbc8d3706d581b88c16c2f5d1bcc8de7469d01a780dac0dc70b988b2e82002247d08ac08aa0409234d91a768d37034f01a900d5c08c74449849a82f6219a9302e335a1a7406b0129d10a518fd11820c830b460c830ca706630bf68200a1d191d248df2037f01be01c2c070a08a397328200a124111a6046a1237066c463f2317c19f48cbf1a4f07414743237c81bee0e93074791fe870b238691be406fe03a303a5c95543a5c8ff417b1160c858242b316da870b255251be44eae11dc14181237171b491c2451d2a641d1a171c3c6a0c848641462d908a8248219b10ba205d20b7d040142b205d551cb486fa0703039881cd40b1e45b3220d8228437e83a443dbd195408ef066b214611d1c86fa0e41068c13fd0c2e17cf04fa0a99091f466ba29b814de53ca0cac343e14fe054029ed0a6e0a9916df44ef235291a7435ea13a6278a0df40e9a1a1f0bd7466ba1890189406260225011890d488d4a469b834e81afe0d7a027f22a3c4f1410010dbc86e0469b834f81a6c06a60231223190890085a1025091f466ba297814be15320a988a6f0bb10400469b035980da00dab040922589160e08461655098a17cf0401424822d182f0a9285039621cb91be40dfa037c038581c264a7616a41a06168c5b8a0b4805ec45832160915945b6a0b401faa0bd8866c4bba018f918dc063805fb233e919560bb21a1f05ec43362316c18bc0bf6467d22f18b68c1768687c1a786ab411482564225cbb4413404ff42f5d19ae8a6e05d701531129c8540046d019d918ae068144f1a180464fc29b81124278a17ae8cd746250312c2cb41690b4b410011bce973c434f0223c1a76204a123e8bd747ff810c00988088f0ba08176114dc094a04f1a20bd17fc18b219ae8680067f89e38353234f8370410010de48de7469b81a780d480d3b02312231d11545c9e275e550a18ce2f9e08008d5a4357234dc0d3c06a4069d8231910b4043010250bd7466ba2f4d0bac0676431a0150013fc9034068d2306c65f456cc294c1717080306601a4f14ae2a8506c80a9906a446a5a34dc0d3c0d5a06ab161c88c604018320a16712dca1d06123e8cd745d502eac2dfa049a4b77235691a260d3706a98377809148b56199d091f466ba12b80bc20913433b24af46a9c451c275e45c20bd896d82d990b462d5d0e6a0739141483030bf6848fa5b1c66bc17b10b348b37430a0422417ec8aca163f0df21cc70b460b5e02b882c144c892cf4274a08940a12118f04004409222acb52c2b985fb4224c463c396d1cbc8df7037f03a180e304cfe2d5e3a1a0cc806361a4f040045eba2ad85a5c2e3c160c840145c796bf8565841185d502eaca7941cb11cb68df206fb83a4c1d0c5a9227860ace082308b70823072c472da37c81bee0e9307431042823f081286fb8e5b84632231d115408920447901f86fb8e2e89b2a37c81cc60e93082123a191bee0e2e072d96a1850908c6832124224320c1c38256417b1264489d24b4aa5a340c24058046070bf684bd8226c465c2e3c0ac82c1a0802932244e925a340b00859c441d810a0208c10050bd88ae302b902fd91334104619ae8d2a069586768248238ad1c5e8df206fd038581c26114704a32241c247410050bd88996026502fd9136e10460d4886a6469b834f80de406e00b0b8bd68200a21dc087010460920866c45e58298c0a64049c024f025f8557c19b119ac930608850c7e85cb95b882002231d118c8826041f881283520354cafdc2f5d1ffe06ce06e902bed15ee8bfb186d0bd7466ba2f7c0be019da0d480d532c5f040045eba2ac80eb8077603ee01f80af5c581cb1dc36691b3c8d37069f035681aae58722c6c05ea46dfa1a780d9c2bde2c4c2bde130e289e08028411443da1be11be41c02142657ee23fe355a08028411437c237c80e00074109e5087b86cd21b391b3c8d37034f034f81ab40dbf06ab82f59123e848a4489a2528095c126a123e8cd742f002efc09348baf0ced06f846fb237ed1be40df7037f01d041d2c073c080715d8866ba34a81a560a96033b21bc90de88d37035001a901aa60d5f0245257c0489c1be11bec8dfb46f9037dc0dfc0741074b01cf08214247d118c88c744ad8129024d4335d12ec12fd2b99061e061b8bf6839e0bf6848fa335d1ab406f2024d219d91756064a256512b00b590df6082304560449049a85df94f685a31042866ba56d9175e06a44353234dc1a7c06f206c9019d90d18153215ee8d9a4367234dc0d3c0d5a06a5836fc17ac85ea450915b686cd21b391a6e069e06ad0352c1b7e0bd64adb05ea86fda405cad9c247d118c95ad118f06f846fb237c81bee0746074b11fe84af8252c24d450492b4a8e7649d4a37dc0e18451e294014ed04bb0546511ec15490ac9a14180a180f47421a02bdd0d9c869e06a581688118e844a1f5d091f4248216881f5c957202f521b791b7c8dbf469b834e80d3c0d5a06b30353c1b0e0da603670242c15ee87c2421a0241c1e8e894644a38126911c6053e0a98a2589174e08be16251540469b835680de4156907e3a52988b8437c80e8c19aa0802891f4248217b119ae942507a3a4b4422e089070707a1c211c26894646f901be81bf40947037c039fc1c5e049a4208a27490bc204ca04cd019d917ec8cfb06370318863f410051c2c870c46f9037dc1c1e0df6048f223b8208c35381b0c0d9a036f02bdd17ac843405d382eb81e8e88e308b8254c51c1e8df21c2d04014248245c1120e0e0f43842384d128c8df2037d037e811d606f80735038bc082289d244c3020ec132e0b6a43dc229a8192428aa080285ec42472383d0e108e124709a52981be406fa06fb837e81f8e86f8073f83a181c5e041142d1050941e8e850c0991227490994099a05fb2284818dc09b3063f21eb918c48cfb2203050c1e8f091f466ba2eb80bac049a433b2357d0d401bd20898251a295c0fc744bb0247d0bd88fff0a1283d1d0a18132746f903858275e8e124709a37dc1bf40e86071784c8913a484d004d901368136e098603d721f0917ec8a0f053d8302809980c7e43dc2318c14d4054c46c72363d0d908d93469b834e80d3c06a006ad035fc1af40dd6036701b8413fc8af745eb217a912be08be024d2278d175e0bae0c5905d60ced14a6024724ebd09040e16488e037c80e8c47fa1c1e870a46f901bf81d260e9223fd0401425c02aac228e8e164386238691be40df7037f0383c1c56074103a3037d81d2e11fe07e3a5150290c1046080285ec4991210a8136e12250b030401448fa17b1284a0f4749912274909a0085204d901368136e0986048da1eb90f848bf6446b823bc141e0a7b060501ee118fc8a6a0631815311b1c8d8f43642364d1a6e0d3a034f01a801aa40d7f06c50361c0d9c06e104ff228a915ec85ea44af83258199610e5047f8a3f848fa17b111dc091b447b050941e8e932244e921340130c099704cd01ee117ec8a120535026cc0c2409b603d7231f90f848a7b0629815311b1c8d8f43642364d1a6e0d3a034f01a801b140d4f06bd0361c0d9c06e1051fa278d15ec8bd644a58332c11c628aa08680af746cd21b391b3c8d37034f034f80de40dbf06f102f59279217aa0b480ace02c0a2ddc0cd88bcb22fd140645558451d1c2c870c470d237c81bee06fe03a0839d81d2e410a12ec13a909f3050011be40e0f22e10401437c03a4c082288ee048f238491c26870a46fb837e80dfc0e86071783a4823fc0fc749f603d1d14264efe0bd8850c0991227490c82899a267513ab46f9038581d2613af470921c291bee06fe074303a4823fc0fc749ab82bdd1b3486ce46cf234dc0d3c0d3e0379036fc1bc40bd642f524f241e8e850c20850cd7495ca1868199e8cfe0689867682f621609160c8574244b0cd7421a04ae515ee8d9b4367234e80d3c0db706a5836fc118e8bd642250224819fc17620920848e448f2120888ac383c1214123a080284904739a39d90e788df206fb81bf81c1e070c06fd81239123c88eb0477025190904104625dc0af7442b84b642722138844bb135785558451d1c2c870c421a037c81bee0f47473b13658200a17b108680f47428604d8826ca8df2037c038581d26041149a2810050920866c42472247908380474023b02749128c87164717212d00df40df703930394c1d0c0aaf43212409c0d0c14f20bd88e2b03a0933f8200a39cd0e788df2037f0383c1c560dfb048f2274908381046269e8e73473b237c81bee070c08a384c9c84f417b12642043407a3a143021be132746f90385826728e124709a37dc1bf40e860717819090c82932244e9230280c242fda0802849042472247909040852046b82519264490bb0717238bd1f8e8df706fd03a180e9011400c8304014707838ac091c8852028604e882f622aac228e8e16421a037c81e8e8e2b03a08274909d092db0c8505a225a505824583219050c84861103020bf686f9074183a0a3a191be40df7073983a4c1d1e45020df08df646fda37c81bee06fe03a303a580e7845021a540d2b033b21bc91a6e0d9a15ef06f846fb237ed1be40df7037f01d181d2c073c2555091f466ba36690d9c8d37034f035680de40dbf096f02f590bd48bab05d5012690bc219da123e897204b9849a8605026dc5fb44b200b443eba19ae8dab037901651177e19da258e3eba0802849043a0a3a191be40df7037c038581c244a7612ec05d4022502f5925802c4a0ba80bd642c4242446df436690cec8d370de5066c468f01a445bfc186815ec866846cf234f86f142cbc0b302dfa0b588bd6436c234e86df42a38557c366d1a741b620d3c36fe0bd892350cd90401424823a4d1d2c8e9746f9037dc0dfc0e0f06fb03868091c891e48a4841182e10463824f8127d0945123686f90e938200a39cd1cec873c46f9037dc0dfc0e0f0386037ec8b9c19b122ca128105c5844e47e3c242815ce048e482005828749245ed0dfc090a207d085724e10aab08a3a38590e188e1a46f9037dc0dfc074103a3039d81d2e464a0802866c491ba2128084c084e042582e2c170e097607e3a1f612334125c4739a39d91be40df703a303a5889cc12410cd8923843a323a391d248df2037d01bf81c2c0e1f039b039ec1d260e9a03850246911d60946491e033e90ca4123e491f82f1c12de8b7e454d02d78687c314c84ec17b1224248ea0a8c05e412df0c7e42a710bc88f805ec891782e1c3ec433590cd486600331033e90ca22fda23d28506050b014300aa207ae47a3a25d824441224231b056617ed11f708f691fe8200a12410e8c8e8e4749237c80df406fe037c038581c76070e039001c28082284180419823b81234890b048381f09143e09464268828b8095887b845d98261c1f5c84e04225035c9118e869e1a9705ec4336233590cd4865206538441067d417b11d268e9646f9037dc0e8c0e76066b219a9194e447a0cd88e7346f901d1889cc10050cd891d44739a39d90e788df206fb81bf80e680746074b037ec0822841a047702e2c1f8e913643352468c8914100523320411421d020cc083408ee07a3a284c1716097607e3a466823828e9346f901d182288118218fd05ec4336241090b440fae48d02314c207a114443a323a391d1e8e9246f901be81bee06fe070b01c501cf60e6a073f8394c0e141157048d22fd915d411a308b00cfa8336219481a162daa0bd8866c463f245010c700c6e2315113f0cd906f846fb237c81bee074103a303a5817160fc748a20450063f434cc17163f1e10de087608230e8e467d22fd90df40cab073d0c0f86f9038588a3c17b119ac866a4653910c85b3216d10d081772080287464749237c80dfc06f8070b01c28229810460a988a7f09350401424821239123c89070475823b8128c84114386237dc6fb43a4d22388df204838383c247412410bd88907048582458128c915705fb219908a9c17b1180e0b6a45d3908f82f622fd918c48c2a429d0137115162abe0920848e448f211d0120e251a0920897704bd094682f6233590cd48c07223d11130cd907414743237c81bee0e930747833590cd486522245066c4739a39d91be40df703a081d181d2c0c7e466b219a90ca444460cd887414743237c81bee0e73074983a3c885c198067d4316817ec86621855066217ed0c5b17ed04904749a3a5d1be406fe070783868881c23ac4a3417585e9c19a922200d1e19f505ec466b219a90ca2061017ed0cd648840341c67d417b119ac866a4603832fc5fb4251911d6247a123e8cd74629831781f5c844a0589a1b491b4c8d37069d035680de40d4a06df019d908c48d2a022b02f59175c126a1c2c870c46f9037dc0e820e76081e8642866ba36cc0de405b842ef067686150bf68749a1d291d2c8e9746f901be81bee06fe0707838ac0e820710073b03868219e10cc0c850c530852019050d280d33054f83f1d0b4243161a7406d816b50490448501239122e85c2046b842ec128c88b705e3896f848fa335d128e08ea047581ee10fb08c9a02d7236bd0db08d37069d035680de40dbe024d217a917ac85e105d50676869b86de83170bf6884ea17b118dc0bf646050274808683d1e0bd88c73063701eb917ec8a0f062d83eb90b40044a0463a4230589c34e86d3434dc352411280b1088c746d3234e86a5431b85fb417b10cd88c5b062f10218200a12411d268e9746f901bf80e080e1a04652232d109e4156080287444828a1bf8109e0e0b11950401424821d051d0c874446f9037dc0dfc06f8070b038481c164172080284904749a3a591d2e8df206fb81bf80e080e0f06fb03868119488cb4208a20d80898091744b3894684590245d12a4251a0b3c2cae09208741474321d111be40df7037f038581c240e0b048ba232911968952045909468321240f4320c384d1bf41cba0e14123a18dc05ec433622fd918b4063819f50638062f0cfa8663866a853d813444ff417b10cd88c6f063902fd918b433ea14d4098713c705ec461f018705fb417b10cd886424320a18b818be0bf6431b0cfa82002247d1e8e07a62025040142f621328132c400e0dfc1cf20800891f43e503e781024849a469da1a78357419b11a5e0d3219f5040142f62274909d084ca04cb026c813660bf64208a1cf10dfc37ee

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21879 25974 == neg 8 ||| pos 17 ||| neg 22 ||| pos 28 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 96 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 17 ||| neg 22 ||| pos 28 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 96 ||| neg 103 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21879 25974 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 15 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 17 ||| neg 22 ||| pos 28 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 96 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b17 : f 17 = false) (b22 : f 22 = true) (b28 : f 28 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 34, 45, 56, 65, 73, 97, 193, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| pos 17 ||| neg 22 ||| pos 28 ||| neg 32 ||| neg 36 ||| neg 48 ||| neg 96 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 34/2=17 by decide, show 34%2=0 by decide] at ek; simp [b17] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b17 : CertH5.Sinz.extAssign p w 17 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (17 : Nat) = CertH5.slot 16 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (16, true, false) (by decide)).mp ⟨i, (coord (q i) 16 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b17 b22 b28 b32 b36 b48 b96 b103 b107
