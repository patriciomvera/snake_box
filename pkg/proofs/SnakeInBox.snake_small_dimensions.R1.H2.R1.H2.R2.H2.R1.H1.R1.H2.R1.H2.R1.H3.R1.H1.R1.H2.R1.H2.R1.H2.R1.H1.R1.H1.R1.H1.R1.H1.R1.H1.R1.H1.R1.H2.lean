import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 4496384003) (.fork (leaf 4496449539) (leaf 4496580611))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (leaf 118482109704489460334379140)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (.fork (leaf 119691183188128672001376388) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120295719821861886777966726)))) (.fork (.fork (leaf 1187857) (leaf 44531361898509)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 3959676955)))) (.fork (.fork (leaf 6107160603) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 10671579283)))) (.fork (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 122606352326811) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (leaf 35736342749201)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 123708011454623))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 55528894341157) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 126945623585576177102004386)))) (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 1384489) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 128104984289447)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 128104447402121) (.fork (leaf 128104984289445) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 1417261) (.fork (leaf 33538124898317) (leaf 33538124849165)))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))))) (.fork (.fork (.fork (.fork (leaf 130303739125925) (leaf 130304812884139)) (.fork (leaf 130304812884133) (.fork (leaf 129361999467265690067828876) (leaf 1433647)))) (.fork (.fork (leaf 34637770743823) (leaf 34637770711055)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)) (.fork (leaf 96218744414351) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 106114751766697)))) (.fork (.fork (leaf 132504104607917) (leaf 132504104607913)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64324987297813) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703)))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135801968418983) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 55531042054213) (leaf 46734143692805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681079912863791333380)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286625992909299906) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127008023044231)))) (.fork (.fork (leaf 137221566956385805480247430) (leaf 137221566992414602499211398)) (.fork (leaf 57729259987013) (.fork (leaf 44535120453641) (leaf 99135164195684672269221896)))))) (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 113813212455051) (leaf 138430640403998419151503498)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 130306960629963) (leaf 130306155323533))))) (.fork (.fork (.fork (leaf 130306960629957) (leaf 130306960629901)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 1695823) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 44535523123217) (.fork (leaf 101553901350691461298487368) (leaf 123709085573325)))) (.fork (.fork (leaf 132505178595533) (leaf 132506252353743)) (.fork (leaf 132506252353741) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 64327135158341) (leaf 64327403610181)) (.fork (leaf 64327672045637) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 135804250415303) (.fork (leaf 135804250415255) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 136904298930391)))) (.fork (.fork (leaf 142661511833270045606740120) (leaf 142662397276985583665217688)) (.fork (leaf 142662397308512430458470552) (.fork (leaf 142662397308512430324252824) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 105181121531399715726917660)))))) (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105785658228184424664186910) (leaf 105785658228184424664121374))))) (.fork (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (leaf 140202699579599)) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538517150))))))) (.fork (.fork (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)) (.fork (leaf 123710025212113) (.fork (leaf 123710025212065) (leaf 123710025179297)))) (.fork (.fork (leaf 123709890961569) (leaf 123709622460577)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235)))))) (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7718330435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15369789635) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 64328209031237) (leaf 64328209031205)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681061) (leaf 134705544192165)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 136905372803241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (leaf 1941613)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 139104396091621) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062)))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773452463)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 132507192107241)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 141303419347177) (leaf 132507057856689))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 1990771) (leaf 67627817787491))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 151125025727869210456785108) (leaf 151125025714356761367576756)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988822)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 136905775554793) (leaf 136905775456473)) (.fork (leaf 136905775325369) (.fork (leaf 136905641238745) (leaf 136905641238713)))) (.fork (.fork (leaf 136904835801273) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))))) (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8389615723) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (leaf 8523833451)) (.fork (leaf 8523833435) (.fork (leaf 8255332411) (leaf 8255266907))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 2089087) (leaf 70927023825007)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 116061638510497148659695712) (.fork (leaf 141304358904001) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4276485) (leaf 4210951)))) (.fork (.fork (leaf 4276487) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4210995))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4227397) (.fork (leaf 4211015) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4211023) (leaf 4292943)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027)))))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4211047)))) (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 4309353) (.fork (leaf 4292973) (leaf 4211055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292975) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4292993)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4424077) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4522399) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))))) (.fork (.fork (.fork (.fork (leaf 4555183) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4489661) (.fork (leaf 4424129) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4407755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))))) (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4522495) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))))) (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543928876) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 14362001427) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))))) (.fork (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115)))))) (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 94569274638376) (leaf 98967321215016)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 117659019165736)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 11543470124))))) (.fork (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996)))))) (.fork (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 131953475846196)))) (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))))))) (.fork (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 16107044923)))))) (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))))) (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 113263388508236)) (.fork (leaf 117661435084876) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 117661569302606) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 131955220676686))) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362042454) (leaf 14698594390)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 131955757547606)))) (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15033172059) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))))) (.fork (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256)))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15d91c78c2b1451e31fc51878c784441e308cf1fb8c2fe45ee317311bb8c350c4ee31f891db8c29cc56e3167319b8c7b4c46e30dd31eb8c58ac5ae31f2b1ab8c5c8c4ae3095305714e5c618e2297184928c5c614c621718fff8f9c61b522e71860c8d9c67d622671848b8e9c63ede2a7191808c9c612d2227186bd8f1c616f62c718bbd8d1c61b5624718bd58e1c610d628718b6d8c1c613762071863d8fec62fb62fb1869d8dec61b0e27b18ef58eec618762bb185438cec6141223b186aa8f6c611922db19c608d6c6119a25b18b668e6c61b2a29b18ff18c6c62faa21b184628a7827d630c011758c31c46d6316ad1358c298c756330311558c8c04656309e51158c579479631de51658c305c696327311258c2824716325311458c31ec61630cbd1058c36ac7e63093b1798c221c6e63353105ea49cc614c63b318af58acc62fd633318bd588cc62cd63d31869d8b4c63d0e3fe09a98c5b343fc5253186388e4c6124a293185318c4c61192213186268f8c63e5a2e31856a8d8c62d9a2631865e8e8c611122a318ff18c8c6110e223186438f0c61b562c318bd58d0c62db62431869d8e0c63eca28318b6c85f5260630c711018c24947fa30a6317e8c35ec6fa30b7b13e8c5dec77a30dab15e8c5eac67a3086b11e8c31ec7ba30d8716e8c77ac6ba30a8712e8c32f473a31fe314e8c5b3463a336d110e8c28247da308c91768c31343e5936d1849289b462c2e3ad185ab8ab463cd232d18b1288b463dce3cd18b298b3463d8a34d185fc89346108638d185188a3463cc230d1938885ec241a30c011fa8c31c45ea30c411ba8c5b844ea309e11da8c260456a3230119a8c2dec46a317ab1ea8c5f6c5aa30d3b1aa8cd5044aa317d51ca8c23341b29295185fe8c5463bf6215185fd8f9462ff62e518ffd8d9461b5626518bd58e94610d62a5186358c9461356225184f58f14615362c5186cd8d14617b624518fed8e1461276285186bd8c146110e205184c38fe4610362f91866d8de461ad62791844d8ee461b762b9184ed8ce463cf6239199488f64618e22d918b568d64614c625918fff8e6465e22299186c28c6462f0a21918b178fa46165e2e919c10827626d230c711348c298c75230d851548c5e1413b13291860088a46124a3c918b568b2463d92349184e4892461b923891848c8a2462f4a09d89848c2764412316bd064c4fc461aa60ae29788cf98466213711850885a224e231eb31d88c2de456231ed30b054cc461802231186388f4464c222d1186208d4462dc225118f708e44613c2291184c08c4466a8221118aec8f8462faa2e1184668d8461ad20d949308c300474230c711508c2494642316ad1108c298c78231fff1608cc38468230a091208c2324702327e11408c579460231de51008c7dbc7fc30bd517f0c5b346fc30cbd0ff149f86124a3be18b568af8614c633e19c6088f862d9a3de18ff18b786118a35e198f0897861ad239e18b9e82bb253c316d90fb24c786180221e184928fb8669c22ee18bd28db86123226e1858c8eb8613822ae184a08cb86197a22e185488f38615422ce186aa85f5269c309d91270c2f6471c30c991470c2a444ec130e186008838618e23f618b208bd8615e237619e908f1824ec30c711db0c7ffc56c30a0919b0cf58446c316bd0fb74f58618022d6184a08d586718225618f948e5861022296186168c5861a3221618f6085a227cc30c011730c5ab46cc309911330c7b2474c309c91530c5a0464c30b811130c35841a313c6186008b18618e234619720891861412386185208a1862ece3061840b881862c2e3fa18bcb8be863cae37a1854089e861b022ba09dd0cc5043ec92ba184928ce86155a23a18b568f68613222da186b08d6863cc225a193908e6863df229a184828c6863e0a21a18bd28fa863dce2ea185ab8da863d8a26a185188ea862f622aa18f598ca863da622a185398f2862c162ca184658d2863f1224a18f088e28617b228a186d48c2861ad220a185bc8fc8615da2f2184a18dc862dda096c9390c90842d593b218b1287d92564309251990c5ab446430d6512104f48618022d2184388d48618e2252184928e4862d5a292184c88c4863c9a212186c48f8866a822e219c608d8865c82262185048e88614822a218b0b8c8861502222186c08f08660422c2186b28d0861ac22421858c8e0861ad228218f9e82bb2604309251010c298c7f831f2d17e0c21346f831fe313e0c224c7783162515e0c2494678316ad11e0c26447b830d6116e0c79846b8336c112e0c7d9473830b1914e0c5c6463830d6910e0c2bb47d8308a91760c2aa4198936c1849289b062ffe3ac18f7c8ab063e0a32c18bd888b061a1a3cc18f598b30610ea34c18f69893063e960b4c9c60c249451830a631860c232441831f2d1fa0c31345e830a4d1ba0ca9044e830d551da0c7f8c56831f0519a0c5e9446830bd51ea0c34345a830b750b294d5061802254186388e5062dc2294184f087f526283091910a0c27647c831f99064c4b90618e236418fff899062c4e3a41848b8282254830c711920c249444830a631e20c2a2458830a4d1a20c7d94488316250ff14e10618e228418f978c106124e2041858b828227f0308fd0f1b4be0611fa0cee9bc0c33dc4f0316ad1dc0c2f745703083719c0c2dbc15d9238184008f60617fe2d8185db8d606143e088092c0c35ec7303177b14c0c36ac6303086b10c0c31ec7d031deb1740c2a1c7c013681840089a0610e23a818bff8aa06196e32818f5788a063bde3c818b9f8dc0259030d3d1a40c5af449030b990b074e2061002288184388c2063ffe2081861b8fc061a5e2f018bb78dc0611e2270184408ec0610e62b018be982f4a66031e4304b648c062d5a3d0184ee8f0025a031dfb1a80c7fec4a030dab1c80c31ac520309eb1880c221c42031e7b1f00c31c45c030a631b00c22b44c030cad1d00c213454030c4d1900c7f8c440309cd05044f00617ba0aec9600c2004680308711200c5b4c70031fb31400c22046003082f1000c5bbc11e1) (ReplayFast.packedGroup 6 0x297986d58c5e618d6217986bd8f9e63ff63b98973cc30046cf30c71133cc249474f30a63153cc84e464f31e5d113cc7f7478f30bdd163cc8c0468f30c19123cc5fa470f30d7b143cc2dec60f3177b103cc36ac7f7317ab17dcc21ac6f731e5b13dcc31ec7773080715dcc361c67731deb11dcc2a1c7b730cbd16dcc7f8c6b73313912dcc282473730d5114dcc5d446373161710dcc2d5c7d7324b9175cc22b46d730949135cc219475731e65155cc594c65730db9115cc798479730c0d165cc581469730843119c492e6124a38b98afa8a2e63cd230b98b12882e63dce3f398b298bce617f23739842189ce62f063b398ba48ace63cc233398fdc88ce62dce3d3984e88b4e6150635398fd8894e6164639398bd98a4e614660b2a989ccfb441249213985fe8f8e63bf62e3986d58d8e61af63c38931cc309419f13a3984d98a8e63d72323986e98282a44730c250fb24f0e6704216ac961cc9f6468730c01121cc5ab4707315e5141cc779460732b09101cc2f547fb3245917ecc5cec6fb3166b042d49f66124a3bd985318af66753233d98fa488f6657323dd993ac8b7661b5635d9849d897661af639d984438a766130e31d991808876617fa3ed98ffd8bb6618d636d98f3d89b663e5a3ad984268ab663fc632d98f1288b6661b216529e6cc5ab459b31fd51a6cc2f5449b30c911c6cc217451b30b7506ca4c3662d5a20d98f9e8fd662eaa2f5985768dd6610ba0bd493acc31c476b30a6315acc31ec66b31dfb11acc7cb47ab30bfd16acc21346ab3175512acc277472b3230114acc2dec62b3177b10acc5eac7cb3086b172cc5f6c6cb30d3b132cc361c74b30a87152cc7f5464b30bd5112cc7f8c78b30c91162cc312468b32d4106ca49166124a38598b488a166144a0bd8982cc366c40b30b9b1fccc36ac5f3317ab1bccc77ec4f330b7b1dccc8c0417f92b9986008ce66124a23998b568f6661b922d998b488d666144a25998eec8e6661b362999842d8c6661b5621998b358fa6618f62e998b9d8da663e5a26998baa87f5275330c01154cc5ab465332f19114cc221c79330a87164cc36ac6933086b124cc77ec7133177b144cc2ff461332301104cc37247e331f671e544bc6618023719849289c662d5a3b1985318ac6613223319947488c6643d23d1986d58b4661536351986cd894661af6391984c38a4665dd2311991808846615023e1986c08b86617fa36198bfd898663ff63a1984358a86618d6321986b58886611363c1986dd8b06613b634198f3d890664bd238198f968a066109a30198ff1880662c4a3fe984ec8bfa62ca637e9864c89fa66bd23be98f828afa61ac233e9868688fa61a323de98be18b7a611520aec9af4cee84124925e984c88e7a61ac22b2094f4c249463d33f090531487a63bf63ee9954482ff25dd30c711b74c24944dd309eb1d74c35ec55d30a091974c8c0445d308c91e74c313459d30bfd1a74c7cb449d31ffb1c74c31ac3cf528e986008c3a6124a20e98b568fda614c62f6986e48dda63ece306893b4c300476d3087115b4c249466d316ad11b4c298c7ad31fff16b4c79c46ad3097112b4c7a2472d30d4914b4ca54462d31e5d10b4c27747cd31fdd1734cc8a46cd31e411334c7b2474d309c91534c372464d316471134c7d9c78d30dd71634c28dc68d316811234c2e0470d333291434cf2a460d327a91034c36ac7f530d9b17d4c27646f5316251bf049ea618e23ba984928aea614c633a98b6d88ea613763da9863d8b6a6197a35a98ff1896a62c4a39a984ec8a6a6173631a98fcd886a610b63ea98bd58baa618d636a98b3589aa62bd63aa9841d8aaa6170e32a98b9d88aa671820a089e54c31c4595309251a54c221c49530c871c54c7a1c51530dab1854c5eac4153166b1f94c31ec5e530b9b1b94c5fac4e5309d91d94c28245653086517684cca6124a232985318f4a613222d298b668d4a6197a25298ff18e4a6110e292986438c4a61b5621298bd58f8a612d62e298b8d8d8a61736262984ec8e8a62f4a2a2986b08786264530a631114c7ffc785320d11614cdf24685337491214c58ec70530dab1414c35ec605308871014c8c047f931f6f17e4cbf84561137c9863889f2614c63bc98bff8af261b0a33c98bc288f262c5e3dc984978b72612de35c991808972616f639c98bd58a726173631c99b48887263bb23ec986d48bb263cd236c98f0889b26169e3ac98f628ab2617f232c9851888b263cc23cc98bd88b3263d6634c98f698932614e638c98b058a3263e9630c98fc48832616f23f4986a18bd262c860b4c9ba4c30044e9309251da4c5ab45693397119a4ca82446932a891ea4c321c5a930a871aa4c5a1c4a9317ab1ca4c21ac52930c6b18a4c2e6c42930d3b1f24c5dec5c931e9b1b24cde044c9323011d24c5af4549309e51924c579444931de51e24c7c7c58932b091a24c326448930d0f1c24c5f5450931e4d1824c233440930c2d1fc4c27645f1308391bc4c78444f130aef1dc4c2b5457130ac519c4c7f14471315e11ec4c5d3c5b1317311ac4c350c4b131f891cc4c29cc53131e7318c4c7b4c431317d31f44c7ccc5d130d4b1b44c7e444d130b911d44c5e541ae92a8984928ca2614c622899d048f22656122c8991808d22616f624898bbd8e2262f56288984358c226173620898b4d8fc26197a2f098b5e8dc263fc62709864c8ec262c4a09d89584c300466130c711184c24947a1316ad1684c57946a131de51284c305c72130bd51484c9cc46213093b1084c28247c130dab1704c23246c130c4d1304c31ec3e593a0997f08298a54130c711904c249444130c631e04c298c58131fff1a04c357c48131f5f1c04c245c50131f6f1804c337c401323011ff8c35ec5fe30b7b1bf8c5dec4fe30dab1df8c5eac57e3086b19f8c5b6c47e309bb1ef8c31ec5be30b9b1af8c34ec4be30d871cf8c77ac53e3169b18f8c30ec43e30a871f78c28245de338c11b78c79344de308cd1d78c5b3455e30a5f1978c7f8c45e308131e78c2af459e30c991a78c276449e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17dd13dac2874776b1e1915dac27fc676b17a111dac7b047b6b0d0d16dac5d246b6b160512dac21d4736b26b514dac793c636b1fb910dac21e47d6b08b9175ac2e946d6b08230b2949ad615063ab584e88aad63f6232b58f5988ad613663cb58f698b2d61ba634b58fc5892d62c9638b58b9a836d2516b0925185ac5ab4416b099d1f9ac58942ca52f3586008dcd62d5a273597a28ecd63c322b358b0e8ccd615da233584ce8f4d61b3a2d358aee8d4d6106a25358b508e4d613ea0d0c949ac318c626b16d3109ac2f4c7c6b1ed3171ac5f4c6c6b162b131ac22ac746b0b23151ac5c0c15c532358f59888d61b663c358f698b0d62fa634358b69890d61966383591c08a0d617c20b90981ac2494406b08651bea4ff5617a217b897eac34c42f6137d58b5689f56562a0a629deac30742d592bd586388cf56127623d5869d8f7561b562dd58bd58d75618f625d58af58e75662720a0894eac300463ab0c7110eac24947dab16ad176ac298c6dab0bff136ace45475ab3c95156ace15465ab0a09116ac27ac79ab15eb166ac77ac69ab17eb126ac36ac71ab17ab146ac21ac61ab166b106ac5c6c7eab1e5b17aac31ec6eab0d8713aac5dec76ab1e8715aac2cb466ab08ad11aac21347aab094916aac21946aab1e6512aac7f8c72ab165314aac210c62ab099d10aac2bb47cab161d172ac5f746cab0a1d132ac2e7c74ab1e19152ac27fc64ab1e61112ac583478ab1ec1162ac581468ab0879122acf4e43c9d385584928a1562d5a3055846488156189a3f95989c8be561822379592c089e5618f63b95853d8ae562cf6339584bd88e561b563d958bd58b65610d635958b3589656110e399584c38a65610363195844d886562bb63e959d4a8ba56174a369594b289a56133a31e49d4ac3004552b29c5194ac5a24452b1ec10f0c4f256124a2c958b568d25614c6249586b28e2562f4a289584568c2564b022095863d8fc561b562f15854d8dc561b36271584438ec56130e2b15860e8cc5615da231584ce8f4562ca62d158ff18d4561b7a2515864c82762722b0c01148ac31c4622b0925108ac5ab47c2b0bff170acd9946c2b0a09130ac2324742b3139150ac9604642b0c7b110ac59ec782b0dab160ac21ac682b09ab120ac7cec702b0abb140ac581c602b089b100ac25047fcb2f4517f2c8d946fcb1ef913f2c241477cb0b0515f2c7c1467cb0dcf11f2c793c7bcb09ff16f2c5d246bcb39e512f2c2674718939e58b568a79643ca31e5860e82bb243cb0c011f72c2ab45dcb16ad1b72c2ffc4dcb0b1d1d72c367455cb0b9f1972c20d445cb1e611e72c583459cb16a11a72c7bd449cb1e3f1c72c34c451cb0d431872c5ec441cb1eb31fb2c5ecc5ecb1ed31bb2c28cc4ecb08cb1db2c2cac56cb096d19b2c320c164523658b568f5963c322d658b0e8d59615da256586ce8e5961522083494b2c249462cb0a6310b2c7d947ccb16531732c23143fc53665860089996124a3a658b568a99614c6326584f5889962bd63c658ef58b1962fd6346586d5891962f56386584358a1962cd630658b8d8819618f63fa586c38be963f5637a58bbd89e963d0e3ba585968ae96115a33a584a088e96109a3da584328b6961aca35a597a2896963fc639a58f0c8a6962ca631a58b0e88696133a0aec9f52c30045d4b0c711b52c94944d4b20a51d52cc4e4554b0a091952c27ac454b15eb1e52c77ac594b0dab1a52c5eac494b086b1c52c5c6c514b0d3b1852c7eac464920a586008fc9618f62f258b3d8dc961b56272584358ec9613562b25849d8cc9611362325858c8f49612322d2597a28d496138209409292c3004724b0c711492c2494624b16ad1092c2c147c4b0d651712c29946c4b08ad1312c9604744b0c7b1512c29ec644b167b1112c36ac784b17ab1612c21ac684b09ab1212c27ac704b093b1412c33ac604b081b1012c246c7f8b089b17e2c28246f8b0c4d13e2cab14778b0d6d15e2cd714678b0d1911e2cbd147b8b094116e2c304442c135c5860089716538a39c59f6282502538b0c0118e2c3044438b17c10b444fb1618022ec586408db16135226c585088eb163fa216889562c3004658b16ad1162c2bb4798b3b451662c2504698b2f451262c24741a3138c58f9a8a316144630c58b4a88316106a3f458b50833d25e8b0c011ba2c7c844e8b0aa1041a4ed1618022b458b548cd161822316091a2c30047a8b0c7116a2c24946a8b0a6312a2c2644728b305914a2c95e4628b313910a2cb5e47c8b35411722cec146c8b32851322c2ff4748b1dfb1522c5fec648b0dab1122c21ac788b09ab1622c27ac688b0d6b1222c226c708b2b851422c2cb4608b08ad1022c7a347f0b0d6517c2c28246f0b0b1913c2c2a04770b0d8106b04ae1618e23385853188e164b0a3d858f968b6163d1a2c389ac2c288c2ca5258586008e616124a298584328c6161aca2185858c8fa1612322e8584e08da1617b22685961c8ea1615222a858b4b82502650b23011142c5dec790b086b1642c5a6c690b0a871242c5af4710b0c991442c8214610b37050f964821618e23f0585318bc163d1a29e89b82c24944e0b086504ec4ec1618022b0586388cc16124a23058b568f41614c62d0586d48d4165cf225058f468e416171a29058f938c416192e21058b4b8f8162e6e2e058f778d81613c6260585968e8163e5a2a0585ea8c8163faa22058afa8f01612922c058f328d0161aca24058f0a8e01613422805852e8c0163c22200593fc8ffe617fa2ff991fc8dfe63cc2169e93fcc5ab477f31dfb15fcc36ac67f30d7b141048fe610023df986008b7e63fba35f985ee897e6460239f98bf48a7e618fe31f986bd887e63ef63ef9847d8bbe62c0a36f986d589be618d63af98b358abe63cb632f9840388be62cb63cf985358b3e6128234f98f34893e61a8238f98b678a3e6117230f98bc1883e617723f7985278bde613a237798fd889de63d663b798f698ade62da633798f1988de611023d798f1885c825af3093b1abccfe641a752579863d8e5e63cf6) (ReplayFast.packedGroup 6 0x36bd8f5e87f8a4d7b0c011d5ec31c4557b38bd195ec2824457b31391e5ec31ec597b0dab1a5ec26ac497b0987139e4e2f6180228bd8af58c2f63bd620bd8bd58fcf610d62f3d86c38dcf63f56273d929e82502767b0c71159ec35ec667b177b119ec36ac7a7b086b169ec31ec6a7b1deb1cea494f61802393d86388a4f6124a313d8b56884f617fe3e3d9aee8b8f61412363d84f5898f62bd63a3d86d58a8f62f56323d8b8d888f63cb63c3d863d8b0f62fb6343d8b8c890f63e5a383d86ca8a0f63d82303d8432880f63cca3fdd841a8bf762ca637dd8f0889f76137a3bdd8f0e8af763d8633dd8b4788f7610f23ddd86e78b77610722b5c9aeec30044bbb09251ceec2ffc53bb08c918eecc4e443bb0c111f6ec31ec5dbb0a7b1b6ec59ec4dbb0dab1d6ec5eac55bb086b196ec2f6c45bb081b1e6ec226c59bb0d951a6ec5c6449bb08351c6ec26f451bb1ec1186ec784441bb168f1faec5a245ebb1e691baec20e44ebb0d451daec373c56bb1e4f19aec27e446bb0d311eaec5ec45abb391d0f594d5762d5a255d85968e57618f6295d8b3d8c5761b56215d84358f9761af62e5d8b838d9761ad2265d85768e9762fba251c952ec300464bb0c71112ec249478bb16ad162ec298c68bb0bff122ec5e3470bb0c4d142ec213460bb0a09102ec27ac7f3b15eb17cec77ac6f3b17eb13cec36ac773b17ab15cec21ac673b166b11cec79ac7b3b08eb16cec5c6c6b3b1e5b12cec5b6c733b09bb14cec31ec633b0d0710cec5f6c7d3b1e07174ec361c6d3b1fab134ec296c753b177b154ec7a1c653b0d69114ec2504793b1fe3164ec2bb4693b0d41124ec224c713b16a9144ecf7b4613b08ad104ec25247e3b0865178ec79946e3b0d65138ec594c763b2c1d158ecdcb4663b17a1118ec7b047a3b0b9f168ec30346a3b3e1d128ec787410c5391d991a8a4763da6311d8f8a884763c6617209f0ec2ffc5c3b09ff1b0ecbbb44c3b16051d0ec21d4543b0823190ec9ad4443b08b91e0ec36e43c9d2c1d8b568d07617fe241d850e8e0762fba281d85cf8c07613fe201d97768ffb62c1a2fed8f308dfb62c0a27ed843a8efb610462bed935a8cfb6117223ed85dc8793a7bdb0bff16f6c57d46bdb092d12f6cd5b473db17dd14f6c306463db0b9f10f6c27fc7ddb174915764bbb61b2a36ed841a89bb62db23aed8f348d61255db0c631976c798445db16051e76c343459db346d1a76c21d449db1f511c76c7ec451db1eb31876c26cc41db1ed31fb6c374c5edb1f8b1bb6c5cac4edb164b1db6c5cd456db0ae319b6c5c0c1b69236d86008f5b617422d6d8f50820d26adb0c0112b6c5ab472db0c8114b6c350462db0d6910b6c2bb47cdb16a91736cdcb46cdb17a11336c206474db1ec11536c5d2464db346d1136c783478db0d951636c5d5417a9346d8438891b6124a386d85ff8a1b613fe306d8686881b62c0a3fad843a8beb64d6a37ad8f2789eb6615a3bad8fb28aeb62ca633ad84a288eb610863dad84118b6b616ea35ad8b47896b61b9e39ad841a8a6b6107231ad8f08886b6455a3ead8fd88bab62f6236ad856889ab63c623aad85188aab6470232ad9d80823c2455b1eb31e56cc8d4595b1ed31a56c78c4495b1ff31c56c582c515b0b3906bc4c2b6124a20ad85d28fcb6184a2f2d845c836e26e5b17191396c2494765b16ad1596c2c14665b17a51196c77a47a5b17d11696c594c6a5b0c5d1296c2bb4725b0a151496c33541041312d8600884b618e23e2d85318b8b64d1a362d9f52898b62bea3a2d9f268a8b62f1a322d8626888b6109a3c2d85048b0b613d6342d8af5890b63bd6382d8bf58a0b61b56302d8bd5880b610d63fcd8b358bf362e3637cd84dd89f3613f63bcd8f038af361b0e33cd8fd588f363d0e3dcd8ff18b7365e9a35cd84a089736519a39cd90e68a7361a3231cd8f9482ef2439b0c011f66c24945d9b0bff1b66c5e844d9b09c11d66c2464559b17491966c7be4459b0b051e66c7c14599b1e4f1a66c27fc499b0d0d1c66c21d44d6928cd84928c3362d5220cd848c8fd362eaa2b4097a6c24946e9b0bff13a6cbd14769b0b1915a6c7be4669b090511a6c2c147a9b1f0516a6c5e946a9b1e4f12a6c27fc729b165314a6c5d24629b317510a6c5f0c1a193e4d86008b93618e2364d849289936609a3a4d85048a93613d6324d8ef5889361b563c4d84358b1362e36344d863d891363f56384d8f968a1361aca23249826c3004409b09251fc6c23245f1b31391bc6c31ec4f1b0a7b1dc6c59ec571b20a519c6c36ac471b17ab1ec6c21ac5b1b0b051ac6c29944b1b09ab1cc6c33ac531b081b18c6c246c431b089b1f46caf145d1b0c011b46cf3142d59268d84928ea363cba2a8d94ea8ca362bea228d9ffa8f23611922c8d86268d2366272248d863d8e23614f6288d8b3d8c23612f6208d86d58fc362f562f0d84358dc362cd6270d84d58ec3615362b0d86cd8cc361af6230d84438f436130e2d0d840d8d4361136250d8aed8e436481a290d9dea8c4361802210d84928f8362d5a2e0d85768d836133a260d86ce8e83652ca2a0d841a8c836174a220d9a068f036152209409606c7acc3f61340d86088ea52481b09251c06c298c501b17a51806cf454401b26950b564ffd618e22ff584928dfd62d5a27f585318efd617fe2bf585048cfd613d623f58af58f7d63bd62df585f58d7d62fd625f586d58e7d62f5629f584358c7d618d621f58b358fbd62e362ef58f2d8dbd6137626f5863d8ebd617362af58b5d8cbd63c0e22f586c38f3d63f562cf5852d8d3d6117624f58bbd8e3d63d3628f58f438c3d66cea20f58f7c8fdd6120a2f7585828ddd63e0a277586b28edd62f4a2b758f278cdd613fe23758f968f5d62e922d758bc68d5d6109a25758ff18e5d62ca6297584ce8c5d614462175843a8f9d64d6a2e758f3082e7a6ceb0c01133ac249474eb16ad153ac298c64eb0bff113acc0d478eb1f2d163ac5e3468eb084d123ac7f8c70eb1f35143acbcd460eb0941103aca2d47f6b0aed17dac58746f6b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3333849288cce2d5a3d3385318b4ce17fe35338652894ce2c0a39338efc8a4ce3ff2313384ff884ce1b9e3e338f278b8ce2ed236338412898ce50663a3385768a8ce16f632338bbd888ce2f563c3384358b0ce1b0e34338543890ce3fc638338f618594a506708011819c2ffc40670b831fe9c5d545fa709bd1be9c2f544fa71fd51de9c5a3c57a71e1519e9c784447a728d31ee9c5f4c5ba70bd31ae9c24cc4ba708811ce9c5c8453a7093118e9c78fc43a71e0d1f69c22b45da708631b69c59ec4da7086b0b834eb4e18022ad393298cb4e46da22d384a08f34e13562cd386d58d34e12d624d38b8d8e34e6aa617189469c21c461a70cb31069c21cc7aa53f538bf0823c25ea708711ba9c7acc4ea70db31da9c7b4c56a717d319a9c7ecc46a70cb31ea9c23c45aa717e105c84d54e13220d6092a9c5a441069395384008a54e10e231538fd88854e2f623e5385688b94e3da2365384988dc024ca70c011d29c24ec54a70d3b1929c36ac44a717ab1e29c5c6c58a70bab1a29c5c6448a70ca104a04e14e2ca61fe29429c5a443fa930538f1885ec240a716ad1fc9c31745f270a231bc9c5a444f271e491dc9c7dd410692b9386388ce4e124a23938b568f64e14c62d9385ff8d64e5386259384428e64e130a299385c28c64e138e21938af38fa4e17ce2e938f6b8da4e145e26938b578ea4e2f5e2a9384378ca4e14de22938b788f24e2bc62c93982c8d24e4af2249396bc8e24e7f4628938bc68c24e402620938f7c8fc4e160a2f138f828dc4e1aca271385c78ec4e12de2b1384568cc4e2e92231385068f44e60262d1390898d44e17fa251399098e44e3bf6291386d58c44e1af638209089c8c047c27092f1709c35ec6c271e611309c36ac742726b51509c26ec5025321385fe8884e2ff63c1384358b04e1136341386dd8904e1a3238138bd0893325027087506864c04e3bd236909009ccb8c7fc735e31b484bf8e180237e385fe89f8e3bf63be38bfd8af8e1b5633e3843588f8e13563de3844d8b78e5a4a0b189af1c30044bc716ad1cf1c8db453c717e918f1c2ff443c71dfb1f71c36ac5dc709ab1b71c35ec4dc709411d71c35a455c716a905764cb8e180222e39b488f38e46da2ce39fb18d38e17fa24e38efd8e38e1b5628e384d58c38e128220e38f9e8958a7ec70c0117b1c2f746ec7230113b1cd98c76c708fb15b1c250466c7166b053548d8e17fa3d63848c8b58e2ff6356384358226a4ac716ad1cb1cd98c52c70bfd18b1c77ec42c70dab1f31c35ec5cc70d6905764d98e3fba266391808e98e14322a6386bd8c98e1b5622638f358f18e11d62c638f2d8d18e100e24638bc18e18e11aa2863866a8c18e177220638be8820827f47092517d1c7cb46f470b2d13d1c252477470d6515d1c57d46747342311d1c79747b471fdd16d1c2f746b47230112d1c24bc7347096f14d1c35ec63471e6110d1c58147d470dab1751c23ac6d471e1b1351c796c754708071551c5af465471e0f1151cf88c79470aad1651c5e0c69470bb91251c2e3c714708451451c2a0c614709d11051c7ec47e471eb31791c26cc6e4717b31391c7b4c76470dd31591c28cc66471ff31191c232c7a470a0b1691c2cac6a4716b91291c7ae472470b231491c5ce4624709291091c250c12d93e238be48b88e7446362384d48988e2f063fd49d11c32a454470b8f1911c211444470a831e11c274458473a390fd84d08e180224238b568e08e17fa28238efd8c08e2ff6202386d58ff0e10d62fc384d58df0e1af627c3844d8ef0e3e7a2bc385768cf0e4b8623c384a08f70e1ad22dc3858c8d70e1382091892e1c7da473872f45058c4a70e180231c386388870e124a3ec38b568bb0e17fe36c391a289b0e2dfe3ac38bd38ab0e3f4e32c3842b88b0e18ae3cc385db8b30e3f5e34c3850f8930e3d7e38c384df8a30e2efe30c395ea8830e625a3f4386d48bd0e46da3743952e89d0e767a3b43933e8ad0e1282334386b488d0e15da3d438b768b50e2d52354392c18950e3df2394384828a50e3e0a314386b28850e2f4a3e4385328b90e1b9e364384ff8990e3e5a3a438ba48a90e18f63243853d8890e1b563c438bd58b10e13d63443854d8910e1b363843840d8a10e1412304386088810e2d123f8384de8be0e3ea237838b4789e0e19323b83841c8ae0e3bb23383850688e0e3c223d8385cf8b60e3cc23583900187ec24b070c011cc1c31c45307092518c1c2ffc4307327d1f41cef545d073ffd1b41c28244d0708c91d41cc4e455070c111941c31ec45070a7b1e41c59ec590709bd1a41c36ac490717ab1c41c21ac5107168f1841c2a6c41070d9b1f81c2f6c5e0716071b81c261c4e07081b1d81c226c560708391981c3264460717191e81c5e845a071ec11a81c2e7c4a0716891c81c5d2452070ba51881c3514420716531f01c793c5c071ff91b01ca80c4c07355d1d01c57d460f92a0385ff8c80e13fe220397768f00e2c1a2c0384118d00e1b9e24038eec8e00e3c22280390018c00e13a21fb09001c95f415593ffd86008bff6124a37fd855689ff62d5a3bfd85ff8aff613d633fd8af588ff61b563dfd8bd58b7f62e3635fd8f2d897f618f639fd8bed8a7f63c0e31fd86c3887f62e323efd8f968bbf6165a36fd8bd089bf63d823afd84a48abf610ca32fd8f3288bf62bea3cfd85cf8b3f62ca634fd983e893f6137a38fd8f0e8a3f613fe30fd9776883f62d1e3f7d843c8bdf62c0a377d85ba89df610463b7d841c8adf63c9e337d841a88df61b9e3d7d84e88b5f63c22357d8fd8895f63d66397d991a8a5f63da6317d8f18885f63c663e7d84658b9f62e42367d844a825b24cfb0c711d3ec26ac54fb233d0fd54c9f618e2227d85318f1f6637a2c7d85048d1f66272247d863d8e1f61b56287d84438daf260fb0c01103ec31c47f7b0bff17decd5746f7b1e0d13dec78fc777b174915dec7984677b26bd11decc6f47b7b0a0916decc4e46b7b0c7b12dec36ac737b09ab14decd774128131bd8531886f62fd63ebd8b358baf63d0e) (ReplayFast.packedGroup 6 0x25db85568e76e12ba29db8bae8c76e10c221db85308fb6e12da2edb84408db6e2d9626db8519830ca75b716ad156dcb40465b72581116dc2ff479b71f3d166dc7e7415d934db8b568936e2e3638db844d8a36e40b630db86d58836e10d63f5b86bd8bd6e2ff6375b85fe89d6e3e7a3b5b84be82bb256b70bfd19adc32f446b7177d0ff14f56e2d5a2d5b84dd8d56e3bf6255b86868e56e17fa295b92c08c56e3e7a215b86be82bb27cb71fe3172dc2bb46cb70a87132dc21ac2ef53a5b86008a96e2d5a325b85318896e3d923c5b84e48b16e1bae345b86db8916e14ee385b9c0d8a16e46c6305b84298816e14c63f9b8b8d8be6e1b56379b84438df824f3716ad1dcdc298c573709ab19cdc7eac47370a6b1ecdc36ac5b37086b1acdc59ac4b371f3d1ccdc32f44235299b84008c66e10e2219b851a8fa6e7f562e9b84288da6e18a2269b8f888ea6e11022a9b8ef0823c26537391b060048a6e44721fe29e4dc3004593716ad1a4dc7b2449371f671c4dcedac7035289b84008c26e10e2209b8fb08fc6e11c20b90978dc224c3fc5371b863889c6e124a3b1b85318ac6e130a331b86c287d92463709251e8dc30945a371fc31a8dc25f42ca5251b859885c8272371719148dc2c6462370ca91bf54846e3bf63e1b85438b86e11f6361b85768986e17fa3a1b84be87f8a54370801190dc21c4443716511e0dc7944583709511a0dc25d448370b9505da4e06e1802281b84928c06e2d5a201b84e48ffae3eae2feb869c824626fd70b6904a049fae124a3beb8fab8afae1a723e6099f5c5bf42ca523eb841982a2a7bd70aad16f5c2ffc6bd72f4b12f5c5dcc73d70cf314f5c2bcc63d71ed310f5c20cc7dd70a331775c232c6dd71ecb1375c7f2c75d70d2b1575c5a2c65d70c551175c5f9479d7096d1675c790c69d7169d1275c5c8c71d709530f3e4a3ae18c630eb8b69883ae17a63f6b97158bdae3da6376b8be989dae1486216a9db5c31c456d7171b19b5c226c46d70dab1eb5c21ac5ad709eb1ab5c59ec73a9256b8614857a272d70ae314b5c354c62d71e4506d2485ae2c563e6b84558b9ae15c6366b86a98baaa4cd709eb1d35c36ac2e352a6b85418348a64d70c631135c582c78d71e0b1635c7b4c68d70dd31235c58ac70d71f2b1435c5c8c60d709531f88481ae1a222baa9fd5c28d45f570b1104284deae2d2227ab9d5589aaa77571f15062a4aeae17fe33ab8f7988eae2fe63dab84158dd2a5b5708011ad5c2ab44b570bd31cd5c23cc53570acb18d5c2204435715e91f55c78a412d92eab8b8187c8a6d570b930ff149aae625624589d55c298c555716911955c5bf445571e491e55c306c59570a1b1a55c36ac495717ab1c55c31ec51570c8718154c2ae2fca096c9055c21c47e570aad1795c2d246e5709a51395c23c476571fb31595c21cc66571ed31195c5f4c7a57162b1695c2b2c6a5717231295c7c8c72571e431495c220c12d9312b8fcd884ae3c923e2b86358586a5c5716d31b15ca4d44c571ed31d15c254c5457162b0b914c8ae146a222b848a8f0ae40562c2b85888d0ae10a2242b852a8e0ae1966282b8be98322a60573f4b0ff1480ae10023fcb84388bf2e146a37cb848a89f2e14aa3bcb8f858af2e191633cb8f6988f2e2fa63dcb8b698b72e3f6635cb86598972e110239cb84788a72e3bc20c5098e5c5f4c196521cb8f348288a7d9708011765c28d46d970cdd1365cbd2c759717731565c23cc65970af31165c7b4c799717d31665c28cc699716d31265c32cc7197168b1465c2204619708511065c788414a93f4b842687cb25e970cdd04f44dd2e51a6274b8f8c8ed2e16b22b4b8bac8cd2e178a0c7c91a5c289412493d4b85318b52e110e354b84c38e14a4a9708ad1ca5c36ac18f5294b86008c52e2f42214b8f608f92e6c962e4b8ba48a12a6c9709251325c298c749725791525c2ff464971f2d1125c77ec7897084d1625c36ac68970d7b1225c221c70970987156c4a12e124a304b8b568812e14c63f8b85ff8be2e2dfe378b8bd389e2e176e3b8b8fd78ae2e143e338b8f5f88e2e2efe3d8b85cf8b62e4fe6358b8f968962e18f6398b853d8a62e12f6318b86d58862e2f563e8b8b358ba2e1836368b86bd89a2e2c0e3a8b84438aa2e130e328b84ad88a2e19b63c8b8aed8b22e7a16348b85768922e3d7a388b8f0e8a22e137a308b8ff18822e3c4a3f0b86068bc2e3eca370b8b2989c2e4c163b0b86628ac2e3bf2330b8fdc88c2e2ef20dce9e85c31c45a1709251a85c5ab44a170a631c85c297452170c5d1885c20d442170c491f05c7d945c1716531b05c5c4c3fc5260b84928e82e2d5a2a0b85318c82e1ad2220b85768f02e3d7a2c0b8f0e8d02e137a240b8ff18e02e54e6280b8f128c02e2ca6200b90298ffce3eca2ff38bbc8dfce3f720cc493f9c5ab477e70a6315f9c2ffc67e7178d11f9c21347be70c0d16f9ccccc6be70d6912f9ca9cc73e709ff14f9c83cc63e70aed10f9c35ec7de70b7b1779c5dec6de71f7b1379c960475e70dab1579c5eac65e7086b1179c31ac79e71e5b1679c5b6c69e709bb1279c361c71e70a871479c596c61e7346d0ff1483ce10023f7384388bdce17fe37738b7689dce3cd23b7386e78adce77663373935a88dce6ae63d738f698b5ce3d6634b29ab9c20044ae70aad1cb9c5b4c52e71ff318b9c582c42e708cb1f39c22045ce70b391b39c25b44ce71e311d39c250c1af12a7385ff8c9ce616622738b768f1ce70e62c738f1f8d1ce776624738f348373a70e70a631439c783460e708ad1039cf2cc7f670c7b17d9c5b0c6f670dab13d9c221c3fc53bb384008aece155a33b3863188ece2ffe3db39ca98b6ce1a6235b38f59896ce3da639b38b698a6ce2c1631b38f25886ce3e963eb384658bace110236b384b689ace3e2a3ab38fa18aace1aea32b385bc88ace13261f4c9e59c22b4596736d30fd14d2ce2f6224b38fd88e2ce3c6228b385688dc02616716ad1059c2bb47e670b7b1799c96046e6717ab1399c7834766717db1599c36544aa5)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a5785c182bb264af0aad112bc57a478af09e9162bc30a468af17a904b64915e124a38578b568a15e14c630578b1c8815e197a3f978f9e8be5e15da379785be89e5e17fa3b978efd8ae5e3ff6339786d588e5e18d63d9786cd8b65e110e35978f3d8965e3bb239978ff18a65e14a608ac98cbc2004432f0bd31f4bc23cc5d2f0acb1b4bcd05c4d2f2f3b1d4bc57a4552f09e9194bc20a44e2d229784008f25e3f662c9784398d25e402e24979ef38e25e3da628978be98c25e1aba209784148fc5e2ee62f1785e98dc5e13d22717863482202762f3d17158bc5f4c662f0873118bcaf9c522d3d1784798b45e159635179a0b8945e5e7639178bd4827a2522f0cb3188bc21cc422f178b1f0bc879c5c2f17111b0bc32cc4c2f17f31d0bc342c542f178b190bc22ac442f28d31e0bc8f6c582f0dc513b34d05e155a241784798e05e15962817979d8c05e4ad6096c900bc2ab47fcf087317f3cf79c6fcf17d313f3c30a477cf0acb04b64af9e10e233e786a488f9e169208f09ef3c7ecc5bcf08731af3c7b4c4bcf17d31cf3c5dcc53cf0acb18f3cbcec2bd121e784388fb9e17fe2ee78bff8db9e3ffe26e794698eb9e11e22ae784488cb9e2fc237269173c2ce412f13ce79ca58221a59cf1f7d0ff14d39e3da617729273c929c14c538e78bbe8a39e3fc630e784438839e590e3f6786d58bd9e3d9a3767863d822b24ecf08711db3c318c56cf0bff19b3c5ffc46cf1fff1eb3c36945acf1e451ab3c59144acf0ae31cb3c23c452cf171118b3c2e4442cf08511f33c5a645ccf16351b33c21f43eb126678fff8e99e74f60cde9533c77fc64cf0cdd0fcf4899e11fa0bfc9e33c89ec10fd2c679fa982e6268cf0c711233c249470cf16cd1433c589460cf31391033c77647f4f169105044be9e124a37a794e389e9e2c722c269dd3c298c574f085319d3c2e4c796523a78b568f69e14c62da785768d69e754e25a786d58e69e13d629a784438c69e7c0221a78ff18fa9e2cf62ea785618da9e10d626a78b8387e8a754f08071553c341c608d32a7843588a9e18d63ca78ffd8b29e17fa34a78f9e88d1a494f08ad1c53c32b4514f1ecd1853c5b34414f084d1f93cb21c3fc52f27844c826626e4f1635062849c9e3bd63b278b3d8ba02564f0a631993c77ec464f17fb1e93c7fec5a4f2d011a93c36ac4a4f086b1c93c31ac524f09671893c221c424f17071f13c79ec5c4f08631b13c7e8c4c4f08ad1d13c32b4544f179314234c89e10c622278b568f09e3c3a17bc9613c5ab4684f2b471213c21ac704f17071413c218c604f2fc71013c2ff47f8f1e1d11a34bf1e18e237c7853189f1e17f63bc78ffd8af1e728e33c78bd588f1e18d63dc786898b71e19b635c78f3d8971e198a39c78544832b2538f0c7118e3c2494438f0a631f63c24e45d8f2b471b63c21ac4d8f17071d63c218c558f27471963c77ec458f1ffb1e63ce51c598f0dab1a63c31ac498f17451c63c344c518f09eb1863c221c418f1e7b1fa3c28245e8f1fe31ba3c27341159274785fe8ed1e117a234695a3c59ec668f347b065648d1e2d5a3d478bbd8b51e2e0e354785768951e2f3a1fa29ca3c2494528f0a6318a3c77ec428f17fb1f23c7fec5c8f0dab1b23c21ac4c8f0c6b1d23c221c548f17071923c276c448f1e7b1e23c218c588f1f651a23c22b4488f0cad1c23c294c508f09130ff14c11e3f0608629023c5fec7f0f2d0117c3c21ac6f0f17071ec349e1e17fe3b8798bd87e9a570f0bff19c3c26fc470f16bd04474f61e2d5a2d8785318d61e140625878431877fa730f16ad14c3c24f414c5318786d58341a430f09251f43c298c5d0f0c7b1b43c25ec4d0f0dab1d43c59ac550f08871943c576c450f1fe31e43c7d143ec92c8786388d21e110e24878f438e21e1b5628878b358c21e18f620878bf58d5ea7e0f0c4d05044bc1e2c923707852989c1e5c823b07852687f8a560f0c711983c298c460f1f131e83c2a245a0f1fe31a83c27345c81250786318e41e14c62907869e8c41e600e210785fe8f81e3bf62e078ffd8d81e1b56260786358e81e110e2a078f3d8c81e195a22078bc68f01e16262c078ff18d01e1126240785718e01e3e06280785228584a600f16ad1003c318c7ff70a6317fdc7ffc6ff725fb13fdc291477f7084515fdc2b8c67f7170f11fdc224c7bf70abd16fdc22f47ef535fb85be82bb24bf716ad1cfdc318c53f70a6318fdc7ffc43f70da51f7dcadec5df7170f1b7dc2af44df708bd1d7dca3ec55f70ae3197dc7c0c45f716131e7dc5e3459f70cad1a7dc31ec49f70dab1c7dc35ec7bb528fb8b568c3ee14c620fb84498fdee3fc62f7b85438ddee16fa277b84358edee2ef60aec95bdc21c466f71fc911bdc26647af7179916bdc85ec1131357b8504895ee189a0cac9cbdc221c52f70dab0efd4c5ee2d7a0b4690bdc37147ea53e7b8afb8b9ee19ba169e9b3dc23dc4cf70cdd05b74e9ee3ffe2a7b857b8c9ee19ba089e913dc27dc78f70cdd054f4b1ee2f56091a9a3dc59ec48f72ebb04564e1ee2d5a287b85318c1ee195a207b863d8feee4af22fbb86d58deee1af627bb84438eeee4eb61fe295ddc7f8c677717eb11ddc59ac3d0d3dbb86388b6ee124a35bb8ef5896ee15b639bb8f6d8a6ee141231bb8b24886ee2d7a3ebb866287d925d770a631b5dc5fec4d770a87185d4eaee14c62abb8b8d8caee113622bb86d58f2ee10d62cbb84438d2ee2cf624bb8bfd8e2ee115a28bb86568c2ee17fa20bb85898fcee10a61fe2979dc2ab46e770d5d139dc7d7412d93b3b84008acee10e2333b863188cee3ffe3d3b84658b4ee1596353b8f69894ee2fa6393b85858a4ee1496313b8455884ee47b63e3b84468b8ee151a363b84fb898ee3d6a3a3b86da8a8ee19ba323b8fae888ee11820c149e1dc7b4c11952c3b85568d0ee12ba243b8bae825b270770871141dc318c60770da5101dc59147fb71e4517edc23c46fb70ae313edc5c4477b70a9315edc2e4467b716990fac48f6e60d60c629eedc221c5bb73b5b0ff14d76e1002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9eb134fc77ac753f17eb154fc36ac653f086b114fc59ac793f1dfb164fc5dec693f1e87124fca27c17f9389f845e82bb2513f16ad184fc298c413f32b71f8fc2bb45e3f173d16734dc7e47b61f22938fc2494763f1fff158fce87c663f0c39118fc5a947a3f0af7168fc2df46a3f0905128fc2c14723f1f05148fc95e4623f08cf108fc213c7c3f0cdf170fc22b46c3f0cad130fc58345c5d3a1f8ba48a87e124a321f8fff8887e455e3c1f91f78b07e15ee341f84828907e160a381f8f828a07e119e301f84278807e19be3fef8b068bfbe3f6237ef8bd889fbe2da23bef86688afbe146233ef8f188e20247df09251ef7c7ffc5bdf25ef1af7ceabc19bd25ef866e8d3ba73df0a6314f7c35f463df0bfd10f7c77ec7ddf1ffb1777c36ac6ddf0c6b1377c27ac75df08871577c79ec65df08ad1177c32b479df1ecd1677c5b344e0d34ef8531893be3ffe38ef851a8a3be7d5e30ef8b87883be157a3f6f97378bdbe14be376f9ab789dbe115a3b6f863d8adbe3cf6336f86d588dbe18d63d6f84438b5be3ff637d69ab7c298c4adf0ccd1cb7c7f8c52df088718b7c36ac42df09fb1f37c77ec67ad2e6f848a8d9be2fea266f99158e9be3e222a6f84a68ab3a64df16ad1137c2bb478df173d1637c7ffc68df382f1237cb63c70df0bfd1437c5c3c60df08391037c90bc7f5f33af044f4bebe632e37af9d8b89ebe2fa63baf8f798aebe3be62f2699d7c7ffc475f30af1ed7c2bdc5b5f1fff1ad7c5d244b5f08fd1cd7c317c535f22af18d7cdabc435f0cdf1f57c8a5c5d5f30cf18cb4dabe124a26af8fff8eabe2e0a2aaf84278cabe181a30029157c7acc795f0db31657c7b4c695f17d31257c5b4c715f1fb31457c32cc533530af8492882be3ffe3f2f84828bcbe160a372f8f8289cbe119e3b2f84278acbe19be332f8ba488cbe2c1a3d2f9a978b4be11fa0c5e9a97c298c4a5f2ce71c97c221c525f0dab1897c31ec425f08ad1f17c32b45c5f1e4d1b17c5e344c5f26b51d17c34c4545f0d431917c2454445f17b11e17c35d4585f1eb31a17c7b4c3c95242f8fff8973a705f0a631417c77ec605f1ffb1017c36ac7f9f0c6b17e7c5dac6f9f0a9b13e7c366c779f088715e7c79ec679f1fe311e7c22b47b9f085316e7c5b346b9f09cd14e74973e3cc2089e9ce7c22f42e1d29cf845e8c73e193221cf86008fb3e13222ecf8eec8db3e13b226cf8f5087a42759f1e110eec4ab3e3ffe3e4e9967c2494459f0a631e67cdadc599f3bb71a67c833c499f1dfb1c67c7fec519f30b71d1b4c33e63962ff69067c24947e9f16ad17a7c7ffc6e9f33f713a7c2bdc769f0c3915a7c5984669f204f11a7c337c7a9f163916a7cad1c6a9f0bfd12a7c21ac729f170714a7c9474468d314f85ae8853e11ba096c9f27c21445c9f1f331b27c7b4c4c9f1e8b1d27c262c549f1e5504ea4c93e2d5a224f863d8f13e2cf62c4f86d58d13e10d6244f86bd8e13e2e0e284f85768c13e130608629027c9a3c4f1d3f8f8bb98be3e1102378f8f6985b4a4f1f16ad1dc7cad1c571f086b19c7c5dec471f0aed1ec7c5cf4431d2d8f84928d63e2d5a258f849c8e63e568e298f84358c63e117a3b7a90c7c7ffc7d1f17491747cea3c113d368f85668b9024d1f163904924ea3e124a2a8f8b1c88a3a651f16310fc448a3e18e23c8f8b568b23e14c6348f8fff8923e568e388f85fe8a23e10d6308f86ad8823e2ef63f0f85768bc3e117a370f848e89c3e3c3a3b0f8b878ac3e452e330f98cb88c3e2fa63d0f86598b43e3de6350f8ef98943e1a16390f84558a43e1556310f91ed8843e4a0e3e0f84278b83e5fee360f862f8983e2efa3a0f8ff18a83e110e320f8f438883e1b563c0f8b358b03e18f6340f8bf58903e115a380f86568a03e3d9a300f97208803e15123ff78f84821e25fef08711bfbc28d44fef08511dfbc314457ef1f111fa94cfde180223f784928f7de155a2df78b568d7de3ffe25f784c88e7de1a7229f795a38c7de757621f785fe8fbde10d62ef78fde8dbde2e9226f786b58ebde2ef62af78b838cbde15da22f78b768f3de117a2cf7848e8d3de3c3a24f78b878e3de2e3228f7848c8c3de10c620f7841c8fdde2f422f7786d48ddde19422777866f8edde113e2b7786b08cdde2c1a237786a08f5de44ee2d77961d8d5de12da25778f348e5de11fa297784678c5de18be217784a18f9de146a2e77868a8d9de2d3a2677852a8e9de3d962a778f6987c2a64ef1f35047a489de10023c7784658b1de159634778b65891de3da638778be98a1de146630778f59881de18663fb78bd88bede110237b7851089ede186228d29ddbc2494576f1fff19dbca75c476f0af71edbc34e45b6f2b471adbc21ac4b6f16051cdbc77e4536f1ff918dbc5c1c436f0cdf1f5bc233c5d6f315704274dade2d5a26b786b68eade426e2ab7985b8cade124a22b785be8e75a796f162b165bc34ac696f1ed3125bc20cc716f08cb145bc33cc64ad30b78638882de124a3f378efd8bcde3ff6373786d589cde18d63b3784f58acde110e333784ed88cde3cf63d3784568b4de195a35379583894de149a393797208a4de2c922036989bc9b4c2ff5213784928f8de14c62e379feb8d8de3bf626378ffd8e8de1b562a3786358c8de13d6223784438f0de13b62c378f3d8d0de3fc6243784568e0de195a283785298c0de560e20378b1c87d927faf0a6317ebc9f5c6faf35d70ff149f5e110e3bd786d58af5e13f633d7849288f5e2f7a3dd7849c8b75e16fa0bfc9aebc24944baf097d1cebc58e417f929d78b568c75e14c621d78fff8fb5e140a2ed78bfc8db5e2bf226d7866f8eb5e109e2ad784678cb5e538e22d796ab8f35e1ada2cd786e18d35e3f4624d786838e35e160e28d78b838c35e1b5620d78bd58fd5e10d62f5784438dd5e2bf627578b3d8ed5e195a2b5791ab8cd5e16261fe291abc298c7aaf16e30bde4b55e124a355798ab8955e2e0e395784358a55e2c722b4698abc5ab442af0a631f2bc7e8c5caf08631b2bc7b0c4caf0d831d2bc2e0c7cb5) (ReplayFast.packedGroup 6 0xa730fc45a886119a0d0ca510c25143ec972218fff94886733e6221abe0908863df27c21a61097086d9826c21860282bda984316ad3a10c7ffca8434ec13210ccb3c8843219f3c10c27acb04316053410c77e490431ff93810c36aca0430cdf3010c233c8043084f3fe0c77ecbf830d0737e0c7e8c9f8331573be0c5e7417f957c1b36099f069d8247c1a2e09ef066d3e219eade0c30e4d78316ad25e0c298ce7831fff29e0dd704c7831fe321e0c5df4fb83097d2ee0c317cdb830aed26e0cfabc739d75c18b56957062e7a65c1995b82bb28b8309253ce0c5ab4b3831fff34e0ccb3c93832b4738e0c5e94a383086b30e0c5dec8383326f3f60c35b4bd8339ef3760c9c7c18bd4ec184929db0616ca56c184b28cb3acd831fff2360c7974f583397f2d60db304d5830af72560c5d24858172c18b5694b063bba62c18f6e82bb285831fff3e60cd3fcb9836f41066f5b306124a4cc191809d3061a7254c186bd993062ef644c186d59e30610d658c18b6d9a30618f648c18ef59c306150e50c190cf98306115a40c186569fd06560e5f4194cf87d92de83092527a0c298cee831fff2ba0c5ba4ce830c3923a0dc904f68308652da0c2d94d683219f25a0c57ace6830beb29a0c5facc68317ab21a0c31acfa83166b2ea0c2e6cda830d8726a0c7a6cea831e872aa0db904ca830c5f22a0d2504f2831fe32ca0c5b34d283177d33c0525062d5a7141847e94506183a6141855e90506473e7e41864c97906173a09d8b720c298c9c831fff3b20c28d4ac833eaf3320cb9bc8c83170f3d20c297cb4834a413520c2af43fc54a41866695e02e48309252920c298cc4831fff2120c9a3cf8837a812e20c317cd8830a352620c8abce8833eaf2a20cb9bcc883170f2220c297cf0836b812c20c2e94d0831f452420c5d14e0837f812820c2b34c0830ccd2020caeec5c817f81845697e0618f66f8190c393e061b56778184c395e063efa67818b5691e062ca67b81860e96e06133a239eb5c0c249497030a6339c0d9604a70308ad31c0c31ec8703097b3ec0c36acbb03166b36c0c221c9b0315db3ac0c7d94ab030abd122059606199a4581855e96602f3031fc50fb2566062d5a69818531926063fc67181864394606150e61818bd59060610d67e818b5d97a0611766e818f9a93a06101a7681860e95a06473e668186ce91a06133a3f9ebd40c31c4b50309253540c298c95031fff3940c5b54a50339ff3140c793485031ecd3e40c5b34b90308cd3640c297c990317f53a40d0404a9031fe33240c221c89030c873c40c2a1cb10316873440c7a1c91030dab3840c5eaca103086b3040c31ac8103166b3f80c5b6cbe030c7b3780c34ec9e031fab3b80c28ecae0317eb3380c32b48e030d553d80cb904b6030a893580c7d94960328eb3980c23f4a60308013180c3004860309253e80c5ab4ba031fff3680c30749a03239f3a80c3674aa0317d53280c79648a030a913c80c7f14b20309413480c233c92030d413880c2204a2031f153080c7ea47bd5410184389f806124a5e018b569b8063ffe4e019dff9d8065ffe560186d59980613d646018fed9e80612765a0184439a8065c824a0186aa9c8066f3e52018b0498806195a420184bd9f0062cd65c018aed9b00677aa4c018fb29d006473e54018562990063d3a440186ce9e0062faa5801855e9a0063c2248018b879c006452e500198cb9800611e240018be98fffe3ce6328e97ffc298c6fff0c7b13ffc2c4c19593bff84928affe14c633ff8f8988ffe118a3dff86568b7fe5c8235ff863d897fe1b5609ea9cffc5ab453ff08ad18ffc31ec43ff0dab1f7fc7f6c5dff093b1b7fc35ec4dff0d551d7fcc79455ff16ad197fc7a7445ff0d9d05ea4f3fe15c62cff852185c8a69ff0925127fc5ab471ff1ddd147fc7b7461ff0aed107fc35ec7eff177b17bfc36ac6eff086b13bfc5b6c76ff0c7b15bfc77ac66ff0a8711bfc867c7aff08ad16bfc32b46aff2b0712bfca67c406d397f84928a5fe2d5a317f8fff885fe12ca3e7f86b28b9fe2f4a367f96df899fe19be3a7f8fee8a9fe3bba327f8f6e889fe2e0a3c7f857b8b1fe15da347f8427891fe1872387f86bd8a1fe2ef6307f8ba4881fe1b563fbf84358befe18f637bf8ef589efe150e3bbf84568aefe195a33bf9bcf88efe18be3dbf91578caba5b7f09251adfc7ffc4b7f1e231cdfcdcfc537f0af718dfc8c04437f09051f5fc2c145d7f0d7b1b5fc5dec4d7f08cf1d5fc213c557f1749195fc5834457f0dab1e5fc21ac597f0c7b1a5fc77ac497f0a871c5fc22b4517f0cad185fc7934417f178d1f9fcde7c5e7f262f062f4dcfe2d5a273f8fff8ecfe2dd22b3f861c8ccfe773e233f86b68f4fe173a2d3f8f4e8d4fe1b3a253f84ce8e4fe2e92293f961f8c4fe115a213f863d8f8fe1b562e3f8fed8d8fe1276263f9ea58e8fe1aaa2a3f855e8c8fe17aa223f8b878f0fe7d5e0c5e961fc298c687f1fff121fca57c707f0c5f141fc7b34607f16cd101fc8f7c7fbf0b1317efc2af46fbf0cad13efc31ec77bf0dab15efc2a6c67bf0d9b128a48f7e18023ddf86388b77e14c635df84c88977e3fc639df84438a77e190e31df85438877e2d0e3edf8f438bb7e1b5636df8bd589b7e10d63adf86358ab7e2cd632df8f3588b7e12d63cdf8eed8b37e18f634df84fd8937e173638df869d8a37e3f5630df851d8837e2fd63f5f86568bd7e2f7a375f86aa89d7e5c823b5f8bea8ad7e3e12335f864488d7e2c2a3d5f9caf8b57e1522355f84a08957e16c208209cafc216413b1295f85318c57e3ffe215f851a8f97e455e2e5f9f578d97e5cde265f8b878e97e14be2a5f855e8c97e199a225f8ff18f17e190e2c5f85438d17e2f56245f84358e17e2d76285f845d8c17e3e6a205f84068fe7e2dea2f9f841885ec26f3f3cef053149e7e2c52096c9dcfc5ab4573f0c1d11cf4ce7e455e0c5e91cfc5ab47b3f0c3d16cfc2bb46b3f16fb12cfc36ac1af5399f8fff8227a533f0c7118cfcbc1c14c5219f84928fa7e3e922e9f84648b9026d3f))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e7b3018c36ac80630c6b3fe8c35ecbfa31ffb3ae05bf46124a4fd1af689df461aca57d18fff99f46f7a247d1a2e88317af7a308012de8c2494d7a31fff25e8c8abce7a31fb129e8c5ec4c7a332af21e8c2b44fba31ed12ee8c213cdba33ecb26e8c7814eba309212ae8c233ccba30a311c4051746fda279d18f969674677aa69d1863d92746473e71d186d5947463fb661d1849d907461aaa2afebf68c2c4c14c55ed184929bb462d5a4ed18fff9db4681a256d184a499b4610ca46d18f169eb46433e5ad18af59ab463bd64ad185f59cb462fd652d18bd598b4610d642d186359f3462cd65cd1869d9b3461b0e4cd18bbd9d346147654d18f4399346460244d1b9609e3461aaa58d1844f9a34615ee48d1866f9c346187250d1b7209834675fe0c5ea068c2494fea30aad2fa8c298cdea31fff27a8d7e44eea30cdf2ba8c7f74cea372c123a8c7774f6a31e0d2da8c227cd6a30af725a8c35ece6a3177b29a8c297cc6a30c3921a8c5d24faa30dab2ea8c21acdaa316db26a8c2eeceaa30c7b2aa8c27eccaa31deb22a8c2a1cf2a354512ca8c7d94d2a3234b24a8cb904e2a37c5128a8c294cc2a31fe320a8c2af4fca3170f2f28d8944dca31eb32728c2ecceca31ed32b28c20cccca308cb2328c33ccf4a31fc52d28c27a4d4a315e92528c233ce4a308692928c30a412d962519ca9909462c6217b0be28c298cb8a31f2d3628d8284760d4c5184199d14619e609e8aa28c31c4c8a30a632228d0844f0a309252c28c7ffcd0a346112428c2d14e0a308c52828c213cc0a32e412028ccabcff231ecd19cf57e4610e26f91849293e4618c67791853195e463ffe67918f1191e462e927b91bdf096e463f0a6b9185d292e46d8227391b30894e46d2226391857b90e46d9227d91844f97646ea226d91862f936462d9a75918f66956463fc665918f43916462cd679918bf5966465c8269918b04926462e8a719186a2946462e1e6191842790646452e7e9198cb97a463f926e91847893a462fa676918af495a463de666918ef991a461a167a91845596a4619e66a9191ed92a461066729186d294a461a5662918be290a4656f67c918f919724618260ae2b648c7ffc9923089f3a48c31c4a9230a633248c7ffc892375113c48c317cb1237f113448c7f8c912308873848c36aca1230bbb3048c31ec81235c110f965fc462d5a5f118bbe9bc46b6222b9ea788c2fecee231ffb2b88c5eacce230c6b2388c5eecf6231e7b290856c462d5a6b1186ce92c46133a73118b2994c461b0e631185c390c462f567d1186359744610766d11859d934461aaa0bd4ba88c2494aa231fff3288cfabc8a2322af3c88c5c3cb223094515575a4464602491185ee9c4461af651118bbd984461b56411184359f84617765e11863d9b84613f64e118ef59d846150e5611a30894842cc231713053151846124a7a118531968463fc66a1184e6928465c8272118ba285ef2a4230c713108c298c84231f2d3e08c7c4cb8230a890b265b046124a4c1185319d0463ffe5411841c99046187244118b879e04615ee58118fa29a0462e8a481191809c0461af650118bbd980461b56401184359ff8617765fe1863d9bf863bd64fe185439df865c8257e18ff199f86139a47e18b2687cb2f7c309252df0c298cd7c31fff25f0d1784e7c3083929f0c30e4c7c3170f21f0c2bdcfbc323012ef0c35ecdbc3177b26f0c36acebc3086b2af0c5b6ccbc30a873ac051786124a79e18531967863ffe69e1afb09278615ee71e19180947861af661e18bbd90786113e7ee186d597b8610d66ee185b593b863fd676e18f2d95b862db666e184dd91b8618f67ae18ef596b86150e6ae18fb292b86488272e1863894b8614c662e18fff90b8613227ce1855e973863c266ce18589933863e5a74e18b24953865c8264e1b5109138618be78e19157963863f6268e19957923863ea270e18427943862d1260e1843c9038619521610bfb0c8f6c2e455f6184929bd862d5a4f6186319dd8614c657618fff99d862dd24761b9309ed8610265b61855e9ad86183a4b6185899cd862e1e5361914b98d86632e43618be99f58619665d6184559b58647b64d6185719d586733e556197fb99586473e4561862f9e586163a5961ab309a5862e46496185219c5862c865161852f98586119e416184669f9863f8a5e618f969b9863eca4e6184bd9d9862cd615daab30c2ab4ccc3162b2330c34acf4c31ed32d30c20ccd4c308cb2530c33cc602d72618fff94986113e6261853190986db427c61861697186f0c26c618b6693186119a74618ff195186110e646186d59118613760d0cbc30c2004b0c30aad3430c298c90c31fff3830c317ca0c322af3030d4c8480c30a5f3fd0c3334bf430acd37d0c7f8c9f431fb13bd0c5ec4af43088733d0c7a1c8f431ed13dd0c36acb743166b35d0cfb2c97431feb39d0c5faca743092131d0cb904874308813ed0d8c84bb430c9d17155b68610024da18fff9d686ed4255a1862f99686146a45a191579e6863f6259a18bd89a68615a249a18f689c6867d9651a1849098686110241a19c409fa862da65ea18f889ba863da64ea18f9982142ed4308fd2b50c5ab4cd430a632350db284f5431fe32d50c321cd54316872550c5eace5430c6b2950c34ecc5430a3b2150c3554f9430c1d2e50cabfc473d6ca18b569328689422b9eba50c7feca9430c6b3250c276c764144a184929e2862d5a58a184ce9a286c14248a18fb29c2867a9650a186d585b6ac1431625049250286155a7f21863197c862ee66f21867993c863da67721841995c86119667218b9591c861a567b2184b696c8647b66b21857192c8616061f22b990c26841b295321851a8b9bac64308012190c7ffcfa430c5f2e90c28d4da4322af2690c7ec4ea4317b12a90c7d44ca431ed12290c5a24f2433ecb2c90c5784d24309212490c3144e24331cb16d554486124a61218531904863ffe7e218fa2978863e266e218462938862e1e76218f96958865c826621914b918863d9a7a2195f38f0fab443) (ReplayFast.packedGroup 6 0x55c986819972610c645c986839e7262e0e59c986d59a72610d649c984f59c7263db651c990cf987265c8241c9851287d92fd9309252f64c5ab4dd931f052764d5324ed9309192b64c35a4cd930aed2364c35ecf593177b2d64c36acd593086b2564c266ce59316db2964c77acc59316592164c867cf9930cd90fb25732615861fe2b664c591411e14cc986599d32610e6299aaa64c5ab4c9930a632264c5c6cf1930c9b2c64c36acd1930c6b2464c35ece19308872864c7c1cc1930aed2064c7e8cfe9308632fa4c2b0cde931e130ff153d2610e277498fff95d262dd26749a8c491d262bea7b49b91096d26186a6b49869a92d26113e7349862f94d26eb126349a6c490d2688927d498be99752619666d4984399352618a275498428955265336654997fb915263e2279498b69965263fa669498478925263da671498419945261a1261498f04905263bc27e4985849792612e66e498bb993926181676498f85959261496664984059192618967a4984f4969262bd26a49be2492926155a72498f56949261a2a6249843490926fb120b28be24c2ab4b893096d3624c7fb49893081d3a24c2154a89309153224c5cd42f69444984009e126155a584985e99a12611e6484986459c12613d250498af4981269f12404984b69fe265b565f89840e9be2616420854a7c4c2004ef130d152bc4c31a4cf13085523c4c330411017b89861496e2610526388b5c4c200497130aad39c4c28a4a713162931c4c220487130c6904b65f62610aa5d898b9c9b626196a16b8a6c4cc53c15597589846595626159665898b65916263da679898be996626146669898f999262610e6718986198a66aa313092530c4c7ffc83135b093f44c337cbd1358f13744c29949d1316653b44c7994ad1326673344c24948d131fff3d44c227cb51378893544c30d495130d353944c317ca51362713144d25c485133eaf3e44c5f4cb913170f3644c22ac991341713a44c2514a91323db3244c213c89131f030f915e2263ffe5889b9109a226bf224889b1189c22618be508991339822614c640898efd9fc263ff65f09a7889bc261b564f0986359dc262d9a570984f599c26110e47098f3d9ec26a2421fe2ad84d3bc4d613399f2584c2ab4e6131fff2984db824c6130c352184c34d4fa130c5f2e84d25c4da1317d32684c32ccea1308732a84ca66cca1316d32284c30ccf2131ed32c84c28ccd21317732484c7c2ce21316cb2884c57a4c2130a552084c5954fc130d152f04c207412d96e098492938263ffe7609b910958263c1a6609852f91826c4a27a098f599682613666a0986d992826176672099157948263da6620986e9908262fa67c0984199702618be6c098b69930263f6674098465950261666640986599102619e6780985459602613d268098af4920261b5270098b1c9402611fa6009a7f8900261b567ff18efd97fc617fa6ff184d197b429fe308013bf8c21c4afe30aad33f8c7ffc8fe309eb3df8c366cb7e31fdb35f8c24ec97e3245939f8c3554a7e32e4131f8c582487e308f13ef8d97c4bbe30b9136f8c2d049be308813af8c7f84abe30c692928597c6100245f18f089e7c6122259f18bea9a7c6110249f18f0a9c7c619820c54a8f8c2004c3e30aad20f8c5ea4fde30ba92f78c25b4dde31e29044053bc6155a76f18fff95bc6733e66f1846e91bc616ba7af184b696bc611966af1856592bc62d9672f18f6994bc62fa662f1851990bc63e667cf18f59973c610e66cf18619933c6533674f1862f953c61a6a64f1b910913c63c1a78f1b1288297ab1e31e233478ce9ece1e148f18f5998942e1e308712878c7ffcc1e3268f2078df1c4fee30c352fb8c34d4dee3089f27b8c317ceee33eaf2bb8d89c4cee3497123b8c5f4cf6e30cb32db8c21ccd6e308ab25b8d05c4e6e30c5129b8c2144c6e3299b21b8c8f6cfae31f112eb8c5b4cdae31f2326b8c23c4eae31ed32ab8c2c0ccae31f0322b8c7784f2e309732cb8c5dccd2e30b290af4525c619167171852a945c61a2a6171858a8b6aa82e308713f38c318cbce30cb33738c21cc9ce30d0b3b38c22acace30c513338c21448ce323db3d38c2b8cb4e31f113538c5c8c94e31e933938c23c4a4e30d0906d2589c62c5642719657824aaf8e31fff2e38dc884d8e344b12638d51c4fd617471860982e62a8e30aad3238c298c88e31fff3c38c5b34b0e308cd3438c297c90e351b13838c7f8ca0e308873038c36ac80e31dfb3fd8c9a3cbf634db137d8dd6c49f631eb33bd8c2eccaf6317b333d8d9ac48f631ed33dd8c20ccb7630a3335d8c354c976308cb39d8c33cca7630b2b31d8c5c8c87631f233ed8c57a4bb631e4336d8c7fb412d94db1af688899aeb6309252ad8c7ffccb631fb122d8c5ec4f36362b12cd8c34c4d3630cd124d8c233ce3631e050427546c63ffe61b18409906c6dd627eb1862f97ac6c462089eb758c7ffc9d6308cd3b58c297cad6362513358c318c8d631eb33d58c5eccb5631ed33558c28cc9563172b3958c2caca56323db1e7f58ac6100242b184389f2c63f625cb18bd89b2c612624cb18b189d2c611e254b19c40992c63e823de6a258c7ffcf163089f2c58c2494d16316ad2458c298ce1631fff2858df0c4c16362312058c317cfe6377312f98d7b44de6317a52798dfc44f5417731860095cc6124a67318b5691cc614c67b31a49896cc6433e6b31ab1892cc62f4a7331a31894cc61b56633185ed90cc63fb67d31849d974c6110e6d3184c3934c61aaa75318ff1954c62efa65318b29914c617aa79318fea964c616ea6931842e9cc82926309eb3898c77aca26317eb3098c36ac8263086b3f18c59acbc631dfb3718c5dec9c631e873b18d6f0417f95631bd18998c61b5646318efd8899af46309252d18c298cd46308872518c7f8ce463177d2918dd28417f96231b2d08200284636ea10b695f0c6dfa25c31b8189b0c6e8624c3190cf9a0c2e86309eb2a18c77acc8630dab2218c21acf0631dfb2c18c5deceb8168318531920c616261f2cb818c31eca063)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ab396cc2a6ca5b30d9b316cc221c85b30c993e6cc7f8cb9b33acf366cc224c99b308513a6cc7ccca9b31ed3326cc5b4c89b31e333c6cc7d2cb1b370d9346cc246491b36f590b8c5c3662d5a50d9864d98366a99240d986359fd663c3a5f598f838218adeb3080127acc3004eeb317ff2bacc36a4ceb30ca123acc2504f6b30d412dacc2204d6b30b1525acc5c84e6b32acf29acc24c4c6b30c310ba650d6613f67d5986838c89abab3092536acc25149ab31f453aacc5d14aab3641922ac595662f863d4aa2acc5ffcf2b31fff2cacd6964d2b316bd04af525663d6671598bd9945663da6615985199056611967e598b959796616566e59961d9fd829cb37e293b2ccb0ecacb30acb332cdd6248cb317d33d2cc21cc57cd5a598fff9a966e4b24a59bb4c8589ae4b31fff292cd5a64c4b37699212cc597cf8b30d5f2e2cc7d7cd8b30a27262cc785ce8b309172a2cc30dcc8b30d2f222cc5dbcf0b3084f2c2cc297cd0b332cf242cc34d4e0b3089f282cc317cc0b316ad202cc298cff331fff2fccc5d24df331e6127ccc7fe4ef331ff52bccc22f4cf3309fd23ccc2bb4f7330d7b2dccc2decd733177b25ccc36ace73317ab29ccc21acc733171b21ccc781cfb330d872eccc77acdb330a8726ccc2464eb332e412accc7f8ccb330da922ccc2734f33316532cccc210cd33321cb24ccc7b0ce33308cf28ccc34c4c33317b120ccc7accfd3322af2f4cc7b4cdd330b25274cc582c16f17699859a8b63aad330c01334cc21c48d3316ad3d4cc298cb5331fff354cc5af4953308bd394cc3164a533165f314cc357c85331f5f3e4cc289cb9331e17364cc245c99330c373a4cc34bca933176f324cc213c893365e93c4cc2bb4b13332cf344cc337c91330d7b384cc2deca133177b304cc23ec81330c353f8cc34d4be3309fd378cc20149e330dab3b8cc5eacae33086b338cc59ac8e33089f3d8cc317cb633171b358cc2e6c96330d87398cc77aca6330a87318cc29ac863317493e8cc7984ba33160d368cceb3c9a3309193a8cc5c64aa332e41328cc7f8c8a330da93c8cc3284b2331e89348cc273492331653388cc2504a2330843308cc208c82330d413f0cc233cbc335219370ccb0ec9c3308cb3b0cc2b2cac331ed3330cc5f4c8c331f333d0cc7accb4330873350cc5e4494331fb1390cc782411e15219840098866efd2421999359f0663d4a5c1985929b06616f24c198b919d0663c62541997c7858aac8330d69220cc2df4f0330a592c0cc2464d033171b240cc36ace0330d9b280cc316413b160198f9085762803309833ff4c218cbfd30d0737f4c36ac9fd3088722d45dfa6124a57e98fff99fa6fad247e985329efa63cca5be985d29afa6b6d24be9a1749cfa619be53e9855698fa62e9243e98b029f7a62c1a5de9ae949b7a6c4e24de9ba149d7a62caa55e98bf68dc7acbd316ad22f4c298cf3d361e92cf4c218cd3d31fa324f4c344ce3d309c328f4c5b0c7cb561e98b56907a614c67ee9868397ba62e0e6ee986d593ba610d676e984f595ba61af666e9844391ba6130e7ae98b3d96ba6fed26ae9857692ba63fc672e984e194ba612fa62e986668594a85d30a633e74c7ffcb9d347693674c297c99d357693a74c341ca9d317073274c36ac89d3086b3c74c27acb1d308873474c59ec91d37f693874c7f8ca1d30ccd3074c5b0c81d309fd1ea55fda6124a5f6985319bda63e264f6984629dda66d1e172cabb4c5d24ced322af383451da6122a7b698efa82952b6d31f0b35b4c322c96d31ed339b4c5f4ca6d316d331b4c7ecc86d32be726645f5a6124a5d698fff9b5a6c6524d69a2b49d5a63df255698f82995a6d2520af6a2b4c5ab4f2d31fff2cb4c5d24d2d322af24b4d2ca4e2d30af728b4d6ca4c2d30a5f20b4dc1a4fcd30d072f34c7c1cdcd30dab2734c31acecd309ab2b34c27acccd30d7b2334c326cf4d3219f2d34d0ea4d4d317192534c2c64e4d317c92934c2474c4d308012134c3004f8d316ad2e34c7ffcd8d30aed2634c5da4e8d31f692a34c233cc8d309412234c77e4f0d30d412c34d40a4d0d30c0d2434cc14c110170698b56941a614c660698fff901a610c67fa98fd197ea613866fa985e193ea62d8677a9846795ea63bf267a9a9d491ea615da7ba98bbd96ea610d66ba9854392ea63fc673a986c18aabaa7531fff31d4c2e0c555d43a98b569f6a618b65da986bd9b6a619f64da984439d6a6835255a98576996a6b35245a985319e6a62e7a1fe2acd4c2494d35316c324d4c7e8ce353170728d4c21acc3531edb1d90506a6124a7ea98b5697aa61ada6ea984e193aa6a99276a98fd195aa6160e66a98b8391aa62f567aa9843596aa612b66aa98f6d92aa63eca72a9a05494aa6f15262a9845c90aa62c4a7ca98531972a63ffe6ca98ff1932a6555e74a986c1952a62f7264a98fa8912a6181a1fb0bc54c3004b15317693454c2464915309c13854c2504a1531e953054c2df42cb940a986009fca63ffe5f298efc9bca6119e4f298bb49dca61232572984e099ca6128247298f4a9eca613fa165cad94c7fd4d6530915133752ca6180a6928b994c7e8ca6530dc318ab58ca63ffe4329866f9f4a6cc525d2985569b4a62e924d298b069d4a6eb12552984b6994a61a2a4529852a9e4a63e16592996578322ad2534f492494caf9ce25308732894c5f4cc2530acb2224504a618860ae2bf14c5fd4bc5353213714c24549c532be73b14c2954ac532a770fd9598a6a452462984d29e8a6154a5a2995f39a8a63f664a298f699c8a62c565c28a914d89c4c45374292114c8f6cf85316052e14c220cd853080d0f91530a6102a0880ba14c5caca85308ab3214c32ac88531ed33c14c5f4cb0530a333414c7ccc90530bd33814c31cc533550298438980a6124a40298fff9ff262da65fc985e99bf263da64fc98be99df263e6657c9860599f2610e647c986289ef2610a25bc997fb9af262bc24bc98f889cf262e1e53c9847898f262c1243c986849f7263c125dc9bf649b7262e524dc984279d7263d72) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff2fa2d6114de8b165f27a2c357cee8b1f5f2ba2c237cce8b0a2723a2c785cf68b0c372da2c34bcd68b176f25a2ccb3ce68b0c3529a2c34d4c68b089f21a2c317cfa8b49452ea2c7984d2896d458b569351614c675458431955163f4665458689915161a3a79458ff19651615860aecb4a2c5d24c28949458fff9c51610725145852c85c3ac28b16ad20a2c7ffcfc8b22af2f22dd624dc8b77e92722deee4ec8b0cdf2b22de914cc8b0a5f2322c2474cbd17a458556969162d5a6a458fff929163fea7245b31c949162bda624584b690916163a7c45a29c97116119e6c45b128931163ff2744584279511615526445b9949111615da784592cf8341ab08b16ad3422c2cd4908b0cbd3822d3e14a08b2d013022c9604808b1f3d32e05fe162e925f85915798942df0b0a35272c53e162d5a7785853195e162ffa67858b0191e163c067b85848196e1618ce6b858b2b92e1610ee7385863794e16123e638585df90e1611fe7d85a5dc976169e0a6d85afbc936163f3e75858638956162d7a6585ad02916161b56798584d59661613d66985854d926161b3671858fed94616f50a6185858c9061611367e85864d97a1610d66e85863593a162cf676858f8395a16115a6685865691a16fe0a3d86bd42c3004b50b0c713542c25a4950b09413942c2f04a50b1fc13142c32a4850b44853e42c2a24b90b0cad3642c29ec990b17ab3a42c78eca90b0ad53242d9de416a9448586389e216198a588585049a21619b648858bd59c21614f65085858398216115a4085b3dc8f61afe0b0a892f82d9ee414116f0584b482c629e0b0c013b82c2fa4ae0b09c13382c7e7c8e0b17493d82d7de4d6095b058f9087b62d60b0c012582d6814e60b0dab2982c26acc60b0b5b2182c2aecfa0b09412e82c23e4da0b08a12682c2a84ea0b17cf2a82c5bd4ca0b1df92282c34fcf20b1ff52c82c34c4d20b17b12482c7acce20b17b32882c7b4cc20b0a332082c232cfc0b172b2f02c2cacdc0b56052702c811cec0b0d43372c558162d7a660585fe91816131e7a05869e92812b40b1dfb3502d1fe417f94a0584009c816180252058ba4988168ff2420586d59f01613565c0585ad9b01615764c0584a09d01611f254058610990161142440585509e0162f9e58058b7a9a0163bf24805869f9c0163fea50058698980162f6240058f599ffe613665ff98f699bfe61ba64ff98b699dfe62be657f9844099fe617c21798a3fcc341cf7f33d872dfcdeee4d7f308fd0bef52fe62d5a73f9853194fe62ffe63f98fff90fe6e7727df98bfe977e614066df98b01937e6120675f98633957e62cce65f98b2b917e612ae79f9843b967e618de69f9848f927e6177e71f9847f947e63dc661f986bf907e611be7ef9859a97be697726ef98fcf93be6180276f9863895be6132266f9a63c91be69cf27af9848c96be619426af9b27c92be61b5672f984b594be63cb662f9846d90be618f67cf98656973e62d7a6cf98544933e6198a74f98fdc953e63d820d60b27cc300489f309ab3c7cc27acb1f30a9b347cc366c91f31fdb387cc2504a1f316c1307cc7b0481f30dc13fbcd3de4bef3083937bcc5af4131d4f79bebc9dde62fbe57798b5e99de618e24779864c9ede611fa5b7985fe9ade63bb24b798ffd9cde62d225379863598de6141243798f3d8e71afaf30c712ebcc5b54daf30a3526bcd6da4eaf356592abcc2d54caf3713922bcc77fcf2f33d872cbccf2ccd2f30b0724bcc5c1ce2f317ab28bcc21acc2f3095b20bcc78ecfcf31fb92f3cc2b54dcf30a891edd539e6180276798638959e63e366679844d919e62f567a798435969e619d66a7984ad929e619b672798b3d949e6195a62798b5e909e615127c798662971e63f726c798f6082f4298f30c713a3cc5c64a8f3171b323cc226c88f30c9b3c3cc36acb0f3086b343cc31ac90f309eb383cc59eca0f31f07303cc22b480f30cad3fdcc5af4bf733d8737dcc2a249f73098f3bdcc2824af73083933dcc7b348f7317df3ddcc28d4b7735b6935dcd5964e2714bb98f3087e7ae77317ff29dcc7ffcc7735d5921dcd44e4fb730a7f2edcc25fcdb730aa726dcc7a5ceb730cb72adcc7abccb731def22dcc5cfcf373095f2cdcc323cd373083924dcc7a7ce373593928dcc32f4c3731f3d20dcc5ab4fd730a632f5cc5ffcdd736cb9275cc277ced7309352b5ccd36ccd730919235cdaae4f5731fe32d5cc5df452c56ab98b5692ae6110e72b9854394ae61b5662b9843590ae63bf67cb98bbd972e659b60bfcb65cc5ab499730a633a5cc5ffca9730a35325cd6da4897356593c5cd9ce4b1731fe3345cc221c91730a87385cc36aca173086b305cc5c6c81730d073f9cc5decbe737139379cc24649e730aed3b9cc2dfcae730c5d0fd159ce62d5a47398bff9ece62e925b39b89c9ace6455e4b3985bf9cce6a9925339848c98ce6ba7243398fd19f4e642c60d06ae9cc5ffcda7316c3269cc7b0cea730a3f2a9cc7b3cca731ff5229cc77e45fa979398bf285952b27317ff349cc79843d3d493985c987e8ae2732c3b29f4544e63ffe6139ad1c904e62c4e7e39859a978e675766e3995a3938e6123276398435958e62ef63c38b31cd6da48c730a353d1cc24543f295a3986009a8e618e24a398b569c8e6a7b25239859a988e67576423995a39f0e612325c3984359b0e675b64c3986ad9d0e62ef654398503990e62e0e443986a89e0e62ea2583985789a0e6197a4839916d9c0e614c650398efd980e617f640398ffd9ff661b565fd98bd59bf6618d64fd984439df6619b657d98f3d99f663fc647d986629ef66115a5bd98bc99af663f724bd98fd19cf663e7a1782a9ecc7ffcc7b3165f21ecc357cfbb31f5f2eecc289cdbb31e1726ecc245cebb30c372aecc34bccbb3176f22ecccb3cf3b3170f2cecc30d4d3b30d3524ecc20e4e3b3089f28ecd076418bd61d98f348588a83b30a633f6cc7ffcbdb31713376cc27f49db317493b6cc7984adb37589336cddfa48db32c3b3d6cc337cb5b34359356cc36ac95b3) (ReplayFast.packedGroup 6 0xc3924aad5964e2ab4d893bf4545563ffe4c54b0aac2df4c8a94155a6c482952fcab16ad2f2ac5e84dcab7255272ad0954ecab1f9d2b2ac5984ccab1fff232ad3154f4ab0b352d2acd36cd4ab0b19252ac798419ed72558b309495619ce6255b56292fe284ab1fff3e2ad9154b8ab089f362ac258498ab0af73a2ad2fe4a8ab17c93fa259156166a4455968082ff2f0ab17ff2c2ac7ffcd0ab0a7f242ac25fce0ab0aa7282ac5a9cc0ab1e97202ac265cff2b0cb72fcac7abcdf2b1def27cac5cfcef2b095f2bcad5794cf2b4bf923cac5ffcf72b1df72dcac30e4d72b6c1525cac77ece72b17fb29cac36acc72b086b21cac27acfb2b0d9b2ecac221cdb2b170726cad8854eb2b0b7f2acac2814cb2b799522cac25843d3d79958bff966563d3e69958556926562ffe7195866e94656ed2a619586be9065613be7e95851a97a56acb26e95beb293a569fca096cbb4ac31c4ad2b0925334ac2ab48d2b0a633d4ac5ffcb52b6895354ac323c952b0945394ac7d14a52b1745314ac593c852b1fe33e4ac2824b92b6495364ac277c992b0a353a4ad5964a92b279f3eb2592562d5a44958be69e2567a965895862e89162d12b0925244ac2ab4e12b0c63284ac2ffcc12b17ff204ac7ffcfe2b31972f8ac8a5cde2b5661278ac5f4cee2b2be72b8ac7bccce2b1df3238ac342cf62b17cb2d8ac22acd62b3eaf258ac8f6ce62b09df298ac3694c62b4515218ac204cfa2b0b452e8ac2b8cda2b164f268ac7a4cea2b2b7b2a8ac248cca2b0bed059e5145618e2791584929645618c669158531924562ffe71158ff19445611266115857190456b42a7e159ea5978561b9a6e158be693856147e76158504958562fea661586a2918563e467a158f818593ab42b17ff350ac210c942b17c3390ac5c8ca42b17f5051f5885614c6421584319f0563f465c15868997322d82b17ff260ac5984e82b4de52a0ad6f94c82b0c35220ac24d4f02b09df2c0ad5964d02b4d89240ac5af4e02b0c8f280ac5d24c02b0c05200ad1124ffcb17d32ff2c32ccdfcb087317fb53f96124a77e58bff95f96185267e58b1491f96191e7be584a28593ab7cb0aad35f2c5ffc97cb796539f2c5af4a7cb0bfd31f2c323c87cb0d7d3ef2c30a4bbcb09df36f2d596412d94de58bff87a7aebcb0a870ff1557962ffe65e58be49179688ca79e58efb96796187269e58b30927962ffe71e5ab3294796f2ca61e5861a90796126a7ee58f4f97b9613be6ee5ab2c93b969b1276e5beb295b9616fe66e5adb291b9699ca7ae5849296b962d5a6ae5853192b9612fa72e58bce94b963fc662e58fd190b963e8a7ce585a297396160e6ce5963d87aa299cb0c713a72c2494a9cb0a633272c5ffc89cb16bd3c72c5c4cb1cb1fe33472c2b0c91cb1fa33872c341ca1cb0b073072c36ac81cb17ab3fb2c27acbecb3d4b37b2c246c9ecb1ea93bb2c3514aecb0a0933b2c2f348ecb17493db2d6ca4147d5b6584439ad961b564b658f0d9cd961a0e5365843198d96137243658b5e87aa2facb0a052eb2cf79cdacb444926b2c57a4eacb2be72ab2c5f4ccacb177322b2cde3c999179658bff96596c04a69658b5e9259617fa716585bf945961a7a61658647905961afa7e658502979967bce6e6597d79399613be766595f38fabaaccb0a633332c5ffc8ccb1dfb3d32c5fecb4cb0dab3532c21ac94cb0d7b3932c221ca4cb17073132db51484cb0b7f3e32c2814b8cb1e9f3632c337498cb160d3a32c57a4a8cb40a13232c224c6fc144658bff9e196e14a5865ac9c9a196dd4a486585bf9c1963d3e50658bff98196af4a4065afd29fe96126a77a4afd2c5ffcdf4b0bfd27d2c35f4ef4b7bb904ef55e963bf667a585fd91e962ff67ba586d596e962f566ba5843592e96127673a5867d94e96110e63a5848d90e961ad67da5844d976962ffe6da5bddc9369613be75a5849a956961afa65a586b491696180279a584929669614c669a584c892696163271a597f194696138261a586b09069615427ea58b2e97a962f266b24b752c5ab49d4b17ff3b52c5d24ad4b54253352c24d48d4b1e9f3d52c277cb54b5d253552c35b4954b54c93952dc294a54b22af3152db294854b1fa33e52c341cb94b0dab2a525b2962ffe4ca584e19d2961b867538aa52c26acc94b0d7b2252c33ecf14b08872c52db514d14b40a52452cb1ec160d70a58bff94296107260a5b20c8323a814b0c013f92c2494be4b0a633792c8abc9e4b0d693b92c2c64ae4b09c13392c25048e4b0aa13d92d4c94b64b097d3592c7f8c964b1f453992c2d1413515325853198c962cba43258b899f496ba721fe2ae92c3004da4b16ad2692d5894ea4b0d072a92c7c1cca4b0dab2292c31acf24b09ab2c92c2a6cd24b0d9b2492c35ece24b0c9b2892c2bb4c24b08a92092c5aa4fc4b0c992f12c2504dc4b6f052712c3004ec4b0be92d82558962d5a66258531918962ffe7a258431968963f466a258689928961a3a72258576948962ef66225843590896150e7c258ff197096ba726c25915793096107274258b5e8323aa84b16ad3212d8314884b60253c12c2bb4b04b0d7b3412c5dec904b0dab3812c21aca04b0a8721e2580962d5a402585319ff16cf8a5fc584319bf163f464fc586899df162f3a57c585619c312cf8b0a6323e2c341cf78b17072de2c36acd78b086b25e2c221ce78b17fb29e2c2ff4c78b17131d0d50f1614c67dc58efd977161a0e6dc585fe937163f4675c58b898daaaab8b0b3532e2cad1c8b8b086b3ce2c5dec48ad59c5840693b12d38b083924e2d9064168d71c58531947161afa61c585fe907165af27ec58fea97b163bf66ec58b668deca9d8b0aad3b62d5964ad8b5b693362c28d48d8b096d3d62cb0ecf2715ac584e887ae2d58b0c012562c5ab4e58b1fff2962c2644c58b09172162c255cf98b0a812e62c3604d98b0b352662cd36ce98b2b472a62c21acc98b0d6b2262c5decf18b60c52c62c2bb4d18b0d612462c35a4163170c58ff19431672f60bfcb062c24742d5940c58f308585afe8b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x584d8efd9a136122a484d86d59c136f76a083ea826c24c45801604d84009013611967f8d8b6597e363da66f8d851993e363d66778d861995e362f62678d8498822028f1b0a633dc6c35f4b71b0bfd35c6c77ec971b0dab39c6c221ca71b098731c6c7f8c871b16cd3ec6c594cbb1b231b36c6c210c9b1b0acf3ac6d14e4ab1b0d3132c6c7acc8b1b342f0f3a5e6362d5a598d85319a6363ffe498db5869c6361abe518d8faf98636144e418d8f0b9fa36186e5e8d86979ba362ede4e8da2469da3618be568d86be99a361a6a468d85fe9ea363bf65a8d8ffd9aa361b564a8d86359ca3613d6528d8fed98a361276428d84439f236130e5c8d8f3d9b2361aaa4c8db99a9d2363fc6548d8b66992366eb21652a246d4234f11b16e92c46c30e4d11b16612446c3014e11b174928c4542363ffe608d857b902368e1a7f0d844f97c363ffe6f0d8f3093c36f772770db1fa95c3619be670d8f068297a8e1b1fff3d86c20e4b61b64190b875ac36166a4b0d865e93432e61b0a632986c26acc61b1fab2186c36acfa1b086b2e86c77ecda1b0a87130d5343618e2750d8531954368eea650d86be9143617fa790d8efd964363ff6690d86d59243618d6710d84f5944361b36610d8443904363cf67e0d8ff1978362d9a6e0d989c93836c92a0a08bb06c59843eed560d8ff6857a2cc1b41f52306c5af42c1d7a0d97fb9683618a26a0d8ff0928363c12720d8584826d2a41b1eb33106c2ecc841b1ed33e06c20ccb81b08cb3606c2a2c82a94c0d85569d03618c6540d851a99036acb2440dadb49e0362caa580db0069a0363ffa480d84019c0361646500db4fa989c2c01b0aad2006d7824fac97ff5840097fd6155a6ff5856493fd62d9277f58b1b95fd611ae67f58f7491fd62ee67bf5847996fd63da66bf58be992fd63f6673f5865994fd657ce2ff6b1fac2ab487eb0a35375a5f7d63c1a5df58aff9b7d6ebea1fdea6fac207418a975f58556957d6146a65f5ab2c917d6b6d279f584b6967d69b127938b4fac269493eb2be738fac5c8ca3eb1fb330fac7b4c2c5541f5854c9fbd618e25ef58b569bbd614c64ef5995b9dbd616fa56f58efd99bd61b5646f58bb59ebd615365af586cd9abd6110e4af584c39cbd6193252f58ff198bd63bb242f590e79f3d613b25cf585249b3d618ba1652a67ac2a0ce9eb09d12a7ac2ed4c9eb1fb1227ac592cf1eb0dd304d9563d6126e68f58ba4923d6180a70f58f74943d62ee660f58679903d63da67f75841997dd63f666f7585d993dd62f6277758fd895dd62c6267758568823c28eeb5b75195b5edd63da65a20adbac298cd6eb1dfb25bac2fece6eb0dab29bac5eacc6eb176b21bac27acfaeb0a9b2ebac366cdaeb088726bac261ceaeb0cdb2abac7f8ccaeb097d22bac5af4f2eb56752f3a565d63d6669758bd9925d63da671758519945d6119661758b95905d616567e75979d9fd82bceb0c71373ac32649ceb0cc53b3ac33c4439d56758638999d6124a46758b569e9d61a8a5a7584a29a9d614124a75864c9c9d6139a52758b29989d618ba09d8a13ac298cf8eb44752e3accadcd8eb1dfb263ac36ace8eb08872a3ac7f8cc8eb097d2f9a511d6656e78758531961d63bf6687585fd921d62ff6707586d5941d62f5660758435901d613d67fb5844397ed6180e6fb586dd93ed63fc677b584be9e2d2af6b0bfd33dac77ec8f6b0dab3ddac221cb76b5f350ff15aed6159a0a08a5dac2ab4e76b1f3329dac32ccc76b1ed321dac5f4cfb6b08cb2edac322cdb6b096d26dad1ad43f2975b58556956d6101e65b58473916d63c8e79b5ab2c966d6b6d269b584b6926d6836a71b58f7b946d63c1a61b5b89c8283a836b0aad3f5ac2454bd6b46b5331c5bad6acb24eb5adb49dad6cc7256b5848a99ad612da46b58af682952f56b0b7d2d5ac2ff4d56b1dfb255ac2fece56b17fb295ac36acc56b17ab215ac21acf96b09eb2e5ac221cd96b0c07265ac36ece96b0cbd2a5ac298cc96b1fe3225ad7cd4f16b0c712c5ac2494d16b0d0d245ac2b0ce16b0ba3285acf52cc16b1f83205ac2734fe6b0d45050457cd6199a6558b79ad34d49e6b16cd3b9ac85347a955735995b99cd616fa473586b49ecd63bf65b35982c9acd662824b3586d582a6ae66b0c71299ac2494c66b0a63219ac7c4cfa6b08c52e9ac7cb4da6b1ecd0504534d614c675358ff1954d62d9a653585618f52a8a6b0a353c9ad6da4b26b4135349ac2bfc926b1e0d389ac58fca26b1749309ac3014bf09413584009f8d6140a5e35866e9b8d614aa4e358b2a9d8d6122a5635858a998d63fca46358ba49e8d611025a35b1389a8d6455e4a359f659c8d613a652358fd8988d62f62423586e99f0d62d6a5c3585159b0d616464c358f3c8330ae86b1fff2a1ade154c86b4835221ad00d4f06b0da72c1ac5e5cd06b615506af520d63ffe70358453940d6152e6035b0aa8597a806b0c013feac31c4bfab1fff37ead9f549fab16e13beac7b84afab55c50b1359f56f9aa47d5a5ea9ef562ece5bd58ef39af563cae4cd4a5eac5ab4e7ab63d529eac5e849ca963d58fff90f5685aa7dd5861c977569baa6dd5b0aa830da9bab0a633aeac7ffcabab52d532ead33548bab08673ceac295cb3ab1f5f34eac2cd493ab645538ead8094a3ab0cbd30ead5d5483ab097d3f6ac57fcbdab0bdf376ac7f8c9dab08873b6acb21cadab0dab336ac31ec8dab08ad3d6ac2b34b5ab093f356ac5e7c95ab0a35396ac3374fc5152d58fff98b56c2aa0d2ea16ad8554a2a97cd58fff97356102e6cd5b0aa85dba99ab1fff3a6adf954a9ab7d55326ac294489ab17873c6ac245cb1ab0b35346ad809491ab0cbd386ac2d5ca1ab5755306ac2c5c81ab16173faadeee4beab083937aac30e49eab0ae73baad906419cd5755853199d561afa475585fe9ed563bf65b558ffd9ad561b564b5586359cd56110e53558f3d98d563fc643558b66822b2faab1fff2eaad8554daab0a2726aac785ceaab32cf2aaace67ccaab0c3522aac34d4f2ab0c5f2caad4554d2ab) (ReplayFast.packedGroup 6 0x4d9d8faf8cb3aeb3b09ef2acec347c8339659dbc7691676197e799d867f9d872b33b1fff34cec30bc933b0d2f38cec2ebca33b0c6f30cec2cd4f1d9419d86009fa762d5a5e9d85319ba763ffe4e9dbb0e9da762bca569d85f299a763ede469d860f9ea76163e5a9d859a9aa76197a4a9d95a39ca76c8aa529d843598a762d7a429d8f5d9f276120e5c9d8b839b27616de4c9da70e9d27619de549d851a99276acb2449dadb49e276813a589d84299a276963a489d8ff19c276590e509d8566982763bea0aeea04ec298cfe3b08ad2f8ec31ecde3b0dab278ec221cee3b1fe32b8ecee9cce3b0b93238ec7c7cf63b08f52d8ecb0ecd63b7e29057752c7618e2731d853194c7610a6631d8ff190c76190e7d1d8b4397476590e6d1d8bd59347618d6751d8566954761492651d85cd914763d36791d8577964761932691d848a924763db2711d852a944769b12611d961d9047611ee7e1d8f8f978763cd26e1d8b1187e8a9c3b38e705315d8763ffe561da90e99876f43a461d859a8227af43b1fff2d0ec7e7cd43b721d250ec2d7c659d721d9cc39e3b2a43b63ed310ec2cd4843b39873e0ede3b4b83b4ced360ed6074983b65ed3a0edbfb4a83b17df320ec28d4883b56593c0ed36248039581d85ae9a076efda481db7f69c0762fbe501d851a98076acb2401da80a9bde2ffdb0a052ff6c8a5cecc96fedabf693fb6101a3d86bbf6d2fb495d957ed868399fb62e0e47ed86d59efb610d65bed84f59afb62cf674eca5f6c28d4e7db5b6929f6c345414a963ed8fff90fb616be7ded846f977b6659e6deda8aa937b6186a75ed869a957b692aa0c5eb2f6c5ab48bdb0a633cf6c2cd4b3db398734f6de3b493db160338f6d33b4a3db46ed30f6c7e8c83db0d073f76c5c1cbddb0dab3776c21ac9ddb09eb3b76c59ecaddb74ed3376dd7d42fbd46ed8eff9ebb654ce5aed85029abb6981a4aed8bef9cbb644ce52ed8efd98bb63ff642ed86d59f3b618d65ced84f59b3b63cf674eca676dd154181d74ed8638953b6195a64ed8456913b615126d34bc76c5ab4b1db258114105a3b618e248ed8b569c3b614c650ed8bff983b63ffe40ed8f469fdb6131a5f6d845b9bdb62bde4f6d8f9f9ddb62d7e576d8fdf99db63cbe476d859a9edb63e5a5b6d95fc831ead6db0c7125b6c5ab4e6db0a6329b6c5ffcc6db1fff21b6c5db4fadb1f6d2eb6c23b4dadb0ced26b6c2c74eadb0d6d2ab6db9b4cadb1e8d22b6c2634f2db1f3f2cb6c797cd2db0b3524b6c7cb4e2db1e7b28b6c31acc2db1ffb195b505b63c1a7e6d8b4f979b6c7ea0c3eb736c5ffc9cdb1fff3b36dd0d4acdb15f53336d50b48cdb0a7f3d36c25fcb4db0aa73536c5a9c94db1e973936c265ca4db0cb73136c7abc84db1def3e36c5cfcb8db095f3636d51b498db0c393a36dc2943bed546d8bff991b6b272446d865e9e1b6c25a586db83687a7ad0db0dab2436c77ec656d706d8638941b6124a606d8556901b614c67fad8bff97eb62e926fadb55693eb6186a77ad849a95eb613be67adb1fa91eb6455e7badab2c96eb6b6d26bad851f92eb6d94a73ad84b694eb6ebea63ad8bf290eb63bee7dad8fca976b63c2a6dada756936b61b5675ad84f5956b619f665ad8443916b6130e79ad8ff1966b612fa69ad8b29926b6179a71ad8b2e946b6141261ad8bb4906b61a8a7ead8f6797ab62c9e6ead8efc8caba9d5b171b3b56c201cad5b0d073356c2e8c8d5b1f833d56c26e4b55b0d69048c5aab62ffe4aadb3e29cab669b652adac5698ab63bee42adbc569f2b613865cad85d19b2b6c65a4cadbafa9d2b61b5654ad84ef992b63bf644ad86be82ff2f15b17ff2456562b62ffe68ada796922b6147e70adb1fa942b613be60ad86be902b617fa7f2d8bfd97cb610d66f2d86dd824329e5b16ad3b96c270cae5b0ba33396d8cb48e5b0dab3d96c77ecb65b08073596c2ff4965b1f833996c7e74a65b09b9048c58cb618e2432d84929f4b614c65d2d84f59b4b6110e4d2d84c39d4b63fc6552d84be994b62ca6452d85fe9e4b6179a592d85fd9a4b61412492d8bd59c4b61a8a512d860387e0ac25b0a632096c5ffcfc5b0b7f2f16d3794dc5b7bb92716c277cec5b0d7d2b16c24d4cc5b0bfd2316c77ecf45b17fb2d16c36acd45b086b2516c221ce45b0dbb2916c7f8cc45b0b0d2116c5f0cf85b0dcd1ea5570b658766c2d91ed930b61906742d840287c8aa85b1fff3216d6734885b17613c16c7e1cb05b0a473416c7b1c905b17c73816c589ca05b08a73016c369c805b0a673fe6c2cd4bf9b34db37e6c32f49f9b5dcd3be6c249caf9b6bcd33e6dcf348f9b17a13de6c5984b79b48c504a35af3618724bcdb4e28251ae79b0c2729e6d8fd4c79b0b2721e6c7834fb9b7bb904b35773614c66dcd86be9373617fa75cd8efd957361b5665cd849d91736110e79cd9a988d502b39b1fff34e6d5d34939b0a5138e6c5e1ca39b176730e6c779c839b08173f66c245cbd9b0a973766c5e5c9d9b1e573b66c2cd4ad9b34db3366d7d548d9b4f4d3d66c32f4b59b16173566c298c959b6ccd3966c7c5ca59b1e0d3166c2d5c859b7bb93e66c2c5cb99b0d7d2bda5b33610ea4ccdb1fa9d336162e54cd86be9933617fa44cd8efd9e3362ff658cd86d59a33610d648cd84439c3369a6a50cd86dd83432c19b0a632066c2c5cfe9b0d7d2fa6c2ff4de9b5ec511a253d362cc2774dab9a8339aae9b087133a6c318c8e9b1fff3da6de634b69b0c8d35a6c2a34969b168d39a6c5c9ca69b089731a6c2cdc869b16ef3ea6c22fcba9b0dbf36a6c2d8c9a9b165f3aa6c2cd4aa9b34db32a6c32f48a9b714d3ca6c20e4b29b0c3934a6c7c3c929b641904fb5c536153e514d8f30985362e92414dbb269f9362dbe5e4da7269b936ae6a09f6a726c3014b499764d8531959361afa664da3c69193617fa7a4db3da820fab49b0a353526d8934949b17d33926c2b2ca49b4d8924b85893614c6424d85ff9f13619665c4d86c59b13610564c4d84289d1361122544d853e9913616fa444d995b9e1363daa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc012641c31c4e90709252a41c5ab4c9070a632241c2194f1076efd2c41c5b84d1071ee12441c32f4e1071f3d2841dd974c1070d692041ccadcfe071dfb2f81c36acde070d9b0f6c53c0e2d5a7703853195c0e12d6670386b591c0e1b567b03843596c0e1af66b03844392c0e2ff673039bad87f8aa6070b1d3181d5d54860709273e81d3b14ba07083913c35b40e174a6b6ca681c5e84ea0765032a81c79841add6503a0629140e18027903a2de9640eb00669038f7c9240ee406710384209440e188261039a6d9040e2d5a7e038b309780e2c0a6e038efc9380e3ff2760384a39580e12ce660386639180e3e8e7a03858c9680e3e7a6a03b9949280e2ed24444b901d0ff4a4075c5d3101df00c840753fd377e5f00ec8aa5c038f309b00e2cc24c03aa019d00eb0fa1f56aa01c5ab4c80778ed2201c7e74f0070b19067b5600ecbfa6803ae2e9200e14c67003aafe9400e3cc26003a1fe9000ea7fa7ffdb77e97ff6197a6ffdbc7693ff6c8aa77fd84be95ff63fc667fd844391ff6590e7bfd86d596ff618f66bfd845692ff6159a73fd85fa8327aa7fb587d31fec59843ead43fd8b8d9f7f6f47a3abaaefec21c4dbfb0c6326fec7ffcebfb168d0f2a557f63cc20c26b2fec79848bfb0b6f3cfed27f4b3fb1ec734fec229cc3f949fda0fe9c7f613ae51fd8f9b987f62cc246fca0fedbbf4fdfb64552f7ec2df4f1d96efdbd7e824929dfb0dab3b7ec21acadfb09eb337edbb744e4d46fdb57e833daf5fb1e652d7ec3594f0796afd849292bf684fa72fd84a494bf63e9262fd846490bf63cca7cfd86b2973f6e9fa6cfd8b23933f674b63c9aba7ec31c4a9fb34db327ec5c6489fb0b193c7ec5f24b1fb48fd347ed60f4141148fd84009c3f62d5a50fd8631983f614c640fd85339fdf64f0e5f7d865e9bdf63e7a4f7d86309ddf63f42577d841c99df6d572477d84409edf63fc65b7d8b699adf613a64b7d85e99cdf61126537d8f6998df61ba6437d8be99f5f613e65d7d84859b5f613964d7d8b159d5f61456557d8f79995f61156457d85719e5f63c8a597dbf3e9a5f612ce497d90b19c5f614c6517d8efd985f61a0e417da49c82ff2fcfb1e232f3ec8f6cdcfb0da5273ec2ab4ecfb0bff2b3ec5c0cccfb5f5d233ec7c8cf4fb0d232d3ec21d4d4fb1f1d253ec5b74e4fb0cc3293ec7bb4c4fb16c51793509f675767c7dac3e971f6184e6c7d8400931f618c2747d8fd0951f61102647d8619911f61466787d8b65941f2b0fb0c01343ec5ab490fb1ec9383ec27241a31507d8492981f6155a407dbc769fef675b65fbd858e9bef616324fbd8bcf9def63e0a57bd858299ef612da47bd842f9eef63f1e5bbd864193af2d77b35db25dec8f6ce77b2e2b29dec7c8cc77b0aad21dec318cfb7b17032edec220ccb796dbd8556936f618c675bdae16956f63e0665bda094825b28b7b09253cdec57d4b37b483d34dec7be4937b663d38dec5ba4a37b0b0530dec7c14837b09053f5eda0f4bd7b1e61375ec78bc9e794ebd84009daf610e256bd855699af618c646bd85ff9eaf62ffe5abd8fff9aaf618c24abd8fd09caf613a252bd844098af62da642bd85e99f2f63da65cbd8be99b2f618164cbd85259d2f6169654bd84e5992f62c5644bd84559e2f647b658bd86919a2f63e4648bd8f8e9c2f62dba50bd8af6982f63bda40bd8fda9fcf63d725f3d85099bcf62e121f8ca79ec2004ee7b0aad2b9ec318cce7b0bff239ec5d24f67b0c612d9ec7e84d67b0881259ec5b4ce67b0bd3299ec7b4cc67b17d3219ec7accfa7b090b2e9ec272cda7b162b269ec22acea7b085f2a9eda4f4ca7b1ffd229ec200cf27b0dad2c9ec7eb4e4b9693d8b5e924f647b6713d8fa7944f63f1e613d8587904f610727e3d8422978f613a26e3d8541938f61b4a763d86d8958f62cf20d22b31ec7984a4b9463d8b3082ddaf47b0dab2d1ec27acddb96a3d8492928f62d5a723d8efd948f687ba623d86d5908f6174a7c3db5b693f72b87b0c01361ec5ab4987b1ec93a1ec2724a87b381b321ec8d8c887b1f7d102d5e0f6ddba583dae6e99b72d07b1e61054f520f6b8ba703db01e940f63cc20836b01ecd36c807b1e612bee5ff76124a5fddb8ee8298adfbb2f1b057153f761af677ddb12e82bb2afbb495d33eec5ab48fbb0c273deed7374b7bb66dd35eedbb7497bb525d39eec2c64a7bb0cbd31eec8b6c87bb09253eeec298cbbbb1dfb36eec7fec9bbb0dab3aeec31acabbb088732eec276c8bbb1fe33ceec7d94b3bb1e2534eec314c93bb0a5317745c7763bf651dd8ffd987761b5641dd86359fb76110e5edd84ed88a6addbb0c71276ec2494edbb1f492b6ec2324141166dd8b5691b7614c67add84f596b762fd66add86d592b762cd672dd8efd94b763d0e62dd85fe90b763e7a7cdd865e8b76ab9bb0925366ec298c99bb0d7b3a6ec5deca9bb0dab326ec21ac89bb16db3c6ec77ecb1bb0a87346ec2ff491bb0cbd386ec7f8ca1bb0c53306ec214c81bb1f653faec7d2476795f5d84009bd7618c64f5d85319dd7612ce575d859399d76197a475d8f9e9ed7618c25b5d8fd09ad762c0a4b5db55c9cd761102535d8ff198d762da6435d85e99f57611265d5d8f699b5762fa64d5d8b159d5761156555d91ed9957615c6455d8b819e5761a46595d86a19a5763cd20cc6a4aec2494e2bb16ad28aec298cc2bb1f8520aec7994fcbb0ba52f2edadb4dcbb0cbd272ec7cf4ecbb0aed2b2ec35ecccbb177b232ec36acf4bb086b2d2ec77ecd4bb0a87252ecb39c17f9725d8b6e82c8aa4bb1661067b58976c18a1718a12ec20e4f8bb16bd0573571763cc20b6eb62ec7ffc98bb0b353a2ec597ca8bb0b5f322ec7d7c88bb0a373c2ec34bcb0bb1f6f342ed455490bb399f382ec30e4a0bb096131f658176146a405dab2c9fe769b125014afcecad1cdf3b086b27cec5dec5041779d8fff95e76b33a679dbace91e76a73a7b9da1ce96e76166a6b9d8b2f92e763ebe739db1f68227aa73b17fd31cec2efc8339439d8fff9f676cb3a5d9d8b2f9b67616be) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9872589c7f8ce62716252989d044cc6275f352189c7c5cfa2763f52e89c2c5cda2760cd2689d34d4ea2716cd2a89c339cca270b572289c8c6cf22716532c89c2814d2270cdd2489c7b9ce22708432889da7d4c2275975229c5044e18727e1386739784e656e6e1385be9384e60b276138efd9584e8846661386d585daa8c274d890af45e84e124a5a1384329a84e3c5a4a1385fe9c84e52f63d4aa909c58a42bd16213a6919084e197a7c1384929704ee6c66c138f7c9304e1aca741395a39504e10d664138bbd9104e140e78138b839a04ab02716bd3f7a5a04e1802481386389c04e124a5013a6f19804ebdc6401385209ff8e2c825fe38ef39bf8e102e4fe3854b9df8e3cae57e3857899f8e3de247e386739ef8e2c2e5be3b36e9af8e18724be38ba49cf8e83c653e39c2098f8ef77243e391579f78e16ae5de38b829b78e655e16e6a6f1c3004ebc708412af1c3104cbc71ec722f1c5f1cf3c708a72cf1c299cd3c7094724f1c309ce3c7278728f1c30e4c3c77ee320f1d5d54b5857ee3b02e8249abdc764553771cb4049dc74e1d3b71c5af4adc71f3d3371d738c8dc76ae33d71c7cdcb5c709ef2f7e5ab8ea5c64ae384729cb8e2fae5efca971d338cc5c709d72171c2df4b3397ce3a6c491122b9c70c773671c347cbdf94ce3a3b19d38ec9c654e3841b9150ac9c750e32271d7bf4f1c71f572c71c78dcd1c70cd72471c79dce1c70c393ff65438e124a60e38b829038eeec67f63bc7697d8e3eae6f638f1b93d8e96c60cd6bbb1c5ab4aec7179d33b1c7e0c1b454763847b9ed8e16de5b6386779ad8e1a1e4b63861c98172e6c7516329b1c2394c6c71fc721b1c305cfac70c2f2eb1c27bcdac70d1f26b1c23dceac70c392ab1c2dbccac7796322b1dd60cddb97963b22a9658e9c3a69638b5e9258e19de7163b02e8343aa2c7486330b1c591c82c71f673f31c275cbcc717d73731c7cdc9cc70c773b31c7d5cacc70c393331c20dc8cc752633d31d9154b4c74e1d3531c5af494c71e373931d817419ad526385319898eddba426384f59f18e2fd65c6386d59b18e2cd64c638efd9d18e3d0e546385fe9918e3fc644638bbe9e18ee2fa58638f1b9a18ef7721e76a431de88ce0c76a232831c298cc0c75fa32031c7f8cff47686d044357e8e124a6fa384be93e8e17fa77a38efd95e8e3ff667a386d591e8e18d67ba384f596e8e130e6ba38f3d92e8ecd4673a3a4d194e8e3e9263a3846490e8eddfa7da393c39768e3d8e6da38be39368e114e75a385339568e128e65a384b39168ebb9a79a386139668e107269a3bff68e102934708ad38d1cac9ca3472d0130d1c333483471ec73f51c5f1cbd4708a73751c299c9d470c273b51c2c9cad471df5298159a8e18e246a384929ea8e3bce5aa3840b9aa8e152e4aa38f2b9ca8e15e252a38f7898a8e19ce42a385ab9f28e2c2e5ca3861c9b28e2e924ca3bddc9d28e894654a39c209928e10ca5754a251c2004f1471de72c51c205cd1470a972451c795ce1470ce72851c2d5cc14716172051c30e4fe470a052f91c3374de47160d2791deee4ee470b172b91c5b34ce47177d2391c594cf64708432d91d65d4d6472e2b2591c5ec4e6471fb12991d8944c6471ed12191c7c5cfa4708812e91c208cda471e310f735348e1802752386389548e2dd26523b5619148e148279238b209648e3bce6923840b9248e152e71238f2b9448e1502612386c09048e3de27e239a6d9788ee8461616b711c298c9c470d7b3b11c5decac470dab3311c21ac8c47717d3af25e88e2d5a5a23a72e8298ad4470a632511db08ce4471fe32911c221cc4470a872111c36acf847086b2e11c77ec594d6c2384be9308e158643c2ba11dc08ca8470b573211d0974bb85442384c89e08e1ad25823b0669a08e17b248238b6a87a42e04709252811c5ab4c0470a632011c2644ff871f052fe1c32f4df874f0327e1c3584ef8717192be1c2c64cf8760c523e1daae4f7871fe32de1dc5f4d7870dab25e1c35ece7870aed29e1c25f4c7870c5d21e1c2ff4fb8731370fd15770ef7726dc3858b9370edd8675c3865e9570e124a65c385319170e132279c3b0669670e9e0669c3ad619270e3fc671c386b09470e1aca61c384439070e16327ec386d597b0e3bf676c2b761c5df49d8716cd11a25db0e14c656c385fe99b0e2efa46c38f9e9eb0ed5721fe2ad61d7e742d596ac3860092b0e124a72c3af2194b0e3df262c386b290b0e3e0a7cc384829730e160a6cc39d5d9330e197a74c395a39530e10d664c386b59130eba8678c384209630e188268c38f639230e2f8e70c384539430e14ce60c384b39030e198e7f438fa397d0e70f66f438ba493d0e2f1a7743850695d0e1506674384e891d0e4d6a7b438fd896d0e1a866b438f5992d0e2f6673438f6994d0e146663438b9590d0e16567d4391ed8348aba87645536a1cb4049a874e1d3aa1c5af4aa87794332a1cf9848a8732b73c765e50e11ca594386179a50e13de4943868f9c50e3e3e514386779850e1a1e4143841c9f90ef7720b6eaf21c3004dc8716ad2721dda0cec875a832b21c2394cc8715e52321c2f94f4871fc72d21c30bcd48709ef2521c347ce4871e812921c5e04c4870b6d2121c32f4f88743fd2e21c2dbcd88709252621c298ce88709912a21dd60cc8876edd2221cad1cf08764552c21c21acd0874e1d2421c5af4e0870d6b2821c346cc0871ebb2021c5c1cff070cef2fc1c343cdf070d6127c1c28d4ef0708392bc1c5c64cf07565923c1deee4f70709a92dc1d0274d7071f1f25c1c214ce707086329c1c7f8cc70709b921c1c221cfb072c872ec1c36acdb07234b26c1c5b6c3ec9758385319560e13d665838bf59160e1b5679838b359660e3bf669838f439260e17fa71838b5e9460e3fc661838bbe9060e1a1e7e83b8be97a0e19de6e83841c93a0ef7721f1ebb41c3004ad0716ad3341c7b248d0716473d41d0ff470355a83b6419aa0e568e4a8384359ca0e2ef65283bf7e98a0e1802428386389f20e2dc25c838f708915ad907) (ReplayFast.packedGroup 6 0xdd4bd05c2004b4170aad3505c298c941771f33905c2394a4170ce53105c2b9484171ee53e05c5f1cb81717d73605c20bc981716ef3a05c7804a8170d6f3205d424c88176efd3c05c7f8cb01717493405d402c901708393805c5af4121d500b84389802e3ffe400ba9f99ffce11de5ff3851a9bfce3f2a4ff38f859dfce111657f3864599fce3da647f386e99efce2fa65bf38fd99afce16664bf38b259cfce19667a0ca9f9c5df4c7e716cd21f9d58ccfbe70bfd2ef9d2a4cdbe71dfb26f9c7fecebe70dab2af9c31accbe70bdb22f9c24ecf3e71e7b2cf9cf364d3e717550f96527ce16ea2552b8f9c3004a3e716ad30f9c298c83e74c733f79c5794bde71de53779c7f1c9de70c2f3b79c27bcade70d1f3379c7a048de717813d79c2dbcb5e763733579c816c95e71fe33979c221ca5e70dab3179c25ac85e71dfb3e79c2ff4b9e716bd3679c343c99e708393a79dfdcca9e74e8317c0593ce3f6644f384399e3ce18e658f38f699a3ce2fa648f385199c3ce2c5650f38565983ce195640f3961d8dc7afee709912fb9c7834dee70d6127b9c2bbceee717492bb9dedcccee7625123b9c8abc5f017b738f7c96dce180a6b738efc92dce11ee73738ba794dce3cd20b18b1b9c249486e752733eb9c33bcbae7467336b9c7be49ae70ca53ab9d3a0caae71df932b9c7fe48ae7174f3cb9c5e3cb2e70c2534b9c7b0c92e71f7d38b9de84ca2e70c7130b9c249482e70bfd3f39d284cbce71dfb3739dff749ce709cd3b39c36acace70d453339c27ac141146738b5e9e9ce1a1e5a73841c9a9ce9d064a738f069c9ceff0a0aeea939c5df4c4e716cd2139c2ff4f8e70bd52e39c77ecd8e70dab049d531ce14c67473bc39951ce13ae4892b239c214488e71e110f245e1ce14c65873a0999a1ced7664873902d9c1ce3fc650738443981cea126407386d59fece3e6e5fb3863b9bece106e4fb384b59dece3bf657b39f3099ece17fa47b38b5e9eecef1c65bb38b6a8fe02d7670c7125d9c2494e76776b329d9c5df4c76716cd21d9c2ff4fb671dfb2ed9c5fecdb671ffb26d9c36aceb67086b2ad9c31accb6709eb22d9c306cf367093b2cd9c36ecd3671e7b24d9cd504e367313928d9dbb74c3670a0920d9c7894fd6774d32f59c3434dd6717752759c5a443c9176b3be9995ace8d6666b38f1b948ca8d676ab33d59c20dca4655ab3a628834aad56752332559c31dce5671e772959deee4c56708392159c5af419ad7cb38400972ce10e26cb38f68932ce15a274b38478952ce3f6664b38439912ce3da678b38be9962ce3e6668b385e9922ce7f560880b859c2ab4a1674f333059c7eb4816715ff3f99c203cbe670a053799c337498194f33ad999dcce141e5733a6c499cceed264733a5f69eccefbea0b3ead99cb0ecd6674bed2599c5954e667600d3ada54cce1af6633394bd82ff2866716bd04bb5f4ce3e6e5232ae99c20e4da6716bd0f87534ce155a75338f99954ce196665338f69914ce2fa6793384c5964ce119669338645924ce13aa7133961d944ce2caa6133868a8c2aa82670a633f19c788cbc671e0d3719d68cc9c671f3724495d8cea4661fe2ab19c2494cc6716cd2319dd34cf4671e252549568ce2d5a6a338531928cec4667233841b93972a4671f7d2049588ce124a423385319f0cec9a65c338f7c9b0ce2f4a4c338b829d0ce3e0a54338551990cebfa644338ff19e0ce110e5833a8499a0ce1b564833863b9c0ce1a6e50338fab980ce3bf64033861c9ff4ecb260bfcafe9c318cdfa7089327e9dd34cefa741d32be9c203ccfa716f723e9c35dcf7a71ef72de9c28d4d7a709d125e9d1a4ce7a7091529e9c5d24c7a71fb121e9c20e4fba71f252ee9c7accdba709b326e9c2ecceba71ed32ae9c374ccba7083322e9c5cacf3a70d732ce9c282cd3a70a8b24e9c2b8ce3a71f9528e9c5a0cc3a717e534295074e18727ed3ab6997b4e127e6ed3856f93b4eebea76d385ae92fb2ada77f853369c2f7c8da70c4f3d69c5d24b5a762513569c7acc95a70bb33969c7b4ca5a708333169c5b4c85a708cb3e69c33ccb9a74d893669c27a499a76b890af45d34e2efa54d38b669284ac9a709252269c2ab4f1a70c632c69c298cd1a717ff2469dd94ce1a708032869c300cc1a70a672069c31dcfea70dad2fa9c7eb4dea7096327a9c24fceea750932ba9c5d24cea71fe323a9de54cf6a716d52da9c5df4d6a716cd25a9d2a4ce6a71e8929a9c7894c6a74a1321a9c7b0cfaa70bcf2ea9c34c4daa7453926a9c7acceaa71ed32aa9c792ccaa71f4b22a9c7d343ce9795385ef9654e146a6953b8a99254e18726134b8a9c2ffca2a716bd30a9c7a3c82a708393f29d6ca4bca70add3729c272c9ca72caf06e55d94e2d5a565385319994edb26465385fe9e94e3bf65a538bfd9a94e3ff64a5386d59c94e10d6525386359894e13d6425385ed9f14e12765c5386bd9b14e110e4c5386b59d14e113654538f3d9914e3fc64453b8299e14ebd262820ac29c58943bb168538ff29214e1a521eb8b829c5ab4a0a740533029c34dc504140538b569fe4ef7262820afc9c3004df270c7127c9c5b84ef2709e12bc9c2604cf27092723c9c36542fa97b93860096e4e2c8e6b9385c092e4e4fd67393b76e94e4e1b2a6393bb4990e4e3c6e7d938b669764e58da1f2cb6c9d3a4c9b270d373ac9d7a4cab276e9332c9dda4c7f0145938f599e64e176659938f699a64e106649938b699c64e1196519386799864e9b1241938af49fa4ea3e209e8af49c30e4dd275c3d0fab53a4ee1260a62bb49d5964ad2763f53349d362497d946938b7b9ea4e1aee5a938ba49aa4e3ff25f84a549c5ab4e5273b3d141054a4e18026293863890a4e14c67c9385209724e2c826c9385f89324e3bce7493840b9524e152e64938f2b9124e1b0278938f789624e2c2e6893b7899224e8126709396739424e2d5a6093b7ce82a1a812716ad3f89cefe417f95f138f1882202de2709252789c298cee270b1d2b89c2df4ce270bfd2389c77ecf6270dab2d89c221cd627)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4feb85699dfae166a41eaabf5c2ab4cfd71f2323f5c58acf7d71e2b2df5c34acd7d71ed325f5c374ce7d7083329f5c232cc7d7164b21f5c33ccfbd7096d2ef5c7ad4dbd7081d0af4537ae100275eba2f5957ae110265eb8fa0826d28bd708013cf5c2ab4b3d70cc134f5c20747db549eb85569c7ae2da651eb8465987aeec56096ca0f5c2ab4fdd717492f75d41acddd708832775c2a0cedd7426b2b75c25b4cdd72f3b2375d73acf5d708692d75c27a4d5d717732575c33cce5d71ed32975c20ccc5d735732175c2eccf9d71ed10fd8573ae10026cebb0b5933ae3da674eb8559953ae3c9664ebb6b5913aebed678eb84f4963ae2bd268eb8634923ae580270eb8f98943ae3da260eb8660903ae2f627f6ba27a826d2bed7080137b5c33cc9ed70af33bb5c20ccaed70a3333b5c2ecc8ed7168b3db5c5ec4b6d71fb135b5c7cc496d716b539b5c3484a6d70c55054f58dae2ef6436b92c09f5ae10d65d6b8ef59bb72dad70aad26b5c790cead71e752ab5c24c4cad70a7522b5cb004f2d70a9d2cb5c7b44d2d709e924b5c7ec4e2d70cf328b5c20cc1765616b8400905ae155a7e6b8f59979ae2ee66e6b8bd8939ae3f62766b84f4959ae3da2666b864e919ae153a7a6b8634969ae11026a6b84e9929ae1ba6726b8b59949ae1296626b853a87cc284d708013e35c232cb8d716cb3635c7b4c98d70a333a35c7acca8d717733235c30cc88d717b13c35c7ec4b0d71ed13435c220490d709213835cf19c13d1506b8fff981aed756406b8fae9feae5e765fab866e9beae11964fab8f699deae3d6657ab858599eae149647ab8fd89eeae3d6a5bab8f6883052d75746ab25d5c2b3ce7577dab29d5c250cc757086921d5d6acca8557daba315976aea8566dabbcd5936ae3da675ab8f59956ae2ee665ab8bd8916ae3cf209e8bcd5c2ab4b35716d334d5c232c9357096d38d5dd8aca3571f7330d5c33cc83570dd33f55c20ccbd57164b3755c2ecc9d570db53b55c5ec4ad571ed13355c78c4580146ab863c9eaaed1565aaba0559aaae2bd24aab8bb99caae3ee652ab867998aae3da642ab86e99f2ae10665cab86159b2ae2c964cab85d99d2ae1a5654ab86da992ae2f6244abaa159e2ae3da258aba8268330ad1570b1d2455c2494e15716392855cee7cc15763cb3109502ae155a7f2bb69597cae96566f2b84b693cae103a772b8f5a95cae1496672b8b2591cae3da67b2b86e996cae18566b2b8f15974aa965708cb3995c332ca6571ed33195c374c8657162b3e95c28acba570cc32a155b4ae155a4d2bac959d4ae12da552b8465994aec09a452b8f699e4ae3da22c0cac95c2ab4d257081d2495c78a4e2571eb52895c292cc257164b2095c7b4cfc570dd32f15cb004dc5709b32715c24c42f61762bb61582002ac570aad3315c27b4ac19462b84009e8ae155a5a2b8b159a8ae1a564a2b8f699c8ae1066522b8b69988ae1196422b86799f0ae12da5c2b979d9b0ae13d24c2b8af49d0ae3f526ef0aa15c348cc8570b232215cecec5e75782bb128960ae3d66682b8bd9920aeb2ea702b8f69940ae1466602b8465900ae2e567fcb859597f2e5e766fcb91ed94ef29f9709253be5c7814944157cb863599f2e13b61f64a3e5c2ab4f79717232de5c27b41a456bcb8b5e8343a97970a6339e5d424ca7970cbd3b1958f2e2d5a43cb865e9f72ea5265dcbbd059b72e11da4dcb86769d72e163a55cb86b69972edd1645cba9c59e72ea39659cb86139612ad397092524e5c24142df171cb8b24820b2a3970c7130e5c249483970a633f65d4b2cbd971ec73765ccadc9d971dfb3b65c7fecad970dab3365c31ac8d9709eb3d65c221cb5971e7b3565c7f8c9597660d3965c294cd71552cb853198b2ea49642cb841c9f32e18725ccb86529b32e656e4ccb8efd9d32e2ff654cb8ffd9932e1b5644cb84359e32e18d658cb84f59a32e1b3648cb84439c32e1b7650cb8b839832e13b640cb8f3d9fd2e3fc65f4b84be9bd2eee964f4bb2a59cd2aee9709252ba5de52cce971f0523a5c2b0cf6977a132da5c9e1cd69743dd25a5c2e94ae99734b849294d2e128e634b850790d2e13ee7d4bb77e9752ecf166d4b85619352e2c4a754bb4259552e84ea1f64b2a5c788c8a97614b3ca5c3004b2970c7134a5d5e2c929716e138a5c7b84a2970d690aec5852e14c6414b84a39f92e656e5e4b85be9b92e3bf64e4b8bfd9d92e3ff6564b86d59992e10d6464b86359e92e13d65a4b84439a92e1b764a4b8f3d9c92eaf161fe2a925d612cc49708a72125c299cf89753cd04935712e9a660850b625c2004989708713a25df2cca8971ed13225c262488970c313c25d08c41101584ba5c597e2ad09709252425c5e94e0971f052825c5c14bfa5604b84929012e87ba7f8b85d29ead2bf17406305315be2e17c24f8b8f6882b02ef1753bd0b9155e2e1a1a678b863891e2e124a7b8baf9a96e2e199a6b8b8f128e7529717092539c5c5894b025538b863898e2e124a438b85319f62ebb9a5d8b86be9b62e17fa4d8b8efd9d62e2ff6558b8ffd9962e1b56458b84359e62e18d6598b84f59a62e110e498b86dd9c62e3cf6518b8ff19862e2d9a418b989c9fa2e14125e8b8f129bcd2dd1708012745c31c4ed1709252b45c2ab4cd1716ad2345c298cf5170ce52d45c2b94d51716e52545c7b94e51717c72945c20bcc51716ef2145c7804f9170d6f2e45dbc2cd9170d7d2645c2ff4e9171dfb2a45c7fecc9170dab2245c31acf11709eb2c45c366cd11708872445c79ece1171fe32845c5b34c11731392045c2824fe171e252f85d6254e9a56f0b843893c2e3ffe770b847795c2e146a670b8fca91c2e3e167b0b844596c2e19166b0b8f6992c2e1ba6730b8be994c2e3f66630b84c590c2e3f967d0b85999742e2c966d0b86599342e57ce750bbd069542e124a650b85319142e17fe790b8fec9642e1872690b8fbb9242e656e710b85be9442e1ad2610b8efd9042e60b27e0b86d59782e110e6e0b8ff19382e1126760b8b129582e14fa660b85ec9182e3c22) (ReplayFast.packedGroup 6 0x41fb8bff9fbeed4465efb8afa9bbeed9f64efb84be9dbee1afa56fb8bce99bee3fc646fb84ef9ebee190e5afb85439abeec7ea4afb8bd59cbee10d652fb851f98bee2d7642fb843d9f3ee11765cfb8fe6929ead9f70a63267dc2ff4e9f71dfb2a7dc36acc9f70cfb227dc221cf1f75cc90b2e563ee180268fbbbbd923ee163270fbb9bd943ee128260fbbf7a903ee18e27f7b86be97dee17fa6f7b96bc93deed6f62f44bbbdc31c4aef716ad33bdc7e748ef70c5d3dbdc2ff4b6f74a1335bdc77ec96f708493abd5cdee5b860c00a9bdc298cc6f716db21bdc276cfaf70dab2ebdc31acdaf7088726bdc7fec4c35757b92ff82822aaf70a6332bdc5ffc8af71f693cbdc2c64b2f77bb934bdc277c92f70d7d38bdc2ff4a2f72d7930bdcbd1482f71dfb3f3dc294c6f655e7b8bff9b9ee3ed24e7b858c9d9eef772567b84ef999ee1afa2f44a33dc3004f4f71f692d3dc5974d4f70aa1058c529ee3e6a09f4b93dcbd14a4f7236d058c589ee11420940a13dc203497d97c7b8f69971ee10666c7b8b95931ee1a567f60ba3dc3004a8f70d95323dc2a8488f70ba1058c5e1eee0f6587b84429a1ee155e487b85d797d6ae0f77fbb283dc29bcc0f717bf203dc33fcbeb57fbbb06d97eee730e6fbb863893eee14c677bbafed95eee130a67bb86c291eee170a7bbb86eb96eee145e6bbb8b1792eee2d5e73bb8b7894eee2be263bb8af190eeeb9767dbbb65d976ee2bea6dbba8dd936ee937675bb8bbb956eeb37665bb9b8d916ee129279bb8b02924eab37716ad34ddcafe42db549bb85029c6ee2e926b5aa8ddc2c74c3774ec520ddc7cbcfd776abb2f5dc35f4dd771777275dc2ff4ed770a052b5dc7feccd770c6b235dc276cf577371b2d5dc2524d6b56abb849292aee3e5e72bb86be94aee17fa62bb95c990aee3ff67cbb8f1695f2ab977083927ad5b2eeb8764cbb84a49d2ee2c0a54bb8b06992eef77244bb8f979e2eeca7658bbba9d9a2ee1afa48bb85fe9c2ee3bf650bb8bfd982ee3ff640bb86d59fcee10d65f3b86359bcee15d64f3b85ad9dcee1136573b8f3d99cee165a473b84669ecee195e5b3bb52d9aceec6764b3b85a79ccee1a86533ba4ac914e2c6770c01219dc5da4fa771f792e9dc2c64da7708a10558534ee19d209d8ba9dd24ecaa776b5b0bbb594ee2c5a453bb5ad9e4ee2eee593b95c99a4ee1afa493bb31d9c4ee171e513b8541984ee655e413b8f599f8ee2f665e3b8f699b8ee14664e3b84659d8ee2e56563b8595903cacc771f3d231dc5ab4f4770aed2d1dc35ecd4770dab251dc23ace4771e5b291dc201cc4771783211dc988cf8770ca905dc570ee124a6c3b8b56930ee3eca743b8b6d950ee13b6643b86d5910ee18d6783b86bd960ee3ff6683b85fe920ee3e7a703b8576940ee163a603b86be900ee101a7fdba76287cbabfb75f5b37edc57bc9fb757db3bedc20e4470d57db863899f6e14c647db8b069ef6ec1565bdb8f869af6e3d1a4bdb84c69cf6e171a53db845b98f6e3dde43dbbddc9f76e3dbe5ddb8b5e9876adbb7088126edc30c411e175db866e9576e452e65db98cb9176e2fa679db86599676e3be669db8bf99276e1a1671db84559476e47b67cdab0edc249483b716ad3f6dc23f4bdb70bfd376dc77ec9db71ffb3b6dc36acadb70c6b336dc2a6c8db70d9b3d6dc24ecb5b71e7b356dc326495b70bd5396dc7cb4a5b727f9316dc219485b70a5d04ec5f36e10e25cdb86319b36e796e4cdb8b919d36e3e4654db9c1d9936e1a4a44db86e29e36e178a58db84789a36e51a648db85719c36e2fc250db84ac9d1c2c1b7169f206dc367cfeb7092f2fadd82acdeb715f5310953d6e2d7a1e0ebbadc298caeb70bfd33adc32f48eb71f7d3dadc2df4b6b750930ff15ad6e10024b5b84389cd6eb056535b8fd898d6e2f62435b8fa89f56e3da25d5b85689b56e13a24d5b84189d56e171e555bbb2d9956e2f56455b8bad9e56e2d7a595b8f079a56e452e495b913b9c56e11e2515b979d9856e1462415b86189f96e169e5e5b84409b96e19f24e5b84218b8aaecb716ad2b2dc256cccb70c07232dc36e4f4b717b92d2dc34742f056a5bb62d9296ec4b6725b85179496e3dde6efcb12dd716c84b76efd3e2dde0ac195d5c5bbc15830fad8b71777262dc57dcddf9745b84929516e3eca645b8fc29de7288b70b65377e5e16e124a585b8b1c9884ad0b70be106cc5216e10e2705b85569416e18c6605b8bff9016e3ffe7f9bb44d97e6eab366f9b844193e6e2e06779b84b695e6e1196679b856591e6e3da67b9b8be996e6e12166b9b85a592e6e2c56739b843994e6e1156639b8fc690e6e57ce7d9b91ed9766e15c66d9b8b849366e2e46759b8f4983692ab37499b32cdc33cc8b3740a13ccdc20ccb337095334cdc34ac3e45499b84009c66e13d2519b8af49866eb536419b8f699fa6e2da65e9b8fd99ba6e16e64e9b84659da6e93d6569b95f399a6ea3e2469b8b349ea6e124217b0ad4dc2004d5370871254dc5ffce5371fff294dc7cccc5370b4b214dc58acf9371f232e4dc2694d93723db264dc354ce93708ab2a4dc7e34c93717d3224dc2c24f1372dab2c4dc58841721689b85569226ef636709babf59426e47b6609b84a99026e2e567f1b845597c6e81426f1b8f6993c6e2fa6771b8af495c6e1496671b856591c6ebc121eb4bd8dc2004b6370aad358dc318c96370883398dc2a0ca6371703318dc25b4863708cb3e8dc2b2cba3716cb368dc7b4c9a3717d33a8dc28ccaa371f33328dc25cc8a3717733c8dc242cb2370a4b348dc58ac92370873388dc22aca2370c33308dc27a4823715e93f0dcaf9cbc3723db370dc2b8c9c374deb3b0dc5c8cac371e93330dc28048c3716213d0dc3694b4370b29350dc7a6417214a1b84389c86e124a521b86319886e17fe421b8bff9f06e3ffe5c1b8f869b06e111a4c1b86469d06e151a541b8b939906e3e6e441b8b579e06e13de581b8b9f9a06e117e481b865f9c06e3d7e501b86df9806e177e401b85389ffae12e25feb85b19bfae2cbe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40a13073c7b4c81cf0a333fb3c5a4cbecf1e9337b3c5b4c9ecf08cb3bb3c5a2caecf0da533b3c25b48ecf16453db3c2fb4b6cf17ed35b3c23c496cf0d9939b3da16ca6cf0c5531b3c595486cf0d913eb3c2204bacf0d210fc45b59e10024d6785569d59e1852556784149959e12da456784659e59e2d9659678f699a59e146649678bb99c59e3e16516786199859e13d2416784409f99e16425e67862a9b99e116a4e67855a9a26aeccf17ff3a125599e155a666784399199e7bce7a67b2799699e2fa66a678ff68ef9a94cf0b7d3933c5ffca4cf1e9f3133c5af484cf0c8f3e33dee9cb8cf09253633dbe9c98cf16392a335d19ec8ce0880aa33d029ca24d646786319119e17fe786785d49619e40d6686786889219e1b8a706785c89419e11b2606785ac9019e2d327fa7863e97e9e19260da4b7d3c24949f4f17ff3bd3d669caf4f0b7f33d3c234c8f4f163933e35ee9ecb4e4aa6add3c7d4cd74f17530ff152e9e155a73a78fd994e9e10e663a78f6990e9e2fa67da78bb99769e3e166da785659369e12da75a7a6c49569e9bea15e8b2d3c5ffc8b4f59a73cd3dea9c16fd59a786319a69e2ffe49a7866e9c69effda51a798cb9869eacc241a784ef9fa9e2fa65ea7854a9ba9e11564ea7851f9da9e47b656a78b9199a9e3e4646a785218a8d2f54f09252d53c234cd54f1639289352a9e124a72a78b1c9829aa54f1fb13153df29c2f6142a79a73857a2f94f08012e53c21c4d94f0aad2653c7b44e94f0ad12a53c89dcc94f08f12253c25b4f14f4d892c53c30c4d14f0c292453cfe3c2bd170a7baed9429e402e2be6b053d371c814f09253f93c298cbe4f17ff3793c794c9e4f08d33b93c3194ae4f1f533393c5d4c8e4f0b7f3d93c7f8cb64f0cdd3593c321c964f16873993c5eaca64f0c6b3193c2e6c864f0afb3e93c7a6cba4f16bd3693c323c9a4f0c993a93d5984aa4f17233293c210c8a4f165d3c93d34ecb24f0da93493c7b3c924f2f4b3893d571c814151278bff9849e9b8e4127b1e39f89ecf8e5e2785bf9b89e16fa4e2785fe9d89e3bf6562786d59989e1536462786cd9e89e110e5a27bddc9a89e13be4a27865e9c89e14c652278ff19889e112642278b5e9f09e18c65c278bff9b09e191e4c27864c9d09e402e542798cb9909e57ce44278be99e09e1a16582784559a09e47b6482785719c09e3c8a502786d29809e158a4027bbe39ff1e147e5fc78bfa9bf1ee6764fc7a69d87b3aef8f0dcd2be3c5f0c942567c7849291f1e2ffe7bc7b6e396f1e2e0a6bc7868292f1e2c9e73c78f6794f1e2e9271c6b1e3c5ffc878f1ef93ee3c2814bb8f0b7f36e3c32f4d4454dc78afa9d71e197a51c6aae3c254ccb8f16430b915171e124a79c78fc29671e14ca69c78f329b40a938f4d8904f45c71ea98e32aea8e3c5ffcc38f0c0520e3d3b1cfd8f0d7d2f63c277cdd8f605d3a1253b1e14c676c785fe95b1e3bf666c78bfd91b1e1b567ac7843596b1e19f66ac7844392b1e1b7672c78ff194b1e112662c7a3a39c31a858f1fb13e63c5ec4b98f0cd13663c5b44998f0a313a63c78c46d0154c78f599931e176644c78f699e31e106658c784659a31e19e648c7a6c4927aae18f17ff2863c2dfcc18f0b0d2063deee4fe8f0cdd2fa3d0284de8f17c327a3c277cee8f2f4b2ba3c2a54ce8f0da90b2e51d1e2ffe7b47856196d1ec1426b47a50992d1ea68e7347bafa8277aa68f0dcd048658d1e2cc21e46a1a3c598417ed7d4786389751e124a6d4785319351eddfa75478ff19551ee5961f64b2a3c57d48a8f1e0d3ca3d8944195d5947b83d825bad28f1dfb24a3c36ace28f0d9b1b485451edc8e614786b49051e16fa7e47982c8da42bc8f1e6104975b91e18e24e4785319d91e2ffe5647b5439991e3e1a46478f469e91e131a5a4786c69a91e171a4a478f939c91e192e52478b9b9891e155e42478f779f11e3e7e5c47855f9b11e2f7e4c478ef89d11e111e5447841c9911e6ff24447ac2385a7af08f707b063f5611e2d5a6847b1c39211e10d670478f759411e113660478f5d9011eab0e7f878bb497e1e3f3a6f87862e93e1e14ba77878fb495e1e1962678796bc91e1e4af27b8785ea96e1e13ea6b87859692e1e3dbe7387861f94e1e2bea63f4b1c3c59ec870f17fb3ec3c2cb4bb0f0bfd36c3c57d49b0f0d7d3ac3dea1c3dbd558786009961e13224587858c9e61ee6f65987b0c39a61e1282498786b09c61e1356518786d5825aac30f0c0120c3c2a84fd0f1f212f43c2df4dd0f2d792743c95e4ed0f08352b43c2cb4cd0f1edf2343c57d4f50f7bb92d43d05b418fd6a87860092a1e124a72878bff94a1ee61a6287a78190a1e69b67c87a9bd9721ed80e6c8784329321e1ad27487848c9521e16326487b9bd9121e2f9278878bd09621e1282688785509221ec60e7087af839421e9e0e6087844b9021e2e7e7f07845f97d6abe0f17ff3783dc41c196d4f078bff9dc1ef60e5707850b99c1e3d3e470784cf97d6af60f17ff2d83d2c1cd60f71070f4b52c1e2ffe7307ac8394c1ee20e1eaeb183c2004860f08713e83c7d84ba0f0ce13683c351c9a0f17493a83c20e4aa0f289b3283c36648a0f08b33c83c374c2be559078bff9a41ee20e49078ef79441ae20f43dd195b5441e124a61078bff9041e14fe7e0784bf9781e191e6e07841c9381e2e927607aabd9581ecff6660785bf9181e3d127a0784129681ed4466a07b67d9281e3d9e72078afa9481e1afa62078efc9081e13be7c0791579701ef9661fb0b603c2494980f17ff3a03c7d94a80f6efd3203c29fc880f097f3c03c2a9cb00f1e973403c32dc900f1eaf3803c77bca00f173f3003c323c800f1e9f3ffdc20e4bff71e6137fdc31c49ff758fb3bfdc33c4aff70d6933fdc30048ff70a633dfdc5ffcb7f7099135fdc2c6497f7737b39fdc3584a7f70aa131fdc228487f751fb3efdc2dfcbbf77bb936fdc277c9bf70d7d3afdc2ff4abf72d7932fdc77ec8bf75e7b3cfdc36acb3f70cfb34fdc221c93f7165d38fdc5e4c3fc551fb8b56987ee14c6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93524bbc23f4e2ef0bfd28bbc77ecc2ef0dab20bbc35ecfcef1f3d2f3bc5ab4dcef51d70576539de84f6096cbb3bc277cacef1e613ddc599de2ffe4c24a33bc2494f4ef08d32d3bd64e4a4ed6a778400929de14c27277843082202a4ef17ff313bd8cdc84ef1e5d3e3bc7b74b8ef72c1363bc7f7498ef1e9f3a3bc2deca8ef177b323bc23ec88ef1df73c3bc5eacb0ef086b343bc59ac90ef0c39383bc2c6ca0ef0b9b303bc361c80ef169b3fdbc2a1cbf6f0a6b37dbc5d249f6f7cb73bdbc9a3caf6f6ab733dbc5ffc8f6f0c053ddbd92dcb76f09df35dbc2004976f0c0139dbc2494a76f0a6331dbc5ffc876f1fc53edbc23f4bb6f6f3736dbc78449b6f0a913adbc5af4ab6f0cbd32dbca7a48b6f09413cdbc323cb36f1fe334dbc36a4936f0d4138dbc7b0ca36f09e930dbc594c836f17733f5bc23ccbd6f0dcd375bc7b4c9d6f17d33b5bc28fcad6f16d3335bc78cc8d6f28d33d5bc5c54b56f251b04405aade180a4ab78bff9cadec96e52b784ef98ade126a42b786069be5af96f17ff2e5bc7b3cd96f15f9265bc9a3ce96f64b72a5bd82dc13bd64b78bff912de146a78b7ab2c962de889268b78be9922de196670b78439942de5fee7424b05bc23f4816f6f373f9bc2a44be6f0ae914f45bcde124a4f3785319dcde11fa57378b5e99cde197a4737864c9ecdeb0a61fe2ad9bc2004d66f0a55259bc5954e66f1e21299bc5d0411016337849290cde2ffe7d37a36b974de3df26d378652934de154a7537b0eb954de1a7265378f4f914dee3ae7937861a964de126a693784ef924deacb27137adb4944de3e7a6137a4eb904de155a7e378b56978de2ffe6e378ffc938de2c9e7637abeb958de15da6637858e918de1b867a378bb4968de12da6a378400928de155a72378bff948de2d7a623784fe908de191e7c37bcab970de99926c378be9930de2c667437b81b950de2bea6437a76b910dec6ae783785ca960de3bda6837858a920dedf160880b81bc3004a06f7329301bd5324806f0d073febdcdecbfaf0dab37ebc26ac9faf0cfb3bebd19ec128157d786bd99f5e16f647d78bbd9ef5e11f65bd786d59af5e2f564bd784359cf5e2cd653d78b8d98f5e173643d78b4d9f75e14d65dd7994d9b75e18024dd784929d75e3f8a55d78f349975e123245d7b9bd9e75e2e5259d784a09a75e19325b04a4ebc77e43d9d71d7a5e59475e163a5b56b0ebc5ffc83af0c050efb5fb5e124a5ed7a2e387d92ddaf1e150b7a53b5e100276d7852a95b5e2caa66d7858a930a28daf17ff3d6bc5d24b5af1e9f356bc5ffc95af4c25396bc5ffca5af7f57316bc77dc85af70d73e6bc9a3cb9af7557366bd424cf1ad4cd785d99d35ea98e54d784199935e16ba44d784349d142f1af17ff2c6bd295cd1af435704ef5235e13061fe2b86bc2c74a1af268f306bc5ffc81af641528935fd5e124a5f578bff9bd5e1a724f578f829dd5ebaae5757beab99d5e86ae475784ef9ed5ed6ae5b57a2e392d5ad6af5093252b52d5e1a7a73578b5e94d5e197a6a86b1abd36d415594357851a9155afaaf17ff3aab5755e2ffe6d57858e9355ec2ae7557861a9555e126a655784ef9155e455e5156bcabc5b4cb2af0bd334abc7b4c92af17d338abc7cccdfc9515786069695ac2af16ad20abc5ffcfcaf50932f2bd295cdcaf09df272bc28d4ecaf22af2b2bc7cf4ccaf0aed232bd515cf4af15f52d2bc7ec4d4af6c4b0bd85295e2d5a72579dfc9d15aa4af3fab312bc2c4484af1f333e2bc7b4cb8af1e8b362bc262c98af5dfd06ea5d15e56b60a62aa2bc32f4dc4564578468823c288af098904785e15e2da21fb0ac2bc2494d0af16ad242bc58e4e0af4bcb282bd824cff2d60578bff9015edf2e1e9ebfcbc2494bf2f5ba705315be5e2ffe4f97a1cb9d092ef2f08012bcbc7ecccf2f087323cbd2e9cf72f1ed32dcbc5f4cd72f177325cbc2b2ce72f4d8929cbcb6acc72f0b2104f450e5e155a7d978bff9765ecd2e6d97a84b9365e8b2e759786149565e12da6597ab2c97a5a8b2f41973ccbcaf9cb32f1fb334cbc21cc932f1ed338cbc5f4ca32f177330cbc2b2c8c2541978bff9fa5edd2e5e97847e8277add2f5659274bc28d4ed2f4d892b4bdff9492e16697849291a5e155a7a978b5696a5e14c66a978bff92a5e3ca67297846994a5e3ea662978ba990a5e16fe7c978ff19725e19ba6c9785439325eacc2749784359525e3e4664978bbd9125edace789785769625e2bd268978b769225e2ee670979e1d825b2a12f0925304bc2ab4812f17ff3f8bd6f9cbe2f0b7f378bd545c9e2f0c293b8bc25b4ae2f08cb338bc7b4c8e2f17733d8bc58e4b62f4093358bc7974962f72c1398bc27a4a62f0b7b318bc5dec862f0da93e8bc5eacba2f086b368bc2e6c9a2f169b3a8bc2a1c53d1551784929945edc2e45178af49e45e3dd259178f2e9a45e1b5249178b1c9c45e17fa5117a8499845e3bf6411786d59f85e15365e1786cd8a7a2dc2f0801270bc2ab4ec2f16ad2b0bc318ccc2f0a63230bc5dccf42f1f732d0bc23ccd42f1ed3250bc374ce42f17d3290bc5b4cc42f1fb3210bc5bccf82f0bf32e0bc232cd82f1fcb260bc5cace82f15f32a0bc32ccc82f0d0b220bcaf9cf02f096d2c0bcbfdcd02f16ed240bc2bb4e02f177b280bc21acc02f0a87200bc34f4ffcf0cbd2ff3c7f8cdfcf089327f3c2b8cefcf1e452bf3c2664cfcf179923f3c2264f7cf0be13a3356f9e124a6be7855692f9e2d5a73e78f1194f9e19ba63e798cb90f9eacc27de78be99779e11566de78b1c9379e47b675e78f919579edace65e78af49179e2ee679e78f699679e119669e784b69279e2dda71e785769479e473e5332b0f3c200483cf08713f73c2ab4bdcf0c633773c5ffc9dcf0b1d3b73d299cadcf1e5d3373c7b748dcf0b7f3d73c7a7cb5cf56673573caf9c95cf76673973cc65ca5cf56613173dc29c85cf17d33e73c79ccb9cf1ef33673c77cc99cf0d0b3a73c22aca9cf08993273c8f6c89cf17233c73c7c8cb1cf6d673473c57a491cf17733873c2bcca1cf) (ReplayFast.packedGroup 6 0x17b13237ccabc88df62513c37c7b44b0df08313437c593c90df0a3f3837c32a4a0df09413037c308480df16953e275febe2fd275aeafd7c2494df5f17ff27d7c2414ef5f0b052bd7c7b3ccf5f164f23d7d0b1cf75f1eb32dd7c5eccd75f1ed325d7c28cce75f08cb29d7c5cacc75f0b2b21d7cb0ec8ded7daf8fbe976be2ca66daf8b5e936be179a31cebad7c5ffcab5f572f32d7c277c8b5f0a0d3cd7c5ffcb35f49af34d7d59dc3d3d49af8bff9c6be187251af8b52986be3d4a41af8efb9fabe2ffe5eafb6579babed5ee4eafb4279dabe8f9e56af8f2e99abe460246afb6279eabe1af65aaf8fd89aabe2f624aaf86d59cabe15a252af8f6898abe2e3642afa6639f2be3c325caf8f3487b3ad95f09252657c2ab4e95f17ff2a57c2c14c95f09052257c593cf15f1ecf2c57c2a0cd15f42c72457c7acce15f17b32857db13cc15f1ed32057c28ccfe5f1f8b2f97c232cde5f0b2b2797c348cee5f550f109155cbe2ffe672f849a91cbefa5e7b2f850696cbe984a6b2fbb4792cbe3cba732fb19794cbe2e92528eb197c5ffc865f6d2f0efb5f4bed5ee5d2f8f2e904bada5f08012697c2ab4ea5f17ff2a97d60bcca5f61e72297c27a4f25f15e92c97d815cd25f0c692497c3274e25f2e2b2897c2204c25f08293a12504be2ffe7e2f8ba4978be141a6e2fb627938be3f62762f8bd8958be15a2662f8f68918be998e7a2f8f67968beb05e6a2f8bff928bec45e722f861c948beff9e1df6b117c2004845f0aad3e17c5ffcb85f7fcf3617c77dc985f61e73a17d815ca85f09e93217c31a4885f0c9d3c17cb8ac1101582f8bb99a0be19e6482f8f699c0be1066502f8465980be2e56402f86959563aff9f684f2fe7c8c04df9f47cf27e7c35ecef9f0dab2be7c5c6ccf9f1e690f0c51f3e2ffe7bcf8f4f96f3e2c1a6bcfb1e792f3e9b9e73cf841894f3ed89e17b0b1e7c7974879f48cf357b5f73e10e25dcfb0269b73e2c626456a6e7c3004eb9f5f4f2ae7c2504cb9f0d4122e7c2704f39f48cf2ce7dabdcd39f230124e7c2f74e39f0a1928e7c35ecc39f0b7b20e7c5decfd9f0dab2f67c5eacdd9f086b2767c796ced9f08072b67c5d6ccd9f0a872367c2494f59f0a632d67c5ffcd59f6c4f2567c7ec4e59f32af2967c5ec4c59f62512167c2b44f99f164f2e67c28fcd99f4cc72667c7b3ce99f68cf2a67c21e4c99f0ba52267c2d14f19f69cb2c67c208c3fc568cf865e85e0a919f17ff3867dfe5ca19f0a873067c21ac819f177b3fa7c8c048b1d5f4f86009bd3e124a4f4f8b569dd3e2ffe574f861099d3e1942474f8f909ed3e15425b4fb8a79ad3e18ca4b4fbfcb9cd3e110e534f864398d3e150e434f86d59f53e2f565d4f84359b53e2e364d4f85cd9d53e2ef6554f91809953eed1e454f848c9e53e1072594f86479a53e17b2494f84548d7eae29f080128a7c5ffcc29f6af720a7c8c04fc9f0d7b2f27c2decdc9f1f7b2727c36acec9f17ab2b27c31accc9f09bb2327c5aecf49f0cbb2d27c5c34d49f1f352527db13ce49f1fb12927d8944c49f1ed12127c28fcf89f08812e27d396c2de96c4f8f599313e2f66744f8f699513e1466644f84659113e2e56784f85959563ab09f1f5137c75a13e3f56484f85359c13e10d6504f8b359813e150e404f847d9fe3e46025f8fbfcb9abdadf1f17ff27c7d2e3c3d3d778f844395e3e150e678f86d591e3e10d67b8f8b8d96e3e2ef66b8f91809bc12971f160d39c7c7ec4a71f1eb331c7c5ecc871f1ed33ec7c28ccbb1f08cb36c7c5cac9b1f0b2b3ac7cb0ecab1f23db3bc55963e2c0a798ea2c7d3094ed1d798f8bff9663e3d3e698fb53b9263e2da6718f85e99463e1866618f8f699063e2fa67e8f851997a3e2c566e8f845593a3e2d967cf6bb47d77dcad1f59393347c5d248d1f17ff3d47da43cb51f62f73547d023c951f0a0d3947d8fdca51f09253147c318c851f17ff3e47c2c14b91f09053647c593c991f1ecf3a47dd7dca91f42c73247c5c94891f09c53c47c7accb11f17b33447c7b4c911f0a333847c5caca11f0b2b3047d122415c5408f84929fc3e155a5f0f8bff9bc3e141a4f0fb1fb9dc3e160a570f848299c3e2c9e470f8f679ec3e858e5b0f8f599ac3e2f664b0f8f699cc3e1466530f8fc598c3e1196430f8b959f43e16565d0f91ed9b43eaa1e4d0f84b69d43e3e3a2a6aaa87c2ab4ca1f47cb2287c57b4f21f0d432c87c5cd499e9690f84929243ed5ee710f8f299443e18ca610fbfcb9043e190e7e0f85439783e2d0e6e0f8bd59383e10d6760f86359583e1736660f8bbd9183e3d367a0fbe079683e9bca6a0f8bff9283e19ba720f961d9483e3bee620fab2c9083e8fee09debe07c2ab4b81f17ff3607c2834981f400f3a07c30d4a81f09353207c7a7c881f09df3c07d5964b01f5b693407d89c4901f4bed3807c5954a01f1f233007c5fb412d9400f8b569ffde2ffe5ff7a6f29bfdeafee4ff78efb9dfdec3ce2820abfbc5ffccfef767723fbc5ab4f7ef08fd2dfbc5af4d7ef1f3d25fbc3264e7ef0aed29fbc35a413b163f78bff90fde3bee7df7b0f39615abbef092536fbc5d949bef0965357b5d7de18c655f7a163997de3d6645f786d99e7de2f6659f78f699a7de2fa649f785199c7de2e5651f78685987de165641f791ed9fbdeab8e5ef786d29bbde148a0ae2a77bc3004edef0b192b7bdcdeccdef627b0fbc51bde3e467af7b6de85c8ab5ef0c310bd85abde124a4af78b1c9cbdeccee5cf6a97bc5ffca9ed62f7849a90bdeecee1e9ebe7bc2034d7795cf78bff9b3decaee4cf78efb9d3de140a68f6aa7bc24d4c9ef1e9f227bc277cf1ef09612c7bc3374eaed68f78bff923de3d3e70f78bff943de12c260f7866e903de3e7a7f77b3bb97dde2d7a6f77864793ddeffda777784ef95dde126a2266b3bbc5ab48eef17ff3dbbc77ecb6ef0dab35bbc35ec96ef0aed39bbc2c74a6ef512731bbc30d486ef09353ebbc277cbaef565936bbd11249aef4659325b5d5de155a5577ab2c939dacaef17ff22bbc7a7cf2ef56772cbbc277cd2ef)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65bfaf5f916fe13ba79bf85ee966fec37e69bf8576926fe1af671bfb1b5946fe1b567ebeb0dfc311c837f0b67215f5fafeb9be0924af5fd4afcdd7f0a63275fc7cf4ed7f0cbd2b5fc7f8ccd7f0887235fc321cf57f0dab2d5fc5eacd57f16fb255fc34ece57f2aff061e54afe14c662bf8b71972fa857f16e93e5fd64fc94bd5cbfb45f9b2fe3e7a4cbfb19f9d2fe1b5654bf84f5992fe127644bfb76e9e2fe55fe58bfb79f89c9ad17f1f3d245fd8cfce17f773f285fc36acc17f3139205fc24ecfe7f167b2f9fcabfcde7f086b279fc7bec1879773f863895cfe124a673fb19f91cfe1b567b3f84f596cfe17b66b3f849d92cfe1412733f8f1294cfe79b23d4ab19fc2494867f16ad3e9fc5becba7f0c3d369fc33b49a7f2aff3a9fc2cecaa7f2bd5329fc31ac8a7f1e253c9fc2e1ccf01593f84929a4fe1a72493fa06f9c4fe2daa513fbf1f984fe2c5e413f8af795d7afc7f0c712f1fc2494dc7f0a63271fd08fcec7f098d2b1fc5f8ccc7f0ca7231fc5a5cf47f08b72d1fc77c4d47f2345251fc35f4e47f623f291fc3594d1d9623f8f7e9e1ea847f0c013e1fc2494b87f16ad361fd337c987f55df3a1fc7b24a87f09c9321fc2f24887f1f673c1fc375cb07f1681341fc2e04907f0ced381fda37ca07f1ecd301fc2334807f16cd3fefc34dcbfbf174937efc58149fbf733b3befc2b5cafbf090533efdaf7c8fbf0dab3defc2bacb7bf0ab125ef5af7e1322791ea5efc2d6ce7bf160729efc308c15f163df8efd90f7e3ff67ddf86d59777e18d66ddf84f59377e3cf675dfb76e87cb2abbf0c7132efd1b7c8bbf0be73cefc57c4b3bf60df34efc78b493bf08cd38efc32bca3bf6edf30efde1ec83bf371b3f6fc8c04bdbf259f0b6d5bb7e124a4edf8f7c9db7e120a56df85a799b7e2e92733aa36fc2494f5bf63cb2d6fc8c04d5bf0d7b256fc5dece5bf0dab296fc21acc5bf0a87216fc23f4f9bf3a092e6fcae4cd9bf1f4913ac5337e180274df86389537e108264df84049137ec79678df84ee9637e3dfa20d0b46fc300491bf16ad386fc2724a1bf3f81161c5837e11fa2b92a06fd3d7cfebf575f2fafc7b7cdebf77db3ddc53d7e3e5e775fae5d9eee2aebf63cb33afc7974f6bd475f86a287d92f6bf08012dafc21c4d6bf174925afc5814e6bf441f29afdb13cc6bf17b121afc7ec4fabf1ed12eafc2b44dabf088126afc3484eabf0c312aafc23c4cabf1fb322afd93ccf2bf1ed32cafc5ad4d2bf1f0b062a5257e16060ae2b8afc33dca2bf092530afc34e482bf23013f2fc5decbcbf086b372fc2a1c9cbf1605230f5d97e2dee565f867b9997e146a465fafad9e97e2fb25a5fadb49a97eacb25b32a52fc5ab4e4bf636b292fd387cc4bf7d9f212fc221cf8bf1e872e2fc36acd8bf166b262fc31ece8bf17eb2a2fdbb74c8bf2c87222fc939cf0bf08ad2c2fc2b34d0bf16bd242fc7cf4e0bf579f282fc2bb4c0bf0b1d202fccadcff3f651f2fcfc8c04df3f5e1f27cfc20e4ef3f59c5067b55e7e124a679f8b5691e7e19da7b9f8fab96e7e3c6e6b9f869b92e7e19ae739f869c94e7e1072639fb10990e7edf0a3780becfc2494bb3f511f36cfd567cb0b54d9f8b569d67ebe6a2820aacfc5ab4cb3f0a6322cfc7974f33f1f3d2ccfc32f4d33f1dfd24cfc7bf4e33f1fe328cfd227cc33f272720cfc21acfd3f0d6b2f4fc226cdd3f7a9f274fd947ced3f751f2b4fc33b4cd3f3781234fc2034923d7a9f8b5696a7e2d9a6a9f927392a7e18f6729f86d594a7e1b36629f84c390a7eb93e7c9f945a82bb2b93f0c01364fc5ab4993f1ec93a4fc2724a93f0dc9324fc5a04893f0b813c4fc7d5cb13f0925344fc26444c51489f86009c27e124a509f8b569827e10ca409fb76e9fc7e13d65f1f8af59bc7e1b564f1f8bd59dc7e18f6571f85cd99c7e1a76471f86c39ec7e863e5b1f8b669ac7e165a4b1f8b299cc7e61b2531f84e498c7e1b9209d8a18fc5ab4fa3f651f2e8fdd47cda3f0ced268fd59dc6f01751f91809547ee23e0cf6b28fc5bdc8a3f1e3711805e47e12d6591f8b8d8a8a2d23f08cd047a5247e97da59c4b88fd59dc2ded511f8bec9847e1072411fb1099f87e2d7a5e1f84bb9b87e19ae2300a70fc77ecec3f7a3d16805587e3e7208f8b30fc2c841101461f85b79ffbaf43f6c4f2d0fd60bcd43f09e9250fd107ce43f54ef290fc2ab4c43f0d49210fcaf9cf83f69f52e0fc82acd83f0873260fc3274e83f17d32a0fd216cc83f084b0b9a5107e2da6781f85e99607e1866681f8f699207e2fa6701f85199407e2c56601f84559007e2d96558ebff7d3fbcbfdf083937f7c5af4161d4fefbdf79dfbe3dfa60daabf7c23d4cfdf0af523f7c368413297bef85069afbab7df0ccd047a5afbe14c64bef8b5e9cfbe3e7a53ef865e98fbe3fc643ef8449977bafbdf62510f7b577bebeb66def8587937bed89e75efb050957be9dde65ef9180917be1af679ef85bd967be2ef669ef86d5927be2f5671ef8435947be137661ef86c3907be3bd67eefb76e97bbe4b026eef8ba49abba9ddf0c633b77c33dcaddf239f3377cc65c8ddf0b1d3d77c5f4cb5df56611f355abbe10024aef86869cbbe3f6252ef8bd898bbe199a42ef8f689f3be2ca65cef84219b3be10464cef97159d3bebe261f4eaa77c2004c9df1fb12277c5ec4f1df1ed12c77c2484110168ef8bff923be14fe70ef84bf943be154e60ef8f4b903be196e7f6f8f5797dbe3bde6f6f85f793dbe2e7e776fa33b95dbe16fe676fb2c791dbe2c0a7b6f850696dbeccee6b6fbb4792dbe3cba736fb2b794dbe3bee636fb69790dbe155a7d6f8bff975be126a6d6fa97b935be3d3e756f84ef955be3d5a4c0cb2b7c5ffc8adf23013cb7c35ecb2df0b7b34b7c7dec92df08fb38b7c7a7ca2df174930b7d59dc82df0dab3f37c5eacbcdf0c6b3737c59ac9cdf528f3b37c277cacdf171b3337c26ec8cdf16bb3d37c32ecb4df0a6b3537d613c94df47cf3937dfebca4df1e193137c200484df0c013e37c5ffcb8df1f353637c5c3498df6c4f3a37c7ec4a8df) (ReplayFast.packedGroup 6 0xf9418492ae50610ead941ff20a650610cae94186b2aa506ddbac9418fa4a25062bd6f1418bd5ac5062dd6d14185cda45062eb6e1418558a8507b482c1418fbca05068a720ad6ff20c24957c830a636f20c939d3c8327277720c31ed5c83086b6720c36ad1c831f5b7b20c366d6c8308876b20c7f8d2c83da417320d14e54c8317b16320c2b5d0c8308317d20c341574831ec3131c76906124a9a41a66bba906adfe0ad6d520c249594830ca34520c268de4831e0d5920c34dda48317494920c3015c48362515120d335d84830ad74120c7f15f88309d95e20c23e5b883179b4e20c21ac3eb5ec418492ab10779020a62e620c2ab518830bfd7a20c77ed68834e1f6a20c36ad28830d7b7220c33ed4883c1816220c7835088317497c20c30157083a7816c20d93fd30830c477420c349d5083289b6420c7ccd10830cb37820c7b4d608317d36820c232d20830db37020c23cd40830c8b6020d271d008345397fc0c36a57f0308c76fc0f3e053f03096d77c0c2c748125af818548857639f0316ad47c0c5bb5ef0317e55bc0c2bb5af030c554bc0c370dcf031e150b2e69e061002c7818438a1e06155afb818b28aee063ca2db8184a8a6e062e2eeb81dd00aae063d66cb8184d9a2e061766f3818f69ace061ba6d3818419a4e063c96e3818465a8e062c96c3818679a0e06938efd81f6c0af60612dadd81ab15a76062fca0bb4f6c0c2ab55b03171566c0c327412e98d81dac0bd6063cc2c580dac0c5d85ab031f874ac0c259dcb03094752c0c7f74c9fdc581c940a160617faf981b2bfae6063bf6d9818bfda66069c3ee98186d5aa60610d6c98184f5a26061af6f18186b5ac6061136d1818b83a4606ddbae18193f5a8607fd02c1818f33a06061aae64feff40c20057d0308716f40c24953d0317ff7740c7c155d031e0d6740f6a051d0388817b40d93fd6d030aa56b40c59452d031e517340c25454d0316716340c5c5d0d0309b17d40c7acd75031ed35d8076a062e929a81df00baa062d5aaa81944db2a063e668a818f69bca061196b281d980b4a06163a2820c940c2495c5030a635140f120585030a0f4140c7d5df90372c15e40c2dedb903177b4e40d8dadd90317ab5640c21ad99030ca34640c361de9030a875a40c32f5a9031fe34a40c5b35c9033b3d5240c78942ca5c4818b56a12063fbaf88184eeae20617bad8818f3ba620615dae881a27faa2061af6c88186d59defb110308017840c21c5610309256840c5ffd21030bfd7040d95fd410364ff6040c77ed010317fb7f80ee8057e034e1f6f80c79453e0309517780c2d9d5e0316716780c355d1e030dab7b80c21ad6e031eb36b80dbbf52e031e0d7380c7c154e030d7b6380c5c1d0e031ed37d80c5c5d76031e4b6d80c7d2d360308cb7580ecc05560317156580c25d5160316757980c2d0c3e99b3018556b4c062d5a930184b6b8c062ddaa3018576b0c06197a604ac180c2495fa031e5d5e80c2ff5ba031dfb4e80c5fedda030dab5680c21ad9a0309ab4680c2a6dea030d9b5a80c35adaa03089b4a80c5c1dca039a015280fd8058a0327eb4280f2405f20364ff5c80c239db2030d574c80c7c15d20317495480c7985f801c9018492a24062ec2f1018f23ac4063cced101a70fa44063e0ae1018f06a84061a4ec1018ba4a04063cc2fe01ef00af806107273feef00ca26d3c030cb37700c5f4d5c030db36700ccabd1c03453961007d8061872b601a6c4b580612c296018465b98063da6a6018f99b18063d668601dd00be806a7fe64fedd00c2005b403757f0438668063df2ea018552aa8063cc2ca018602a28064fd6f201b2bfac807f802d201b27fa48062ec2e2018efca88063ff2c2018463a0806bbae1746fe00c2005780308716e00c2ab538030bff7600c594558031e516600c254518031f877a00c355d68034e1f6a00c7835280317177200c26c548031eb36200c26cd08030bb37c00c7b4d70030dd36c00c20cd30031e4b7400c592d50030bcb6400e8005100308437800c7c7560030ba36800c2b7520030d037000c57b41769a0018556b000617fe800184ba9fffe54365fff8b8a9bffe13da0adca7ffc788cefff48ff2bffc2334cfff16cd23ffd9bfccbfd7bff863196ffe2e466bff8f9192ffe1486495eb9ffc5af41a8d53ff8ba48a26ac7ff1f3321ffc32ccfbff1ed32effc5f4cdbff172b26ffc24acfec175ff8531957fe5f3616fab2ffc298c8bff0cbd3cffc7f8cb3ff088734ffc7a1c93ff0dab38ffc59aca3ff09bb30ffc31ec83ff17eb3f7fdbb74bdff0d0d12735bbfe18c64eff86859dbfe1156396aab7fc7f1413b166ff860091bfe18e27aff853196bfe2ec26aff8b7092bfe13c272ff8fc394bfec9fe62ffae7f90bfe2f567cff86438df82b9ff16ad367fc5f6c99ff0d3b3a7fd7e4ca9ff0d9d0bea593fe9a0660aaa27fc8c04f1ff177b2c7fc21acd1ff0a871d04523fe18e270ff8492943fe14c660ffbcbf903fe17fa7f7f8efd97dfe3ff66f7f86d593dfe18d6777f84f595dfe17b6677f849d91dfe110e7b7f84c396dfe3cf66b7f9aa092dfe6272737f865e94dfe9c3e637fb1ef90dfe14127d7f8ff1975fe3c4a6d7f8b29935fe2eaa3cd8babfc5944aaff1e5105d8595fe11ce457f8f2397d6af2ff09252cbfc5ab4d2ff0a6324bfd3efce2ff095528bfc32f4c2ff507f20bfd91fcfcff7c7f2f3fc36acdcff0c7b273fc7cf4ecff17552b3fc30f4ccff1f2d233fc2674f4ff08652d3fdbb74d4ff15eb253fc5face4ff17ab293fc59acc4ff0d87213fc7a1c70a57c7f8531971fe110e6c7f84c3931fe3fc6747f945a951fe3e7a0c3cb23fc5bec88ff1efb3c3fc36acb0ff086b343fc27ac90ff167b383fdbb74d3e5507fbfdf981fe1b56407fb7df9defaff7f0d7b2fdfc8c04df7f1e6130df53efe3cc27bbebbdfc8c04af7f7ebf31b559efe180247bf842088342f77f0c012ddfc31c4d77f092525dfd56fce77f084129dfc27c4c77f354121dfc8d14fb7f0b3b2edfc31acdb7f0b8726dfdbafceb7f162533c0556fe2d5a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92816b30c203d2cc34fff067b799863eeea661b27fb198689fe8661d44088c03f4c308015d30c2ab5b4c316e94d30ede85d4c30ce55530c2b9594c30dc74530c5f9de4c3082f5930c5bbda4c317ef4930c787dc4c31e015130c340584c30bad4130c21b5f8c3af215e30c5c7db8c30a054e30d93fdd8c30d6f5630c797598c30c554630c7c2de8c3088b5a30c322da8c30a8b4a30c5a2dc8c31ed35230c374d88c317d34230c20cdf0c30a335c30c7ecdb0c30b734c30c2fcdd0c3172b5430c35cd90c30cb34430c342de0c30d2b5830c2bcda0c32be74830c8f6dc0c32f4b5030c57a580c317234030c7c8dff43dfa15fd0c2a0c1651dfa1c7d0a7e862cd2efa19c1dabe861b8acfa186ac8a34b1f4316437bd0c29e4ddfdb7a18438b5e87774297a1c5d0b9e862ee2a7a18fb8b1e863d4e87a18433bee8777820826ddd0c21c5b7430d714dd0c2dc5d7430d9755d0c295d9743bbc1050b62e875b42f3a18f2eace8617fad3a18efda4e863ff6e3a186d5a8e8618d6c3a184f5a0e861536fda186cdaf686110edda18f3da768614c6eda18b5eb56835b43d72166d0ebc851b438f217ad0c5af56b430c0552d075686193295a1865eb968668ce1fe2d2d0c20058b430aad42d0c318df34364ff5cd0fe705b343eaa14cd0eda85d3431ffd54d0c200d93430c0344d0c57fde343179f58d0c7a3da343093f48d0c2c8dc343162b50d0c34ad83431ed340d0c20cdfd4316d35f50c792dbd430cf34f50c57a5dd4309e95750c20a59d4308814750c7c55ed43092104ba6da87e942d6a18f17a5a870542e6a184a4a9a862d5ac6a1f110a1a86173afaa1e510aea86bd7edaa1d860a6a87a182c5c0f550c249555430a636550c233515430cbd7950d7afd654392c16950c36ad254308877150c7f8d454316256150d7cd5c44182a18492bf2861a1abca18457b728613769ca1e960bb2861b56aca186a7b32863f8a8ca1d090b8883e94308015a50c21c5a9430bff4a50c5ffdc9431fff5250eef0589430b0f4250c217df14331975c50c8a5db14317d34c50caf9dd1430cb35450c342d9143178b4450c22ade14316355850c8f6da1430c514850c2145c14317e15050c2f85814308f14050c2445fe430b895f90c2205be430da54f90c5b4dde431e9921536bc86c9fecf21f6209cb031e430c637b90c338d6f81b72198d285ab3ae430aad4b90c318dce430a6d5390c58f58e431e3d4390c7d8df64308e35d90c5eb5b64316634d90c358dd6430c055590c5af59643f321054762c862d7a0a8ef990c2005664309256990f088526431e237190ff885464399216190c5f4d06430bd37e90c23cd7a4315e96e90c27a53a4308297690c36a55a43e9216690c22051a430c2d7a90c24b56a43de216a90c7ea52a430a257290c91654a4309cf6290cdead0a430d9b7c90fe705724308b16c90c36ac7ab59921f7e0821c3d24316ad5490f88859243aa214490d8f7de243775b5890fe705a2430b9d4890d7afdc24324596d10684861536c12186cda048619324d3aff10c7a257c43b6216f10c31c53c430c4d7710c30b55c4317556710c28251c433b3d7b10d7afccdb9b6218b56b5887c4429621d510b9886c7bea62195eab1886eeb68621fce0be886173aba21957fb6887a1829a21864cba886795229e8d510c2335944316cd6910628862fd6f2218b35ac8863d0e37e0e910c298d24430cbd3a30788863e7aa22191cf92f2b844308014110c21c5f8430bff5e10c5ffdb8430aff4e10c7835d843163f5610c267d984317494610d8945e8431eb35a10c36cda8430bb34a10c7b4dc84317d35210c20cd884316d34210c792df0430c2b5c10c32cdb0430d0b4c10c7aadd0430cf35410c2d4d904315e94410c27a5e04308295810c2205a0431fa94810c7c55c04316215010c2485804308c34010cbd4dff830b915fe0c35d5bf831e994fe0c5e241b49efc18439abf06d992cfc18438a3f0610e6f7c18ef98b19b6f83087f6be0c2814943597c184b094973cf831e0d53e0d964c1a6dc7c18bb0a1f063f0efbc18f7e993fb77830c016de0c31c537834fff75e0e0c0557838d8165e0c5ba517830c3979e0c258567838dc169e0c21052783176171e0c5b85478309e161e0c7e1d078309677ee0d93fd7b8372c16ee0c2ded3b8317ab76e0c34ed5b835cff66e0c23346a818dc1e620bd707fe82b5c18f3bb57063cce95c186abb9707f382a5c18602b47038b830dab42e0c221c53d1f9c18531ae7061b36d9c185cda67061b56e9c18bd5aa706190ec9c1865ea27063fc6f1c18b66ac707258252bee8e0c2495238316ad70e0c298d4383174960e0c5af503830d8f7f60e8b057d830b3f6f60f4b053d831fcf7760feb055d8316cd6760dd7fd1d831f3d7b60c30f56d830b9d6b60c32f52d831fe37360c5a1d4d830c6b6360c7a6d0d830c992b7f7eb06124abac18531b6b06197a9ac1af5fbab072582aac186d5b2b06110e8ac184c3bcb063fc6b2c1861299e03a5834cd7329c64b06124ae2c1d6608298b458309256160c298d058308cd7e60c32f579835ebf6e60d91fd398384c17660c36ad5983b0c16660c219519836edd7a60c57ad698317eb6a60c5ead2983166b7260c361d49831e876260d9e043fc584c18531be306110eb8c184c3b63063fc698c1aa3fba306163aa8c1918db2306ef2e88c1a953bc30699ae1fced860c31ecd3e5d0c1854da43063d36e0c186d5a830618d6c0c1863da030617d6707effa0c30057e8316ad6fa0fb1053e8372c177a0c27255e830dc967a0c2f251e830c477ba0c2d9d6e830b816ba0c32f52e83aa4173a0ecd054e830c0563a0c298d0e8337057da0c939d76830c7b6da0c36ad3683088775a0c7f8d568316cd65a0c5d251683f94179a0ff5041a6db34186cdb4d061736934186d5b8d062f56a341863db0d062bd68341b76e8939bfa830a635ea0f6905ba8317b14ea0c20c5da83370556a0c939d9a83272746a0c31edea83086b5aa0c36adaa8308bb4aa0c7aedca83088752a0c7f8d8a8316c342a0c7cd415e9) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d36c28c2f4d30a30c337428c7b4d50a317d36428c28cd10a3162b7828c22ad60a316cb6828c8f6d842190518bd8b81463f62a0518490b01463e820880c028c79a5ff231e195fc8c2c65bf2317294fc8edc84ac3def918556abe4617fecf9186a6a3e462e62f79186c9ade461aead791844e859f32f2317b173c8c7ec54f23163163c8c24c53fc187918628bee46b66e0850ddc8c5ab5b7230a634dc8c26add7231fab55c8c29ad97230dab45c8c21ade723166b59c8c77eda7230a8749c8c23edc7230bfd51c8c35f58723177d41c8de6a415d9fd9184069de2b7b2316d54c087764721229d91b109bb646c6d6ad91b9608283b9b230c7146c8c341deb2317075ac8c36adab23086b4ac8c27adcb23167b52c8c22b58b230cad42c8c7b347e0df9918b56ae64610c6d991865ea66469c3ae99197d3aa6469a6a2a56e4c8c2f7d1323093f78c8c28d563235b6923b4746462c72c190c8c8c298dc3231fe350c8c5b347a95c1918b56a06476682fe919273afa4611fade91863da7a461b56ee91f110aba461536ce918443a3a46173a29e8fb48c28d56d235b696b48c20352d2316557348c29554d2309156348c2c550d2308017d48c21c575231fff6d48c7f95352308817548c5b4d55230bd36548c7f4d15231ed37948c5f4d652308336948c34cd25231f337148c25cd452317736148c292d052308737e48c312d792315e96e48caf9d392317357648c3145592379576648c7f8519230b297a48c374569230b096a48c2a0c1b699491e9888267bc92317735248c23cd89231ed34248c5f4cc6d1f8918434825b371231df53b4976246141298919643b5043d12308fd46e06a2461802c8918b56a22462bcaf0918ef2ac2463f8ed091ed88833bb21230ce77048c303d412308f76048c5ddd012309477f88c27dc94bdbf118bfeb7c4614ce9f118f2bbbc4618eeaf11868fb3c4730220bdec788d2fb4ebe9f7118466adc46115ad7119c39a5c467966e71184e18c93b4e23080d479071c462daa8711851abec46b6d2bb11ab2c9c2cbb6230a634d88c939dd6230c7b5588c36ad9623093b4588c221de6230cbd5988d38746e61d3118afaa4c468a6ae311cc088577b462317a16188e6785062309257e88d03157a23f9116e88cdfe53a2385117688d2ee55a23242f6688d98f51a2395117a88c2b4d6a23fe116a88d791dca21951185ff8b9d3ca2309255288c34e58a230b353281614463cc20826fc88c79757223663d6c88c2ffd3223a911173a7a44610d61edad488c249592231fff4488c2b4de22309dd5888c2f75a2231fdd4888e8445c2230b3512e768446b8bac111ff08a04469772be10ff08c79841b3dbe11aafeb78463ffe9e1192e7bb846a07aae118b56b384615da8e119bfcbd846bc8eb611b1b5b58462bea96118f30b9846104ec610d308e60443c4dc6118400a18463cc2fa118bcfae846153eda11c1088217b34230c637508c298d542317036508c32f4dfb98a118638bc846124ab2118531b4846139a92118529b88468ebe0a08d108e60443fbdc211dc0885c8b04230c617e08c7e85782316056e08d107c11019c11851c82493d8230c715608c77ad9823167b4608c32b5e82308ad5a08c3134d769d4118ff1a504613d6e41186668952b482309256208c2ffd08230cd37c08c2b4c13fdb8118556b6046f7fe3300cc08c9a3d5bc1e8118f4387f8b5023e3e1064f720462f628811bee787ec3e02308015808c21c5a02308c14808c2345c0230c555008c23c580230c754008c31cdffc317235ff0c28cdbfc30cab11ed67f861002efe18438abf862da6cfe18fd9a3f86c8ae0880fbf0c2ab56fc31eb36bf0c5ecd2fc366b173f0c7b4d4fc30a3363f0c354d0fc308cb7df0c5cad77c30b2b6df0deffc12d99be18f21baf86c4a2abe18bd9b2f86cd628be18519bcf861aa6b3e1859585c8ba7c31f0b49f0df1ec1515e3e18f068217b47c31ef761f0c7834141d83e18438bf7862ffebde18fffb7786176a9de18f5abb78612121f8cd6f0c23f59bc3e9e146f0fe785ebc363475af0d0d1dabc3463d4af0e1785cbc3ab6152f0e5f058bc309f76730617862cc21756fcf0e678573c3bb616cf0c79843fad99e18f308267bd3c3080154f0c2ab593c3e76144f0c7c05e3c30ac958f0c5b25a3c3084748f0c359dc3c316d750f0c2cdd83c316b740f0c7eddfdc316015f70c2405bdc30c6d4f70e9385ddc325795770cb5e59dc3c6614770c2ff5edc36efd5b70cd36dadc3279b4b70c77edcdc317fb5370c7fed8dc30dab4370c21adf5c30c6b5d70c27adb5c308874d70c36edd5c309db5570f0b8595c30a634570c3435e5c308cd5970c32f5a5c323454970c7f8dc5c3678b5170d27ccac65c2e18600a0b86124afce18f82af3867412dce1865ea7386468aece1b93dab3866272cce1bea3a33863d12f4e184a0ad3863f0ad4e1b9bda5386d47ae4e185f48a52b49c308716270c5d5d09c30c397c70c7f5d71c398e16c70c7834b1e998e18631ba3862ceea8e18502b238619ba88e197a5bc3862ee6b0e18679b438615e690e18f69b83861066a0e18519b03863f6680e18b85bfd862e56bf6185d9b7d861a569f618b45bbd8657ceaf6191edb3d863e468f618b91bdd868d4eb761864ab5d8618aa97618b5a87ec3cec38b6153b0c20e58ec30c3943b0d0ccdf6c38b215db0c2005b6c308714db0ead85d6c3fe6153306ad861002cb61c8b0821c316c3092579b0fe98566c3896169b0c2fdd26c3257971b0cb5e546c3c66161b0c2ff506c31dfb7eb0c7fed7ac30dab6eb0c31ad3ac309eb76b0c35ed5ac3088766b0c276d1ac385617ab0c7c156ac33a096ab0c32f52ac363df72b0df51d4ac30ba562b0cc3649425856185febe586ddfab9618bfdb658610d6996186ddba5861a1aa9618466b25866c962344c4b0c2005e2c3087158b0f0585a2c39e6148b0c5c05c2c30d7150b0c2dc55741c1618400a058610e2fe618580af9862ee2de618fb8a1e833cc3a6617730c27dd5cc30b776730f99851cc364ff7b30e99856cc3) (ReplayFast.packedGroup 6 0x7b5f45d8e76c5e763398759d8c585da763174949d8fb6c5c76308f751d8c251d87631f5741d8c5dddfb6315f75ed8f3345bb63715f3b2f676c736620c0ef6d8c30e51861adb18f2eb36c7b3628db18befbd6c63f3eb5b1961db56c6119695b18565b96c62d96a5b1ab2cb16c63da685b18be9be6c61466b9b18b52a6343b36309254cd8ffac5d3630d3954d8ce61d9363a1b144d8d82ade3631edf58d8c5a7da3632c3b48d8d5965c363083915c3686c63e5ec1b18497a06c6b9767658ff58ce61d7d639eb16f58e3ac42bed9eb1d758bbac71d621776d758e3ac59d63765f484863ac7f0622f3afb58c30056d630c716b58c24952d630bff7358c5ffd4d631fff6358c5b550d63c4b17d58c210575630c416d58c5b85356309e17558c202555630c096558c589d156316a77958c2e9d65631fa76958c599d256309f17158edf4545630ad36158fb2c5056309477e58c30e5796317496e58e30c539630cdd66187b2c6124aacb1869cb32c6dd868cb1ea58bd2c613bab4b1847e99efba9630a634a58c32f5c9631fe35258dc714a125c4b1c058a82c3096308717c58c23f571632d796c58c9da531630bfd7458c23c551631dfb6458c582511630dab7858c27ad61631fdb6858cb90521630d557058c7b3450a5a0b18fffb02c72262089ec058c31c5fe6309255f98c2ffdbe6317ff4f98edf45de63eb315798c5fc59e631ff14798c265dee631f975b98c315dae6309574b98c2b4dce6316175398ded7d8e6309254398c7975f6630cdd5d98d82adb6630d39067366cc618727a1ef598c3005566309256598c5ab516630bff7998c5ffd6663d5316998c579526631de57198c58bd466315ef6198c2fbd06630c1f7e98c587d7a630b1f6e98c2b4d3a630b6f7698ed4c55a63593f6698ea2451a636edd7a98cbe044e61b5319b3d9ed7baa6309254a98c2ffdca6317ff5298ec4c58a630dd74298c22ddf2630ab75c98c36ddb26317b74c98c29ddd2630ad35498e24c59263f1310fab624c6c37e0836f898f2d44106db131f018b44c7bc62f4d0c898c5d25d5a1e1318b56a84c6767ac13194e1a04c615fa0aecff18c20057c63d9d10438778c618e29e318492bb8c614c6ae318569b38c754628e3184c6bd8c62fc6b6318b5fb58c63f7e96318ef8b98c62d3ea631bdafb18c6124a86318f2ebe8c67cf6ba31869cb68c6468a9a31bc23ba8c61afa523ed518e50c59463166f4518c24bde463cb515918c2495a46317774918c34e5c4637b5f5118c797584632c3b4118d651df86308cb5e18c2c15b8631ed34e18c2e3dd8631eb35618c5d24655dcc31dfa88bceb1863ba517a18d60ad6863582f6a18d53bc13d19431e818b90c78862a431bdaf87e7b88631f9f4218cb0edf06308cb5c18c2b2db06316cb4c18c7b4dd06317d35418c28cd90631eb34418c21cde0630c335818caf9d91a1d031d3e8a40c6730e9810f018c249540630bff6018c5ffd0063167f7fe8c79fd7fa30d7f6fe8c26bd3fa31f3f77e8fdf455fa38fd167e8c5d950ca18fd18afe9a3bbefa317ff22c76df4617fed7d18bffa5f463c6ae7d1849a879fb4fa3092563e8c2ffd0fa3a6d17de8ce61d77a3f3d16de8faf4537a30ad35ee87af4617feabd18bffb2f463cfe8bd18afeb8f43e7a30bff59e8c5ffda7a383d149e8e19443cfde3d1bb47a8f461072c3d1861caab4307a30bff7ee8fc7457ba3cdd10f1f777463cd29dd1c028bb7469deeadd1b6eb87ce39ba30bff46e8c2e7deba3c9d15ae8cb0edaba308cb4ae8c2b2dcba31ed352e8c5f4d8ba31eb342e8c21cdf3a32be764086e746137a0aecece8c2f8533a317e174e8c220553a3091104787274617fe89d1ee2882e7be3a30a6358e8d297da3a316e948e8f3b45c3a3268f50e8d884d83a3c19140e8dbb75fda396d15f68c27adbda316e34f68c5df5dda352bf5768c36ad2581ced18492a3b462d9af6d1ac2dadb464d1ed6d1e0c8a5b4614c6e6d1c5109bb734da3f2d16368c20e50da30c397d68c5a9575a339876d68eab4535a30bff6a687ab47c9a27b5ed568c5ffd95a3ccd13a1262b46ff2e68eef968c2ffd65a317ff6968f0b4525a308cd7168c59fd45a3ecd10f3f70b46730e82d18bffbf34781a2bcd18b74b7347e9a29cd1e668bb346ed1eacd18f2ea394399a309254668c2b4c94bdf4d185ffad3462e92d4d185cfa534716a2e4d1961da93461196c4d18565a13462d96f8d18f69ae3462fa6d8d18519a63463d66e8d18439aa3461866c8d18fd8a23462f62f0d18400ac34610e2d0d18568a43463da26ddaf068c77ad41a36edd76087034617fe80d1d9a8bfd47d6a21ff6dfa8c21c5bea30bff4fa8c5ffddea31fff57a8c232d9ea30acb47a8c7b4deea317d35ba8c7ccdaea31eb34ba8c2e2dcea3087353a8c58d58ea32be743a8c2145f6a30c515da8c7ec5b6a317b14da8c782488adeb5185ffaad46173ecb51866e9ed7b16a30bff79a8ded7c173db3518492b4d462d5a93518bffb8d463e7aa351c4a8b0d463cba8351c6a8bf5463beebd51b0f3b754615da9d518bbdbb54610d6ad518543b3546ff2efa50c6a8c2495eaa316ad5aa8c2b4daaa34a5f4aa8d8dadcaa30aed52a8c2a558aa30d7d42a8c2675f2a399515ca8c2d95b2a316bd7a50665464e4ee9518435aa5461176c9518f5d8c9db12a3092578a8c5ab562a30a6368a8dda3d22a30ad370a8d8dad42a3621360a8c2bb502a30b657f28c7e957ca30d7d6f28c939d3ca30c7b7728c32f55ca30dab6728d367c4f658e51bdaf87a7beca317a15b28e0c44cb1dd65195c9a59462d221dd8f328c35a54ca30afd6328c9164572586518492be9462c7268eedd28c2ab5b4a316d34d28c2f4dd4a30c335528c7b4d94a317d34528c28cde4a317735928c58ada4a308ab4928c5b2dc4a309e95128c8f6d84a317234128c7c8df8a30c9d5e28d58ac12d9dc51dc28a7146d4eeec518400ab1462e92cc51cdf0a3147efc2f451cbc8ad1462f62d4518fd8a51463da6e4518b18a91461262c4518f85a11462c56f851f8088220370a3))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5898556a1627951216acfcc4c24957313636b6cc4e102533130b7774c4c30e553130a0564c4c58e51313092578c4c298d6313a68968c4c219523131f4970c4dbb75431315eb60c4c2fad031317eb7f44c5ead7d130c6b6f44c59ad3d131f6b7744c2e6d5d130d876744c7a6d1d131e877b44c32f56d131fe36b44d65052d131f7d7344c5af4639da6898400b1a26155a86898b56bea278322ba898b97b6a26146a9a89a4b8baa262fa6aa898ef9b2a261a7a8a898b5ebca263e7ab2899640b4a262c1e92898576b8a2617c2a28984ccb0a26163a82898614bf22612dabc898465b72262d969c898f69bb2261466ac898bb9b32263e168c898619bd22613d2b489b30f82953a913080d0f1765227ca22463cf244c79843c5da4898400b1226124a84898556be22617feb8898bffb62263ffe9889ec04ba22611caa8898672b222615ca888986e3bc2262f8eb0898bf3b4226102e90898bebb8226145ea0898bb7b02263dde80898ef7bfc263fdebf09850fb7c26123e9f098f00bbc261a02af0985d6b3c2610da8f098569bdc26166ab709cc84b5c262bea9709aa81b9c261adea7098492b1c262e9287098b02bec27e612bb09b055b6c262fb29b09869cbac261272ab098fbbb2c26121e8b09866eac423e6131e5d5984c3155a6131f0b4984c222dc6130a8b5184c5a2d86131ed34184c374dfa1308335e84c28cdba13172b4e84c35cdda130bb35684c34ad9a130af34684c8f6dea131fb15a84c7c8daa1385094a84c7dddca130c395284c57a58a13b1094a04614264602f9098bbdae42610d6d9098543a68433213636b7484d540d521384096484c7ddd12130c397884c28152c11b109862ab44263e1691098645b84262d16a109e9f0b04263da681098be9bf8261466be098fd9b782616e69e0985f9bb8262e56ae098659b38261a168e098579bd82657ceb60991edb5827bf422f4acb04c5d25cc130d6f5304c58358c130cdd4304c3155f4131f0b5d04c222db4130c8b4d04c2a2dd413168b5504f4f8594131ed34504c374de41317d35904c20cda4130a334904c7ecdc4130b735104c2fcd8413172b4104c35cdf8130cb35e04c342db8130bb34e04c34add8130af35604c8f6d98131fb14604cbd2de81315e95a04c7c8da813dfa14a04c2ae41651e4098456a9026195ac4098566bcfc3081309257c04c34e570132301269176026100298098438ba027b7e2a8098b28b20263ca28809e804bc0263cc20a16d804f8fc41249d0098ba4a40262c0ae0098f58a80263d66c0098bd9a00263da6fff18519affc61196dff18b95a7fc61656eff191edabfc6142ecff1961dbf6431fe3636b7bf8c8c056fe36efd6bf8c5af52fe30cbd73f8de3b54fe30d3d63f8c2c750fe345c735437efc730220d16ddf8c5eac2eb5dbf18b02a2fc337e30c7175f8c298d57e31e8d65f8c263416598bf18506a8fc3e7e3084d59f8c3135a7e30c7149f8f624414c5e3f18b1c9dd6b47e3080161f8c21c507e309257ef8c2ffd7be317ff6ef8c7ffd3be3f2f176f8c5d855be31f6166f8c23851be317877af8c311d6be316c76af8c2f1d2be30a2772f8c7c9d4be30aa762f8c269d0be317a77cf8c319d73e3a3116cf8c2b4d33e30b3574f8c209d53e3f6f164f8c791d13e30d3978f8c5d2563e3eef168f8e984523e30a3570f8c5e4543e31f3360f8c32cd03e31ed37f78c5f4d7de308cb6f78c5cad3de3092b3ac77bbc69c3eaef1b1b5b3bc646028ef1b77e9150bede30aad5b78c30e5ade30cdd4b78c5d25cde3289b5378c7ccd8de30cb34378d8ffdf5e31ed35d78c5f4db5e308cb4d78c5cadd5e308f35578c24ad95e323db4578e094413d1f2f185ffacbc62ffed2f18fffa4bc7eca2e2f1fb58a8bc73ee2c2f18b3fa0bc63cfefcf186bfaf3c62d4edcf184cba73c6156eecf184d7ab3c617deccf18f9fa33c612bef4f184efad3c61802d4f18bffa53c63d3ee4f1f6b8a93c62fb2c4f1841ca13c61872f8f18b52ae3c63d4ad8f18647a63c63beee8f1afd7aa3c6d09ec8f1ac27a23c68f9ef0f1c568ac3c6110ed0f18543a43c6ef1ee0f186d5a83c610d6c0f184a0a03c62e36ff718bbdafdc63e52df71918085c633ee3092577b8f3dc55ee30ad37a6873dc617fe8f71dc38bddc63dfeb7718fd3b5dc618ae97718bdbb9dc610dea7718b0fb1dc6137e87718fbfbedc63bbebb71feb8b6dc63fee9b71861cbadc62e92ab71ac15b2dc62f628b718fd8bcdc71862b371979db4dc6159693718b65b8dc62fa6a3718519b0dc610e683718619bc343fae30bff5eb8c2e7dbae3ed714eb8c5f655ae1ed71bb2c9ed7b5ae3174966b8c24951ae30bff7ab8c28d56ae356776ab8c20e52ae3168f72b8f15c54ae309054f38715c610e2857185ffbe5c78ce2b971b3afb65c6f6be9971961dba5c61196a9718565b25c798e289718f69bc5c62fa6b17186e7b45c63d6691718439b85c62f62a1718fd8b05c7a0e281718f27bf9c6f0aebe718668b79c7dce208f0cf38fb1c41b9dee718400ab9c63ffece718f88a39c61862f6718440ad9c62da6d6718f69a59c61a66e6718f99a99c63fc21790e338c24950ce30bff7d38c219574e36edd6d38c27ad34e315eb7538c77ad54e30beb6538c36ad14e317ab7938c21ad64e30c6b6938c5c6d24e30b9b7138c5d6d44e31fab6138c296d04e3177b7e38c7a6d78e3ec716e38c373d38e3675f6ee87b1c798e2ac71961d9ed7b98e308cb4638c2b2de8e316cb5a38c7b4da8e317d34a38c28cdc8e31eb35238c21cd88e30c334238c5ec5f0e3c8710fd86e1c63ffed871d7d8a61c618bee871cfd8aa1c76b62399ee438c200510e308717838c28c560e31e3147f0741c6124a90718b94b81c6128aa0718492b01c63cd280718fe2bfec61232bfb18fb2b7ec7d222089acfd8c7ffddf637b5f044f6bec6124acfb1859aa3ec75b62f7b1e5d8adec61a72d7b19cc3a5ec74862e7b1e3d8a9ec6f6be1616e3d8feec50f637b5f0b4f7eec6f6bebbb18613b6ec6125e9bb1841bbaec616deabb1a8af993fb9763) (ReplayFast.packedGroup 6 0x81a985ffbfaa62ffebea9c454b7aa6190a9ea98542bbaa63cc6aea985a9836939d531fff4754e22a5ed531f0d5b54c5c9dad5308a74b54c225dcd530a975354c7cdd8d5316af4354c5bbdf55309ef5d54c22fdb5530cbf4d54c36fdd5530bbf5554c597d9553087f4554c27dde5530b355954c30e5a553e8a94954c57d5c5531e0d5154f312585530a9f4154c20fdf95316df5e54c5d25b9530c054e54c28d5d95309155654c9a3d99535f5b4654c7975e9530a555a54c7c2da9530a8b4a54c5a2dc9531ed35254c20cd89530a334254c5b4df15308cb5c54c2ecdb1530af34c54d53bc938de8a9b1b5aa2a69c3ec8a9b960ac023115308717854c249561530c636854c2ffd215317ff7054c7ffd41531e236054e84a501531f0d7f94c32357e53168d6f94c338d3e5317277794c229d5e5308976794c2a5d1e530b377b94c7cdd6e5316af6b94c5bbd2e5309ef7394c5cfd4e5308bf6394c32fd0e531ebf7d94c36fd76530bbf6d94c597d3653a3117594c2b4d56530b356594e4ca5165317d97994c34e5665309f76994c28351e419329f894b8ca62beaa329e624b0ca62dbe8329afadbf4a6ba66bd298531b74a6153e9d29851abb4a71252ad299180b34a616f68d298bbdbd4a62f56b5298435b54a6173695298b4db94a6150ea529865eb14a63fc685298ba4be4a6124ab9298fbeb64a62c4a99298b5eba4a61932a9298eecb24a63c225c4ac494e9c4413edf129b1b5ac4a70812d129854fa44a613eee129861ca9c43425308016094c249502530aad7f14c2ffd7c5317ff6f14c7ffd3c53a6c97714c33255c530ac96714c5b251c5308477b14c291d6c530d676b14c5d9d2c5316d77314c7b5d4c530bd76314c30dd0c5317377d14c32dd745316b76d14c7add34530bb77514c7edd545308776514c2b4d14530b357914e50a56453636b6914d387d2453d9e17e14788a6124aa229869cb08a62eae822984b087f5bf853b0095e14c8c05b85317574e14c7f5dd8530c395614c28159853268f4614c2035e853d0c95a14c58dda8530a3560e4650a62beae429e624a90a62c6ec429d9e4a10a63cbaf829ecf0ae0a6124ad8298feba60a6146ae829e414aa0a62fb295c8e414c58151053d0297814c20e5605316bd046b740a614c69029e0e4b80a62eaea0299180b00a61af6802985bdbff262ef6bfc986d5b7f262f569fc98435bbf261376afc98fb5b3f2614368fc985cdbdf261b0eb7c98ef5b5f262d3697c98543b9f26ddbaa7c9865eb1f263fc687c98ba4bef261a1abbc98492b6f26199a9bc99d9ebaf263c4aabc9bed7b2f2610868bc98bbabcf26c7fe6472d9e4c7f5da7931e6149e4c298dc793b5c951e4c5f658793b00941e4c77edfb9317fb5ee4c7fedbb930dab4ee4c21addb930c6b56e4c27ad9b93088746e4c36edeb931e7b4a646d726124ad5c9c2e4a57261a72e5c9849ca97262eaec5c985029ffd30b93775b7ce4c249573930a636ce4c77ed339317fb74e4c36ad5393086b64e4c221d13930dbb78e4c343563930cbd68e4c7f8d2393162570e4c7df543935f3525e5707263dd281c9866ebfb262ee6bec98479b7b2619e69ec98f69bbb262fa6aec98419b3b263f668ec98b95bdb261a56b6c995f3b5b2647b696c98f91b9b262e064170d364c24958d930aad4364c318df5930bff5d64c5ffdb5931fff4d64f5d25d5930a6d5564c59b595930a3d4564c238de5931ea75964c369da5930d974964c5e5dc59309b75164c5ebd8593081f4164c2afdf993177f5e64c23fdb99309ad4e64c29fdd9930d5f5664e8c4599930ad34664c2cd5e99316055a64e1325a99308394590653272b12e4c9865ea93263fc6c4c9abc5948cb0993ef497c64d8dad71934e1f6c64ec02531931e5d7464c8c0551930bf76464c267d1193268f7864f43256193f6910aef7432614c690c9e0c8b8326ddbaa0c9cb68b032613d680c98b71bfd262efabf498b66b7d261b569f49c96097afbde93cc4957a4c577d9e9317495ba463d263cba0a54fba4c7df453d1b749a1ab8267bae9309254ba4c2ab5ce930c6353a4c2ffd8e9317ff43a4c7ffdf693f6495da4c79b5b69317fd4da4c7ff5d693080355a4c5d8d9693086745a4c299de6930a5759a4c795da6930c7749a4c29bdc6930d1f51a4c5efd86930cff41a4c5bfdfa93097f5ea4c7d7dba93a3114ea4c2b4dda930b3556a4f39259a93160546a4c2495ea9316395aa4e0525aa9308014aa4d8dadca93621352a4e10258a93179f42a4c7975f293080f5ca4c5d25b293160d4ca4c2c8dd293162b54a4c34ad92930b2b44a4c7b4de293083358a4c28cda29316d348a4c33cdc29317b350a4cbd2d829390510af4605262beafe49df88af926beb6de498f2ea7926d3eaee498591ab926c4e2179ee724c20e51c9316bd0f477d92610e2b6498492b592618c6964985ffb99262ffea6498fffb1927491286498442be926190aba498542b69262d0a9a498f42ba926158eaa498f63b292613ce8a498ef3bc92613aeb2498417b4926185e92498697b8926155ea2498f57b0926175e82498fd7bf12618debc498569b7126166a9c49f244bb1271892ac49934797d6b989315f55ec8631263cbaf449ea44ad1263c5ed4498492a512614c6e449fcc4a91277b22c4498b97a1126146af849d5c4ae1261a72d8499180a612616f6e8498bbdaa1262f56c8498435a21263ed6f04985cdac1261b0ed0498b4da4126150ee049865ea81263fc6c0498b02a01277f12ff89841c918337f131f7d6fc4c5af53f130c9977c4c24955f13174967c4ca7a51f1316257bc4c77656f1321cf6bc4c36a52f131e6973c4c78454f1309cd63c4c353d0f1308517dc4c594d77131f336dc4c210d37131ed375c4c582c12f1ab8985bbb2e2618728b898502bce2692e2b3898be9b4e263be693899347b8e262d5aa389d2c4b0e261af6838985bdbf6262ef6bd8986d5b76262f569d898435bb6262df6ad8985cdb36262d368d898543bd6272b12b5898f9eb56271d220c3ccac4c298dcb131f7d1bf0696261002)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe4997d4cc2d45753317516d4ceb46535331edd754cdcb0555330d7b654cc2ded1533177b794cc36ad653317ab694cc21ad25330c7b714cc2c6d45330b9b614cc5d6d0533169b7e4cc2a1d7933f4996e4cc219539330d65764cc2d95593360b7664cc33e519331ec31bf07d26614c6b4998656b5266115a949984268d4c3c9330925524cd8dad893372c1424cd82adf1330b655c4cc7e95b13309654c4cc939dd133cd91544cc31ed91330dab444cc221df321f0998600ac2662d5ad0998531a42662bcae0998ef2a8266182ec099ed88a0266ddbaff19865eafc662fd6df199398a7c662cd6ef198bbeba0435e33b719678ce0c651e330d1f7b8cd3b4c19ddb7198400b5c6610e297198fffb9c6614dea7198f97b1c66c0ba87198ba4bec66180abb19adb4b6c66acb29b19851abac66455eab19a6c4b2c66f9c68b198fd8bcc662caab3198be9b4c66118293198b99b8c661966a3198628b0c663c121fe0c18cf1da5fa33ad195e8cc7975ba3372c14e8cd8dadda338f11058b6b46726d20924e68cc5ab51a3315ef7a8ce6fc56a330c7b6a8cc79ed2a330dab728cc31ad4a330d7b628cc7fed0a3372c120227e46618e2b9198492b646614c69919c454ba4662beaa919de0cb24663d1a891984c6bc466171ab1198bf1b44663e4e91198653b8466192ea1198557b04663dde81198af7bf866157ebe198bdfb786618fe9e198afbbb8663c1aae198b4fb3866187e8e198ba4bd866180ab619bb49b5867a5829619b128b98663dbea6198b67b18663d66861985d9be8663da6ba198419b686611969a198679ba8662c72aa19847eb28663f8a8a19a4e3bc8661b52b219aeedb4866e582921985bdb88662ef6a2198bd5b086610d6821985cdbf0662d363090de0cc2005b83308714e0ce22a5d833f019560cc5c0598330a51460cc5945e8331f875a0cc579da8331fe74a0cc365dc8330a57520cc355d883308e7420cfefc5f0331e0d5c0cc285db03317174c0cc5d25d0330c05540cc28d590330915440cd48343f61f0198556ac06618c6d019e7f4a406614dae0198b36a806611c6c0198f53a00661b4effe98bcbaffa62f5edfe9840fa7fa62f5aefe986b1abfa729220bf6e7f4c30051fd30c717bf4c24956fd388a96bf4e4fa52fd31f8173f4c31054fd3176163f4c20250fd31ec77df4c5f1d77d30a676df4c259d37d3094775f4c783557d30c2765f4c2c9d17d3769379f4c249d67d3163969f4c23f5778193e98400b8fa6155aa3e9c454b0fa793d283e98472bf7a6178ebde98617b77a61a3e9de98f8fbb7a611eeade98f06b37a616de8de98577bd7a62e92b5e98602b57a6c4a295e98f59b97a61766a5e98f69b17a6106685e98b69be7a61196b9e98679b67a69b1299e9a4e3ba7a62bd2a9e9bdc49af2b93d3092544f4e22a5e3d3cee958f4c339da3d31e4748f4c5dddc3d31f7750f4c2ddd83d3a3e140f4f3125fdd30cf75f74c5bddbdd317494f74c28d5ddd35b295774c797526d1cee98600a3ba618e2f6e98492adba71152d6e9ea74a5ba616a2e6e98ba8a9ba62fe2c6e98bc3a1ba63bcefae9840baeba63caedae985aba6ba63c1aeae98ba4aaba6180acae98b0ba2ba63e2ef2e9e960acba6c4a2d2e98f73a4ba63d66e2e985d9a8ba61a0ac2e98f69a0ba61066fce98465af3a619e6dce98b1ca73a63f8aece9a4e3ab3a6beb6cce986d4a33a6e582f4e98fbcad3a777e20b7aea74c200529d388a97274ee5a549d3ff696274c2c0509d316c77c74c219d71d31e676c74c5d2531d3289b7474e984551d31e0d6474c7ccd11d30cb37874c209d61d30d276874c7b4d21d317d37074c28d541d309156074c232d01d30c8b20aa7fda73ed2bf698492b7da6125e9368cfb4c2495ded3cf6957b4c221526d1cf698492a3da76ed2f7698517a4da36ed388a96bb4e8da52ed3f7a973b4c78354ed3bb6963b4c2f7d0ed317497db4c301486adbb698602b6da766d29b69a6c4bada62e92ab698465b2da6acb28b698f69bcda691e20aded9b4c2495a6d3e36949b4c58e4c155e369c78887cbb46d3092561b4e22a506d3cc497eb4c29bd7ad3096f6eb4c5d253ad30c0576b4d951d5ad31eb366b4c2ecd1ad31ed37ab4c20cd6ad308cb6ab4c33cd2ad3163972b4c23f54ad34d8962b4c27a50ad30bfd7cb4c36a4d28db9698638b65a614c69969c454ba5a63cbaa969e334b25a61b0a896985c2bc5a62d8eb1698517b45a614de91698af8b85a612dea1698f06b05a6e582816984d1bf9a61946be698ba4b79a6180a9e698497bb9a6195eae6985bdb39a7a5828e698bd5bd9a6169eb6698b75b59a62eb69669847cb99a619f2a669847482ac38cd388a94334f3125f4d3a2695d34c799db4d317494d34ca26dd4d3a6115534c783594d30cb34534c209de4d30d275934c5f4da4d30a354934c2455c4d30c8b052a689a718d2c269d634a09a618c6fc69c454af1a62ec6dc698affa71a63c1aec69e4c885e7b58d309256634c58e5df518c698400bd1a6155ab4698672b51a615ca94698417b91a63c02a46985d6b11a611de846986b7be1a62e92b8698602b61a618aa98698f85ba1a61116a8698645b21a6151688698b45bc1a63da6b06986e9b41a62fa690698419b81a61466a0698fd9b01a61ae680698659bfea61766bfa98579b7ea65fee9fa999579a5c3df5388a957d4edea59f531e6f47d4c217def53c7110fef6dea614c6d7a98f06a5ea6e582e7a98f6ea9ea61346c7a98651a1ea61af6fba985bdaeea62ef6dba9a849a6ea61b56eba98bd5aaea610d6cba98b6da2ea61736f3a986c3acea63bd6d3a98b4da4ea6ddbae3a9865ea8ea63fc6c3a98449a0ea6180afda9c454af6a72b52dda9d408a76a63c5eeda98ba4ab6a6c4a2cda985d9a36a61066f5a98679ad6a613d2d5a986d4bdd232b53092572d4f26a54b53172f62d4c2b7d0b5366d37cd4c5d257353d2c16cd4e284533530ccf74d4c309553531f7d0b29726a6146a89a9a4b8bc6a62fa6b1a98685b46a63d5691a98ba4b86a71e22a1a98438b06a618c6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbcb98659b72e6976a9cb98f69bb2e62fa6acb984c5b32e619168cb986eabd2e62e3a0a54da5ce22a5a973e3394a5cf02e5c973171f525cc79bd8973087f425cc7c7df1731dff5c5cc57fdb1731e774c5ce8845d1730aad545ce22a59173085f445cf0605e1730a35585cd6da5a1735659485cc7975c1734bed505ccc2ac2ca9c0b98492a02e62d5aff398531afce63e0adf398feea7ce63c1aef39d89cabce6c9fecf398501a3ce62c06f7398637adce6123ed73985dfa5ce63f3ee739869fa9ce61746c7398ba4a1ce62e0efb398435aece62ff6db3985fea6ce63f7aeb39b5fcaace61002cb39bcaba2ce6146af339b31cacce6122ad339a92ba4ce63fca0880f19cc2ab546730c63619cc2ffd067388a97e9cc59b57a731f636e9cc238d3a7309b7769cc207d5a7308ff669cc26b51a7317ad7a9cc2bfd6a73cc496a9cc78352a7315df729cc267d4a73163f629cc5d250a730a357c9cd6da5727309156c9cd794c14a99939841cba4e6e7fea939c590b24e711528939d89cbc4e62d7a0d8ed89cc7f75a2736f792fad644e63ffee139c454a84e79d52c139ee1ca04e62fb2fe39861caf8e62d4ade398652a78e611ceee3985fbab8e6141ece398407a38e62feef6398afbad8e619ced6398607a58e615eee6398faba98e63c8ec639847ba18e62eeefa3984a3ae8e63eeeda3985bba68e6166aea39eec8aa8e62beaca398f06a28e747c2f239e624ac8e619eed239b27fa48e62deee2398f2ea88e6fbdec239851aa08e6122afc3985d9af0e647d60a54ee1cce61d38730c01761cc249558731fff661ce22a51873a7d97a1cc790568730c476a1cc591d28730b67721cc7d9d487309d7621cc375d087317d77c1cc28dd707308b76c1cc26dd30730c77741cc29dd50731e77641cc7d5d10730b35781cc5d2560730c05681cfbf652073585b701cc797540730837601cfff65007343570f1b7ff66181abfd98492b7f6711529fd98b1cba243dfb3092557ecc57d59fb31e0d47ecc20ddefb30d375becf9f05afb376934becc78ddcfb316395de069f6618e2c7d98492a1f662d5afbd98531aef663ffedbd9c454a6f67f9b2ebd98bfeaaf661406cbd98b01a2f661206f3d98ef1acf6617c6d3d98633a4f662ccee3d98b2ba8f6612aec3d98637a0f66123efdd9847faf76611beddd98effa7766181eedd9859aab7662e92cdd98602a37670db2f5d98afaad7663c1ad5d98fcfa57661a7ee5d9e960a9766ed26c5d9b128a17662f9ef9d98befae7663d66d9d985d9a67661a0ae9d98f69aa7661066c9d98b69a27661196f1d98679ac7662c72d1d9847ea47663f8ae1d9a6c4a8766938ec1d98af4a07661b52fed98be4afb66d712ded9847ca7b66129eeed985adabb662eb6ced98fada3b661b56f6d98bd5adb6610d6d6d98f2da5b662bd6e6d98bcda9b661772c6d9922c9fcd30db309257d6cc7e7d75b3cad96d6cc359535b36edd756cc5e8d55b3318704f572b66124a8ad9c16cbcb679b22b2d98bd1b4b662e0a92d98682b8b66129ea2d98be7b0b6699ae32aec16cd0d5c2fbdfcd98fffaf36711b2dcd98f2fa73661abeecd98fafab366144eccd98b13a33663c2ef4d9848bad3661a5ed4d98597a53662edee4d98fb7a936615eec4d9e46ca1366e442f8d9861aae3661a6ad8d9844fa636618bee8d9ab2caa3669b124b28e46cc57d4911988d9c454bc366166ab0d9fc8cb4367aeb290d98528b83663f0ea0d98af3b03663fce80d9864bbfd67d1520d56dfacd116c1249df598492a7d662d5aef5984b2abd662e0acf59bc76a3d66c8aaf759865eadd661ada7762ebace22a52eb3db5973acc23954eb317c763acc205d0eb30a2f7dacc7bbd76b3e8a90b8f76d66124a9b59e1acbad6617eeab598407b2d662bee8b598673bcd663c8eb359847bb4d662eee935984a3b8d6616eea3598b1cb764386b388a941acec565fab31e6f5eacc31fdbab31e674eacc7c7ddab3096756acc2d5d9ab3096f46acc2bfdeab315ff5aacd387daab317494aacc3015cab3b00952acc79758ab3085f42acee565f2b343570fef6e566124ad959c454a6566181ae959f8acaa56616cac959cb68a25662efa8dc0f8acf46441249b159cf2cb456616de91598413b8566133ea1598497b05662d3e81598b0bbf966f0b6be59b960b7966184e636acf2ceb965dcb30c0d6b2c6b9662ec2ce598bc3a39662d8ef65985e3ad9663e4ee8a8eb2cfe9652cb30885732cc7b1d4cb31de7632cc30bd0cb30aaf74547e96794b2ba5986d3b69662f2e9a598bd7ba966103eaa59855fba2a394b30801452cc3005e4b30871592cc31c5a4b31fff492cf3465c4b3c859512cc7e0584b30c41412cc2025f8b30a675e2cc5d25b8b30c054e2ced165d8b30927562cd6da598b35659462cc28d5e8b36e97758c6d166124ad4598b6aa51675a32e459b960a91661af6c4598bbda11661b56f8598435ae16618f6d8598543a6167e932e85985b2aa1678f82bbc0e42cebc6510b39059782cc795d60b30a6f682cc347dc93190598600b816618e2a0598492b016614c68059eb4cbfe661b0abf998bc2b7e6617ce9f998b17bbe662e92af998602b3e676b328f998b1cbde6611fab79985feb5e663bf6979986d5b9e661356a79986cdb1e666d2287998eecbee661b52bb998f08b6e6615229b9984a0bae661a82ab99f9ccb2e66938e8b99913b93d6be733080159ccc21c5a733177349ccc23cdc7330cf351ccc7b4d873317d341ccc20cdfb3316d35eccc7ecdbb330cb34eccc2ecddb33088156ccc2e459b331fb146ccc5ec5eb330c31390c6d6663cbad599b960a566616f6e599847da96662f56c5998b35a16661736f9998535ae6661002d9998600a6666124ae9998b1caa66611fac9999b48a26663bb2f1998b5eac6661b52d1998f50a46663c22e1998f07a866613d2c19984a0a06662ee6fe998479afa6619e6de9986a0a7a663da6ee998be9aba661066ce998b69a3a6651a6f69985d9ada66b5ee0880eb4cc30052d330c71734cc24954d330a63634cfc2650d33) (ReplayFast.packedGroup 6 0xdab6c42c218d310b09eb7442c5c1d510b6edd6442c21ad110b1edb7842c5894e8b5b0858fffb4216170690858427b82162e92a0858ffcb0216455e53a8c042c5ab5fe0b0a635f82c2af5be0b08bd4f82c2bb5de0b0d7b5782c5ded9e0b0dab4782c21adee0b16db5b82c341dae0b1deb4b82c2a1dce0b1fa35382dbb758e0b1fe34382c7e4ce8b5fb058492aec162d5adb058531a6c163ffeeb05841caac163e4acb058b87a2c175a0af30586d5acc162db6d305845ea4c1615dae3058bbda8c1610d6c3058ef5a0c16150efd05b76eaf416157add058ff1a74162c4aed05b62e87d935a0b16ad6682c35ec713d8d058638bd4163ffeb505c454b541735f29505e482b9417bc0aa5058bb0b1416101285058604be4163f0eb9058b13b64161b4e990585d3ba4162ccea905f4fc8259b920b0c714482c7ffde20b88a95882c2945a20b17f14882c7fc5c20b17875082c245d820b17974082c7e5dfc0b09575f02fa7e416adde058fffa78171152ee059cc3ab8178c0ace0585e3a38163fcef6058b17ad8163eded6058af7a5816103ee605858fa9817d3f21f1ee302c31c50c0b09257d02c298d740b88a96d02e3be5340b9ff97502c2215540b09856502c5b1d140b15e77902c375d640b0a2f6902c5abd240b17af7102c29bd440b166f6102c578d040b096f7e02c7c15780b1fdd6e02d72ed380b092f7602c5d25580bd0056602fd015180b27f911337d0163e5eb405851ab5016455e94058b56b90163e7aa4058576b10161af6840586d5be0161a0eb8058fd1b6016181aa804cc02dcdedd00b09a9048c6a017400ac8058657a20161786f00585a7ac0163bf25156e802c2c75200b16bd7002c34f4a28da0058556b0016b6d28005851abffe6122abff9b1fab7fe747720a54cffcc2495dff30a6357fce22a59ff3ddf947fcc5ff5eff31de35bfcc319daff316574bfcc31bdcff3091f53fcc2efd8ff308ff43fcc77fdf7f31f055dfcc7f75b7f33d874dfcc341dd7f3170755fcc36ad97f3086b45fcc27ade7f3e0d159fcdbb75a7f30d3f49fcec4e5c7f31f9f51fcf364587f3083941fcc5f7dfbf317495efcc303548f1ddf98492a77e71152edf9dafcab7e70bf2cdf985b3a37e6192ef5f9e2fc8355b6bf309256afce22a52bf30c4772fcc7c9d4bf31e6762fcc7c151fe185f9c454be7e753f2b9f9845bb67e6136e99f98f3bba7e63fba4d22d4fce22a593f3d1f944fcc7f75e3f3230158fcc31fcc6d5d1f98492a47e71152e1f9ef7ca87e618fec1f9cdf8a07e63e0afef98b3dafbe6654e1e7aef7cc24953df388a9777cdab0d5df38ff1677cc7c1415fd8ef98fffbdbe62cbeb6f98f2fb5be61abe96f98fafb9be611bea6f98513b1be63c2e86f9851bbebe61a5ebaf98597b6be62ede7220cd7cc2005d5f30925557cc2ab595f30bff457cc7ffde5f388a9597cc57d5a5f3c679497cc597dc5f31e5f517cc357d85f30b5f417cc7d7df9f308df5e7cc289db9f316274e7cc785dd9f30917567cc28dd99f30d2f467cc2cbde9f3176f5a7cc7dbda9f30cdf4a7cc7c15c9f31fdd527cc783589f3399f427cc297df1f317495c7cf9de5b1f308394c7cc3295d1f3170f547cd894591f3a379447cc7acde1f30bb3587cc317da1f31ed3487cc20cdc1f30a35507cc245581f316d3407cc7a2dfef3098b5fbcc2a2dbef30bcb4fbcc2955def3635757bcc7e559ef35dfd47bcc2b75eef31fe55bbcc5c75aef308814bbcc2c441ba9e7798fffa9de7d2f2c7798b87a1de746f2fb79862faede6146adb799157a6de6a2aeeb79a29caade63ff2cb798467a2de6109ef3798f34acde62e52d379e838a4de61232e37993358867b46f316d561bceee4506f309257ebcc7ffd7af384b16ebcc23f53af31fb376bcc2ff55af3305966bcc7b4d1af31dfb7abcc5fed6af31eb36abcc36ad2af3086b72bcd14e54af30a9b62bcc316d0af30b5b7cbcc35ed72f3089b6cbcc233d32f31fc56ee87a5e6124aa9798fffb25e748f28979862fbc5e70962b179847eb45e63f66917985feb85e660b2a1798f69b05e63bf681798bfdbf9e63ff6be798f59b79e61b569e798435bb9e618d6ae79a29cb39e613d68e79854dbd9e61136b67984edb59e6119e967990cfb99e63f8aa6798f348d7a38cf30c71433cc298df4f388a95d3cee1e5b4f31f0d4d3cc7a35d4f3098d553cc2e3594f317e3453cc7c9de4f30ca7593cc325da4f308b7493cc2abdc4f31eef513cc57bd84f30abf413cc5afdf8f317bf5e3cc7efdb8f30c7f4e3cc7f75d8f31e0d563cc5a7d98f30c3f463cc5d25e8f377db5a3cc5af5a8f3088f4a3ce91e5c8f361db0f6f691e6155ac479b1faa11e697daf8798b8eaace370f30c716c3ce22a530f3f079743cc202550f30da7643cc2e9d10f316675ac07c1e6730eb0798638b41e6124a90798531b81e71152a079c1dcb01e6110a807984c2bfee61b0abfb98b63b7ee62bce9fb986ebbbee6145eafb98b17b3ee62d5e8fb98bd7bdee614deb7b98b37b5ee62be297b984b7b9ee6125ea7b98f82b1ee63fba87b98f06beee6b976bbb98657b6ee62e929bb9d9dcbaee63e5eabb9b55db2ee6b3768bb99b8dbcee63c5a60ded9dcc2ab5a7730a3549dcd8fd5c7735b2951dcc5c758773ab3927ad60ee71152fdb9c6dcaf6e614a2ddb98bc3a76e62f2eedb984abab6e616aecdb98fee97d6b1b7308017adcc21c56b730aad6adce22a52b73b6b972dcc5c054b73165162dcc79450b7309517cdcc2d9d73731fe76cdcc365d33730a5774dcc595d53730d5764dcfefc513731e0d78dcc285d6373171768dcc5d2523730a3570dcc2455437309b160dcc7acd03730bb37f5cc7b4d7d7308336f5cc792d3d7308cb775cc2a2d5d730975675cd8d5d1d730a557b5cc7c7412d9b6b98400b5ae610e296b98556b9ae71152a6b9cc9cb1ae7697286b98580beae611c2bab98570b6ae6188e9ab985e3baae63d4eaab98433b2ae618ce8ab98f33bcae74c22b2b98f06b4ae6104e92b98693b8ae62e92a2b9851ab0ae6122a82b9944dbf2e63e66)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4797792c8abd5e4b168f6792d89451e4b45397b92c7fe56e4b0dcf6b92f41c43c9d97258492b9c9617fea725f192b1c9748f287259157bec962d1ebb25b128b6c968a729b258ffcbac961b9eab258f34b2c963c9e8b25e838bcc962e52b3258fa4b4c963c5a93259db582463c64b0bff5192e24943bbdc325fe92a0c961b0609a8fe92c2ab57a4b0bff6e92c5ffd3a4b1fff7692c5ca55a4b1e4f6692c7fe51a4b09d17a92d89456a4b1eb36a92c26cd2a4b1ed37292c374d4a4b08cb6292c282d0a4b164b7c92c5d2d724b096d6c92eb515324b17e57492c7a0d524b0c456492c7e343f6989258492bc4962d5ab1258531b449617fe912584c8b84963cb2a125c4e2b04962d1e8125e3e2bf897d04abe25dee2b7896163a9e2586b6bb8961ad2ae25857eb38963c268e258b89bd897384ab62586d5b589612d696258f0db98962e36a6258b6db18961a0e8625cc02be896e6f6ba25858cb68963eca9a2585d1ba8961972aa2586b0b2896158a8a258fe2bc8961086b2258610b48961b9e92258efcb8896ca72a2258f59b08963da6822585b9bf0963fe6bc258b05b709614d222e6ce12c2495d84b0bff5612c2a6d984b0d9b4612c3265e84be6515a12c2765a84b15d94a12c7935c84b0ac55212c7f15884b1e114212c373df04b65395c12c34c5b04b1eb34c12dedd45ea5e8258600aa09614c6c825ebe2a20961ad2f025857eac097e18ad0258ff1a4096110ee0258643a8096150ec0258b43a00961b56ffc58bd5aff1610d6dfc58635a7f162e36efc585cdabf163f56cfc58f4da3f16e6f6f7c5864cadf175f020940ebe2c5ab52f8bf94573e2c2bb54f8b16ed7de271f17758a87c58b7ebc713f78b16ad5de2c298db78b1e1d4de2c2475d78ba3c555e2c7f8d978b088745e2c321de78b0dab59e2c5eada78b171b49e2c341dc78b1e0754e268f16124ac3c585ffa0f162c4afdc58b7eb47137b8b0a636ee2c5b8d3b8bf1c576e2c24955b8b16ad66e2c298d1b8b1ebd7ae2c2bb56b8b1e136ae2c5c4d2b8b0d7b72e2c2ded4b8b0dab62e2c5ead0b8b16db7ce2c341d738b1e076ce2c7d95338b0ba374e2c7f142c45a9c585d1b2716c3b20918c4e2fab154a89f1c5b76eac716637ad544e8e2c5b35238b2b9370e2c7a25438b169160e2fdb15038b0dab7f62c5c6d7d8b09196f62c36a53d8b1e697762ceb4d5d8b0dcf6762c35051d8b1df91dd97db1615d6b6c5860db5b161b3696c58443b9b172322a6c58f24b1b1648b286c58f61beb1612d216b0dd62c2495b58b1f494d62c78b45385eac58b56aab1614c6cac586b6a2b161ad2f2c5857eacb17aa8ad2c5f862a4b17458ae2c586de87f8b458b0c716162c2495058b08877e62c321d798b16876e62c7a1d398b0dab7662c5ead598b0c6b6662c59ad198b08eb7a62c7fad698b171b6a62c5b6d298b0b9b7262c7a6d498b17eb6262c2465098b737b7c62f9945718b24596c62cd7a5318b17297462c7f45518b0c2d6462c2825118b0ba51b887c316124ab0c58b12b43162d9a90c58561b8317cca2a0c58b29b03163f3680c5863582e1bfe8b09255fa2c2ab5be8b0a634fa2c2ffdde8b083957a2c7c959e8b0ca547a2c5a3dee8b62515ba2c7acdae8b09b34ba2c2ecdce8b1ed353a2c374d8e8b083343a2c5b4df68b1e8b5da2c262db68b08cb4da2c282dd68b0a8b55a2d77f5968bb64545a2c777de68bb7d159a2e9515a68b0b1d49a2c35a5c68b0afd51a2c25b5868b0dbd41a2eb515fa8b09195ea2c5c6dba8b0dab4ea2c221dda8b2441269a6b51617fecd458be4a35162e52f5458f27ad5163d065ac4eaa2c24952a8b1f4972a2c78b5c261a54586deb15162d5a8545dce8be516124ab9458531b65161af6994585bdba5162ef6a94586d5b25162f5689458435bc5162e36b1458b6db4516173691458bedb85161a76a1458ef5b05162d3681458543bf916e8f6be45b76eb79163fc69e458b12bb9162dfaae458b66b39166bd28e45eb28bd91615b20834db22c2005ac8b0aad4b22c28d5cc8b09155322c7e558c8b0a554322d8d5df48b1fe55d22edde412d9da458400a6916124aea458556aa91617feca458fffa29171152f245c89cac9162dd2d245869ca49171a0ae245861aa8916166ac245869aa09162cbefc458f2faf1161abedc4585afa71163ebeec45846fab116144ecc458b13a31163c2ef445848bad116146ed4458697a5116165ee4458bb7a91163edec445866fa1116113ef845862fae1163e0ad8458feea6117af0ae8458afaaa1163c1ac8458696a211614bef0458ba4ac116122ad045dfc2a4116194ae045b128a81163d66c04585d9a01163da6ff858419b03e37f0b1fff6fc2e91e53f0b22af77c2c5c3d5f0b625167c2d14e51f0b1ff97bc2c233d6f0bd071042775e16155a97858b56b9e163ffea785f942b1e16163a878586b6bee16a992bb85d342b6e17a30a9b85adb4bae16acb2ab8584b6b2e17470a8b8586d5bce161a0eb3858fd1b4e1613869385852fb8e163fea41b4d1c2c3005870b0c7141c2c298dfb0b09ab5ec2c27adbb0b1fbb4ec2c33eddb0b088756c2dbb759b0b1fe346c2c5d25eb0b22af5ac2f2615ab0b17074ac2c21adcb0b1edb52c2c59ed8b0b7ed742c2c27f5f30b0b135cc2c5cb5b30b16494cc2c20b5d30b09c354c2d19ec4785c9858fffa2616e0d2f185852fac616181a41b4e8c2c298d230b1fff70c2c20e5430b170f60c2c2df5030b0d697f42dcded7d0b0b196f42c24653d0b6a417742c30055d0b0c876742c2a1d1d0b17ab7b42c21ad6d0b0b9b6b42c7ead2d0b09417342c2164c031a6858492b1a16158686858fd1bea161a0eba858b83b6a161b569a858435baa1613d6aa858f6db2a16ddba8a858b129fb5be50b16ad5942c298da50bfb054942e0215c50b9c855142c2bb5850b0d7b4142c36adf90b0d075e42d0d65b90b1e1304316721614c6ec85ca42ab217610acc858431a32161a0ef48586d5ad216110ed485a00c87f8b290b09257242c5ab5490b0a636242c5b8d090b43597c42c7875710b) (ReplayFast.packedGroup 6 0xf315b1b5acc5725ca1fa2e98ac27ad262b1deb718ac5fad462b0dab618ac21ad062b166b7e8ac341d7a2b177b6e8ac7a1d3a2bdce50fd17b4562d5aad158531b345617fe8d15d88abd457422ab515b76eb545613d695158ef5b94562fd6a5158602b1457102a851586d5be45610d6b9158b35b64561b9e99158683ba4562ef6a9158f43b24563f4689158f61bc4561b86cce4d88ac2ffda22b0863488ae9795c22bb7d1408a6845617fec115ff0aa045771221ddeff0aedf458429be158400b785617fe9e158afabb8563c1aae158f1fb38562e928e158602bd857102ab615b128b58563d66961585d9b98568b26a6158f69b1856106686158b69be85616e6ba158465b685619e69a158545ba8569b12aa15a4e3b2857a42a8a158b8abc85618d2b215c99c83153a42b0aad490ac25b5c42b1669510ac5f947755c2158b56a085617fefc15d2f2af05649cedc15fb88a7056c6d6ec158fd1ab05618f6cc158f1fa30561b56f4158443ad057882ad4158576a50561b86e41586e7a90562bf28814e20ac298d082b0bff7c0ac2e0d702b09836c0ac793d302b1fe3740ac5fe5502b1ec3640ac373d102b174969607c0562d5ab0158531b405617fe90158b74b8057e14aa01585cfb005745ca8015b1b5bff974bcabfe58431b7f963f469fe5f2f2bbf963bbeafe5def2b3f964e4e8fe5c972bdf9649ceb7e58435b5f963c7e97e5863db9f961a36a7e5844db1f963bea87e586d5bef96110ebbe58ba4b6f9717ca9be58b76baf961306abe5868eb2f97478a1fe2c5f2c5ab5e7cb0a6359f2c2bb5a7cb0b1d49f2c2b0dc7cb0c5d51f2c7f8d87cb091941f2dcdedfbcb081361926f796124adde58531a77963e92ede5b76eab7962fd6cde58b35a37963d0ef5e5b7a4ad79614c6d5e58bc9a5796172629c2f2f2c5b550bc9a5e58683b17969dfa1706c2f2c5ab5f3cb0bff5cf2fbb95b3cb09494cf2dbb75d3cb09eb54f2c5fad93cb0dab44f2c59ade3cb0d0758f2c7a1da3cb1fa348f2f7395c3cbe8e550f2c78fd83cb0aed40f2c7fd5fdcb0b835f72c793dbdcb1ff94f72f1294c4a1eee58531abb9617fecee59393a3b9610d6f6e5844dadb962e0ed6e58fd1a5b9725cae6e58f1fa9b963beac6e5fd72a1b963c26bae4fd72c5d2582c9bae58b56b6b9617fe9ae58576bab96474eaae5858eb2b9618ba8ae5b1fabcb961232b2e5841cb4b962e52168ec972f9025c5cb3ce76e7268b9617fec2e5861aa0b976fa2fce58eefaf3962e928ce4ee72c5ab539cb0a637672c270d59cb16c36672d235c15d98ce58b56bd39721cab4e5b76eb539613d694e58ef5b93961b56a4e58435b13961a0e84e58bbdbe39610c6b8e58fd1b6397d1ca98e58f0e82bb3d1cb0bff5472c370d91cb09c34472c373de1cb1e3f5872d94e5a1cb1ff562526439618e2e0e58492a83962d5ac0e58531a03974b4aff65e0b2afd9615dadf65858ea7d97c2caef658431abd961a0ecf658583a3d962e0ef76586d5add962f56d7658435a5d9613d6e7658f9da9d961576c7658443a1d961036fb658b3daed9786cadb658b71a6d961586eb65e9b2aad96189acb658516a2d961412f3658f12acd9619fa3d4ae9b2c2ffd26cb172d71b2e3e9546cb0ccd0f1f70d9614c683658ff1bf596109abd658b96b759617fe9d658606bb5963e6aad65c6b2b3597d94a1e3ec6b2c31c5eacb09255ab2c2ab5aacb0bff4ab2c270dcacb0acd52b2c28258acb08c542b2c7d55f2cb0dbd5cb2c5a25b2cb168f4cb2c7d45d2cb083954b2d6da592cb565944b2c8abde2cb096d58b2c26c5a2cb635748b2c20c4ddade1658681a8596181afe64e0b2c5ab502cb0d6d68d27f996155abe658b56b799617fe9e658576bb996163aae65ca32b399744ca8e658409bd9961b06b6658f27b59963ff2966584e8b9996655ea6658f59b1996136686659157be997894aba658f69b69961ba69a658f92ba9963f16aa658465b299614168a658b25bc9962e96b2658f5cb49962e6a926584b6b8996103a83e0d132c298d84cb0bff4132c7f8df8cb08875e32c36adb8cb08074e32c341dd8cb1f835632c7e8d98cb73294632c270de8cb0dcf5a32c78fda8cbc4a5329c6519618e2e4658492a91962d5ac4658531a11962dc6f8658561ae1963f46d8658683a6196160ee8658b83aa1963e0ec86586d5a21962f56f0658435ac19618d6d06584f5a4196180ee0658f6da81962cf6c065864da01963f06ffa5c508afe962e5adfa58626a7e961412efa58f12abe963ecacfa5b9968f52b1f4b0c717bd2c298d6f4b08756bd2c35a52f4bc3a573d2c7f8d4f4b088763d2c321d0f4b0a877dd2c5a1d774b0dab6dd2c5ead374b086b75d2c31ad574b171b65d2c5b6d174b0c7b79d2c2e6d674b087b69d2c8d1d274b1e9b71d2c5cb5474b71cb1af470e96124a83a58561bf6962c4abda5867eb76963f469da58683bb6962e0eada58f83b36961b568da58435bd69618d6b5a5854db56961b3695a58f6db9696193635e8d2d2c2ffd8b4b0d7b42d2c5dedf34b0dab5cd2c21adb34b0d074cd2c2a1dd34b086354d2c7e8d934bf1a544d2e72943c7df1a58531ac6962d866f48e8d2c2ffd234b16ed70d2e7295434b1e3f60d2c3035034baaa57f52c340d7d4b0b836f52c793d3d4b1ff97752c27455d4b32af6752c7acd1d4b09b37b52c8abd6d4b1ed36b52c374d2d4b08397352c7c954d4b1f8b6352c35cd0d4b0a0b7d52c592d754b1eb96d52c5cd5354b0d297552c7f941769aaa58600b2a9614c68aa58431bca961a0eb2a586d5b4a9617b692a58f9db8a961576a2a58443b0a963e6a82a58f5ebf2963fc6bca58b61b7296199a57eece52c7fd5d94b0bff5652f1295994b62514652d14e5e94b0ca55a52c7fe5a94b0dcf4a52e91e5c94b1e4f5252f41c42d1dc4a58f59a12961766f8a58f69ae2961066d8a58b69a62963d16e8a584c5aa2961196c8a58545a2296bbfab644f852c2ffd614b15f56852c7835214b0b9f7052c78fd414b17496052ffd15014b97257f92edf457e4b0d2d6f92c777d3e4b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdab429ac21adf26b16db5c9ac341db26b1deb4c9ac2a1dd26b17a3549ac36f5926b6edd449ac7f8de26b16c3589ac7e4da26b1e3f489ac7d95c26b1df5509ac2515826b1e4f409af1294655dfe358492af8d6155ade3585ffa78d6b6d2ee35ab2cab8d7562ace35dd1aa38d63df2f6358f82ad8d62e0ad6358682a58d63feee6358f27a98d61b9ec635a6c4a18d6938efa35ed4abe243746b0bff6d1ae08d5346be235751ac78fd546b0915651af90d5146b0d7b791ac36ad646b0d07691ac218d246b1df547a4788d617fea23585e1b08d7d06a0dcec11ac2495f86b16ad5e1ac2ffdb86b17a34e1ac341dd86b0dab561ac35ed986b9b15461ac7fdde86bc8355a1ac2bb5a86b15dd4a1ac28e545c9e4358b56a90d617fec4358efaa10d6ed26f835b1faae0d63feed835858ea60d7906a0aecf41ac77e5506b174922ab720d6124a88358beea7253e06b636b581ae9795a06b0925481ac2ffdc06bf7d5501ac7be5806b1f05401ac5c15ffab0d055feac7fddbfab1e4f4feac373ddfab174957eac30e59fab0bff47eaf0b64173df7d58b56adf5610c6d7d5934a85e8b2fab0bff73eaeef554fab085763eac2edd0fab1faf7deac287d4621bbd5859ab6f57e3aa9bd5f2eabaf576baaabd5deeab2f5727aa8bd5e1eabcf56110ab3d58af3b4f56145ea310c9eac2945c7ab1de751eac205d4621c3d5b1b5a0f569c3efdd5d2f2bb7537bab08e56eeac7f9d3bab0c2f51887b7571152add5aa81b37570baa8dd586abbd7563cdea310daeac7e1dabab1ec74aeac5f1d4621e5d585b3a975613aec5d58beba8c430bab09257ceadcb0573abbf596ceac9c9d33ab086b74eac281d53abdf5964eacb29d13ab0d39331e7c7571152b1d58664b4756148e91d58bb3b87563daea1d585ebb07562cee81d5b1b5bfb574bcabed5b960b7b57c4529ed5dfacbbb56197aaed5bc76b3b56568e8ed5b511bdb5610d6b6d58503b7d63adab0bff4b6ac5ffdcdab88a9536ae2b558dab0cc9436ac291df5ab17675d6ac7b5db5ab0bd74d6ac32ddd5ab0bb7556ac59dd95ab0b35745462b562ffef2d5da6aacb5759aad2d5ed22a4b5614fee2d584bfa8b56154ec2d58b53a0b563d2efcd584cbaf356156edcd58f57a7356135eecd58ef7ac35359ab0bff666ac5bfd19ab0a1f7a6ac5dfd89a9b4d585ffb53562ffe94d5c454b935613fea4d5ed2282dfb89ab0bff426ac5ffdf1ab90d55c6ac79fdb1ab0aa74c6ac5a9dd1ab1e97546ac265d91ab0ab7446ac7abde1ab09af586ac2fbda1ab173f233b643562d5ae0d585ffa8357b48ac0d58bd3a03563f4eff55842bafd5618aedf558bdba7d563f5eef558437abd562c3ecf558f5fa3d57412af755cd4aadd563cbad7558451a5d56143ae7558f51a9d576aaac755861ca1d562d4afb558652aed563feedb558aeea6d5615daeb5585bdaad562ef6cb558fbda2d56c6d6f3558bd5acd5610d6d3558635a4d576fa2e3558beda8d562d76c3558543a0d561976fd558eefaf55617fedd558f9aa75579aaaed558f1fab5563bea9ee4e6aac298d1aabb6557aaac3334de91b5558b56b555614c6955585ffb9557acaaa5558ffbb15562bba85558576be55616f6b9558bbdb65563ef69955b1b5ba5562f56a9558435b255618d68955861abc5576fa2b1558bedb45562d7691558543b85561976a1558eefb0556b6d281558f9abf9568ed2be558f1fb79576caa9e558666bb9563fc6ae5586c1b39563c9e8e558ba4bd9563ff23dbedb2ad5fbc1801d6558492a59562d5ae6558b74a9957b32ac6558576a1956163afa558f4eae956173ada5586cea695708aaea558432aa95616caca558fa4a2956ddbaf2558af5ac9563bd6d2558602a49562f56e2558435a89562dd6c25585cda09562eb6fc558b5daf1561176dc558600a715617feec558f9aab156181acc55bafaa31563bbef455b48fad1563c7ed455c40aa51561b9ee4558b7ca91561562c4558b5082f6308ab09257c2ac298d70ab0bff6c2aeee5530ab08cb742ac2b2d50ab5659642ac7b4d10ab17d3782ac777d60ab1eb3682ac21cd20abb7d1702ac939d40ab2be7602ac9c9d00ab0c7b7fcac21ad7f2b0dab6fcac22ed3f2b1ebb77cac221d5f2b1f3567cada47d1f2b1e3f7bcac77d56f2b62516bcac5fe52f2b15f973cac793d4f2b0dcf63cac360d0f2b91917dcac30943fc5bb958556b6e5612da9b9585ffbae57d62aab958eefb2e576fa28b959273bce564e4eb395863db4e5610d6939586d5b8e561176a3958f5db0e56110e83958f9abf656d23ebd958f1fb76563bea9d95f2cabb6562ee6ad958679b36563da68d958419bd6563f66b59585d9b565657ce9595860298943cb2b092552cac298d8b2b0bff42caf6a55f32b1e4f5ccac360dda89d9958556a66562d5ae9958531aa65617fec99586bda265616f6f1958bbdac6563ef6d195b1b5a46561b56e1958bd5a865610d6c1958635a06576fa2fe958b7dafa562d76de958543a7a561976ee958eefaba56107ace95ab2ca3a57562af695858eada561b3ad69584b6a5a57b52ae6958f27a9a561b06c6958f9aa1a563fc6fa95dc48aea56b7de1e3eed4ac5fe4a4259a9585ffbaa57c12aaa95f14ab2a576fa28a958eefbca57a52ab295861cb6c53a52b0925494ac2ffd7929e2958492a8a5617fec295d2f2a0a56c6d6fc95f64aaf2563feedc958f82a72561472f014f64ac2495592b0bff664ac30e5192bc4957a4ac7be5692b17056a4ac3415292b1e4f724ac373d492b1749616c7125614c6849585ffbe2563f46b895c58ab62563c7e9895dc48ba2563bbea8959273b225618f6889586d5bc256110eb095fc0ab42562d5a909585ffb5053c12bc09504926825617fe0b9ee04ac3595012b0b657f8ac2ffd7e2bf0156f8ac7fdd3e2b0c39778ac2e7d5e2b0bff678aef8551e2bed157b8ac78fd6e2ba7156b8ac218d2e2ba5e5738aedf457629a71585ffb1c57a62a8715b76ebec57fc2abb158eefb6c56acb29b15a6c4bac56181a8f10d58ac5dcd962b378f724862c574bca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc10d853fa04362cfefe0d8f3faf83612fede0d86bfa7836154eee0d8b53ab8363d2ece0d84cba3836196ef60d855bad8363d5ed60d84d7a58363bdee60d85f7a98362e7ec60d8f9faa0330c1b0bff7d06c5ffd741bb20d6d06ef035341b08857506c579d541b1ed76506c28bd141b09af7906ff2d410ddb20d85ffb48362ffe920d864bb88362e6ea20d8557b08363dde820d8f9fbf037f96a09bede06c2ffdb81b17ff4e06c7ffdd81b88a95606e2035981b0a7f4606c59fde81b1e7f5a06c25fda81b0d7f4a06c2a9dc81b16a75206c7a5d881b09974206c32ddf01b0ab75c06c7abdb01b1def4c06c2fbdd01b173f5406c257d901b467705bf62036124af00d85ffac0363ffed00de95aa4037136ae00ddefaa8037b48ac00dda6aa00362dfefff58bd3affd63f4edff5842ba7fd618aeeff58bdbabfd63f5ecff5850fa3fd62c3ef7f58f5fadfd62efed7f58fbfa5fd62ebee7f5d6faa9fd7896ac7f5861aa1fd76fa2fbf58afaaefd63c1adbf585cfa6fd63bbeebf58f1faafd7894acbf58ba4a2fd6c4a2f3f5f53aacfd748f2d3f58f7ca4fd6180ae3f5ad94a8fd62d1ec3f58ffba0fd63cbafdf58f1cbfc537beb1fff6efac30dd3bebc4b576fac57d570e9adf58492b37d617fe8df58fffbd7d7b48ab5f5da6ab57d62dfe95f58bdbb97d63f5ea5f5850fb17d62c3e85f58f5fbe7d62efeb9f58bafb67d7896a99f58afaba7d63c1aa9f585cfb27d63c7e89f58ba4bc7d7d4eab1f5df0ab47d63fee91f58f82b87d7392aa1f58b56b07d617fe81f58f2ebfbd62d46bef58651b7bd62fba9ef58aeebbbd615daaef586bdb3bd616f68ef58bbdbdbd61b56b6f58bd5b5bd610d696f58f2db9bd62db6a6f5863db1bd62eb686f586c3bebd63bd6baf58543b6bd6ddba9af5e6bababd6146aaaf58eefb2bd78eea8af58f59bcbd61366b2f58f69b4bd61ba692f58fd9b8bd614e6a2f58b79b0bd63c9682f58fe5bf3d62e56bcf58b55b73d62be69cf5e7babb3d61b9eacf58698b33d7e9ea8cf5ce08bddd3e9eb08715a7ac31c5a9eb0c634a7ac298dc9eb0bff527ac2b1589ebdf75427ac2825f1eb3b3d5c7ac5825b1eb1e4d4c7ac5b35d1eb1e59547ac23c591eb1fe3447ac2265e1eb1f89587ac204da1eb0dbd487ac34f5c1eb0d91507ac2b8d81eb168f407ac2e65feeb17435fbac2295df21df758492a7dd614c6ef758f66abdd63c4a302ae7bac24951eeb9c1141ba7ddd6124ab7758531b5dd63eca9775b99ab9dd63fc6a7758b668cfab8eeb092543bac2ffdf6eb45395dbad8945b6eb0dcf4dbac7fe5d6eb1e4f55baf0dd596eb1fa545bac5995e6eb1fe959bac5865a6eb69cb49bac21e5c6eb083151bac7d441361c3758492a0dd614c6fd75cebaaf5d63fc6dd75b99a9e6033aeb092576bac5b355aeb0c2519f5735d6124a8d7585ffbd5d72ceab575a29cb55d6c4a2957586e7b95d63ff2a5758f27b15d7dcea8575f0babe5d63e16b9758645b65d63da699758be9ba5d62da6a9758659b25d618a289758428bc5d7fc62b1758b47b45d6147291758fe293f2bc2eb080150bac2ab582eb0a5540bac5955fceb17155f3ac7c55bceb17e54f3ac7f947db5ee758fd9ab9d610e6ce758f69a39d62fa6f6758f99ad9d63e16d67585e9a1e432ceb1eb3733ac36cd4ceb0bb3633ac7b4d0ceb17d37d3ac20cd74eb16d36d3ac32cd34eb0a8b43c87a9d6124aaa758b56b29d614c68a7585ffbc9d62fb2b275841cb49d6187292758652b89d62d1ea2758ffbb09d6c4a282758f82bf1d7e02abc75e252b71d619469c758beebb1d62bbaac758eefb31d615da8c7585bdbd1d62ef6b4758bd5b51d610d6947586c3b91d6150ea47586deb11d63fc684758b66be1d62c4a33eadc3ac2005b0eb09254c3ac2ab5d0eb0bff543ac7ffd90eb88a9443ac3325e0eb0ac9583ac5b25a0eb0847483ac291dc0eb0d67503ac5d9d80eb16d7403ac7b5dff6b0bd75fdac30ddbf6b0b374fdac5cdddf6b1eb757dac2edd9f6b160147dac59ddef6b0b355bdaf3125af6b1fd74bdac58ddcf6b174953dac28d58f6bfdb543dae0ed5f76b17575ddac7c15b76b1fdd4ddac34e5d76b775b55dac2495976b16ad45dac77ede76b0dab59dac35eda76b0cbd49dad0f75c76b1f8551dac2e95876b6b6d141060ed61872cdb4fedac24957b6b0b656edac7d253b6b6efd76dac78b55b6b3b3d3960736d63ffe8db58602bd6d63dd2b5b5bffab56d63ee695b58479b96d619e6a5b5854cb16d61ba685b58be9be6d61066b9b58599b66d6196699b585d9ba6d618a2a9b58fd8b26d615a21fe0c4dac5e85e36bb4b558dafaad5a36bbcb548dac57d5c36bf00950daf6785836b0bff40dae1f55fd6b0b355f5ae32d5bd6b88a94f5ae5ad5dd6ba311575ac22159d6b0ac7475ac36bded6b1e6f5b5ad18f5ad6b1fdd4a4465ad6124ae6b5c454a9ad61b8ec6b58517a1ad62fdefab58b8faead6ec1adab58feea6ad61a7264fef55ac7ffd556b0d5f655ac785d156b0c37795ac34bd656b176f418874ad617fe92b58b2bb8ad610eea2b58637b0ad6123e82b58f7fbf2d74622da44de5af12d5b96b17a14e5aed2d5d96b97d5565ac325d996b1737465ac2abde96b1eef51886d2d6147ad4b585cba52d63d6ee4b585d7a92d63fde8310e25ac2ffd096bd8b57c5ac7add716bda450fbf762d6124a98b585ffba2d71152a8b5e79ab22d6199288b58523bc2d62eceb0b58f6bb42d617ae90b58b9bb82d6176ea0b58b3bb02d7adaa80b5859abfcd6c6d6bf35a70fb7cd74bca9f35b960bbcd610c6af3584b29dd6b9e6b0925479ac5ab5ee6b0a635b9ac2ffdae6bda454b9aed355ce6b16ff539ac5e9d8e6b1fa7439ac215df66b0c575d9ac5eddb66b1faf4d9ac21bdd66b0a1f559ac587d966b1ebf459ac26fde66b177f599af5b55a66bf035499ac30d5c66bb7d1519ac2e7d866b1ddf419aff8d5fa6b17d95e9ac20e5ba6b0c394e9ac5a95da6b0ca5569ac5a3d9a6b1ff7469ac7c15ea6ba2e55a9ac5f75aa6b15dd4a9ac2bb5ca6b0d7b529ac5ded8a6b) (ReplayFast.packedGroup 0 0xf10d85ffac4362ffed10d8fffa44371152e10dc306a84374822)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 118 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 118) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 63 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 118)) (b8 : f 8 = true) (b12 : f 12 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b76 : f 76 = false) (b87 : f 87 = true) (b100 : f 100 = false) (b106 : f 106 = false) (b118 : f 118 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 65, 85, 152, 175, 200, 212, 237] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| pos 100 ||| pos 106 ||| neg 118).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 152 ||| 2 ^ 175 ||| 2 ^ 200 ||| 2 ^ 212 ||| 2 ^ 237).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h237 : (2 ^ 237 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h65, h85, h152, h175, h200, h212, h237]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 237/2=118 by decide, show 237%2=1 by decide] at ek; simp [b118] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b118 : CertH5.Sinz.extAssign p w 118 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b42 b76 b87 b100 b106 b118
