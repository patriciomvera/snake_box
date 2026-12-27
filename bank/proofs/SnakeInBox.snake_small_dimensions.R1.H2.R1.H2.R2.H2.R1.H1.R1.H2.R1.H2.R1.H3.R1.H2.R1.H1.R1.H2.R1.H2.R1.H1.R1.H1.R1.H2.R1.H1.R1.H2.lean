import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 1275158531) (leaf 2348900355))) (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))))) (.fork (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (.fork (leaf 9866109059) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90718904295555) (leaf 90719709601923)) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 118482109776551452418818180)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (.fork (leaf 24740957888517) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (.fork (leaf 112711552868493) (leaf 43432789794823)) (.fork (leaf 43433863667727) (.fork (leaf 81605370651179753903570950) (leaf 87420906365063)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 113811198828687) (leaf 79724190736521)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 83418980840616371454885892) (leaf 122108149311589196837830788))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 84023517546408279781031942) (leaf 118208171532423))) (.fork (.fork (leaf 122712686017380005652349062) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 26)) (.fork (leaf 154) (leaf 2080612379))) (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 2080595979) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 14698127515)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 121506572230797) (leaf 1302559))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 125132013540254747425161358) (leaf 53330676293663))) (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (leaf 1351717)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528088969221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 125905424130181))) (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160255335989672951942)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104984289417) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 33538124898341)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304812884139)) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 1499191) (leaf 65424633159703)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 136902151184553)) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 64)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 8657575997) (leaf 4362543153)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (.fork (leaf 17248559289) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 117111747289221) (leaf 1630279))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217785703672605851654)) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 57729796874249) (leaf 99135754527527676485877828))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 128106595147913) (leaf 128106595131529)) (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 100344827939109294114947140)) (.fork (leaf 100344827885064449117683724) (leaf 130305886871693))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))))) (.fork (.fork (.fork (leaf 1695823) (leaf 131406606491851)) (.fork (leaf 131405532717199) (leaf 139639713815582235803861190))) (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 53331750412361)) (.fork (leaf 53331750395977) (leaf 101553901283135817486237712))) (.fork (.fork (leaf 114912858317001) (leaf 132505178595533)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 132505178579089)) (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 64327672045589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (leaf 52232641470487)) (.fork (leaf 65427317907527) (leaf 52232641372183))) (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 142057860602721072089546950)))))) (.fork (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (.fork (leaf 1777753) (leaf 53332287348761)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 136903762043093)))) (.fork (.fork (leaf 136903762043081) (leaf 136903762026697)) (.fork (leaf 142662397308512430458568856) (.fork (leaf 142662397308512430458470552) (leaf 1794139))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749))))) (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 1826911) (leaf 53332690001999)))))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 1843297))))) (.fork (.fork (.fork (leaf 53332690051153) (leaf 70925010280529)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))))) (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))))) (.fork (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (leaf 16309379299))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 130307766132963)) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 131407277777123) (leaf 128108608643271))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108807751488355205487820840) (leaf 136905372803303)) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (.fork (leaf 128108608430249) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 147498100627510491568734376)))) (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 110016824881924623630630988)) (.fork (leaf 110016382146554406048989228) (.fork (leaf 139104396091621) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 1957999) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 140203907735783))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 132507192107217)) (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 141303419314385))))) (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))))) (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (leaf 2007157))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 66528306045013) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 136905641205973) (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 69826975031351)) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 136905775440087) (.fork (leaf 151729562424653919393988822) (leaf 151729562420147570182111414))))) (.fork (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (.fork (leaf 8389615723) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 16980599027) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067180253) (leaf 2089087))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241))))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 141304358969537)) (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273)))) (.fork (.fork (leaf 141303956250817) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (leaf 4243741))) (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4227373) (leaf 4243757))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4292911)) (.fork (leaf 4210995) (leaf 4210999))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4358465) (leaf 4227397))) (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (leaf 4211019))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4211031) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (leaf 4276579))) (.fork (.fork (leaf 4358499) (leaf 4276585)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (leaf 4227449))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (leaf 4243837))) (.fork (.fork (leaf 4292989) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4424081) (leaf 4456849)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4424085))) (.fork (.fork (leaf 4456855) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4407711)) (.fork (leaf 4456863) (leaf 4522399))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4456871) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4407723))) (.fork (.fork (leaf 4440491) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4555183) (leaf 4407731)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4424129) (.fork (leaf 4522433) (leaf 4424137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (leaf 4440523))) (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4538829))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 4473299)))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424153)))))) (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249)))) (.fork (.fork (leaf 4424181) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4407803)) (.fork (leaf 4440571) (leaf 4489723))) (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (leaf 11274616843))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))))) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 483339) (leaf 1531915))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 14228217940) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 876555) (leaf 1925131))) (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11274616851)))))) (.fork (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (leaf 11677319187))) (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228283476) (leaf 14362001427)) (.fork (leaf 14362501206) (leaf 745491))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))))) (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 11274616867)) (.fork (leaf 11275624488) (leaf 11543085091))) (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14228414548) (leaf 14362632278))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 98967321215016) (leaf 11274772520))) (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))))) (.fork (.fork (.fork (leaf 116559507521576) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 117659287601196))))) (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 13087653934)) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (.fork (leaf 14698266670) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 15772057652))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (.fork (leaf 12214296630) (leaf 109963377180726)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 14228611156) (leaf 14362828886)))))) (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 876603) (leaf 1925179))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 14362894422) (leaf 745539))) (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))))) (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 112163608428616)) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))) (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (leaf 117661971955796))) (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 16309190740) (leaf 14698594390)) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 16309207126)))) (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))))) (.fork (.fork (.fork (.fork (leaf 16107921520) (leaf 942171)) (.fork (leaf 1990747) (leaf 1794163))) (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (leaf 136355548954736)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe7b06898e2a615d60e069454c5f346852362905fd87fec100e176b057585bac18f60afb052d82ba454c2175d047682c743eaa09829094c318c1ca60853053a4d8a63f462c210561831ec2ed6099b0fcd82ca415d1342986008f72458420c7b0bb585fac3f3608fb05748a98413421f5505a88286413053dc985fd8201c2ed616eb05b5831ec4d9131c98fd9827c243930a71063182834121a09349364c296c4ee13ac9863887ecc12e6308904f84f3263dfa0b1d05744d3262f9a1f9b05fd8952415d22a610bd1823746c013749867c8374c10660bd3061987c2c10d62e8896a4c2c74165135498b7e824624a93177b047d82fec11061fa3056187bf25c932471057d4d92618020b9904d08266254930d051924c2f4c3e1522498fc082f4c1ba52c498be687e8c2f462e2105618301c11da176b046e87e6c54c1278985e687d2c185616d504d685c9448812d898f718c28417952589857987bcc17a60c330fd58322c5d1324b106824da263ffe0867065e83a5a55131fff1644827dc117a17769644c7ffc197a16bd0faf4e22615d60e7a9444c2d8419813089872683122411308010fd0829843f01370986198302a4e1309cd07268b82256130c63063d839ec5382176b057582fec1c0e17a30fd18348c62813e0985ee8dfc25c130dcd1af0827324c132c2107414e82611f60afb0bb582bac180e1ffb17104d0261d061f7d15c04e02614e20c630706824343f693ff18b758201a5fe30bd9067c4dfc63dba09ac93f8c31c419f20863045c832e449c13df1845c834125be31fd30ff94d7c616aa377092f8c352419f139f18be682f941bca082504d2823b25de30c01067085d8419813af186458341255e30ea50b724cbc618e2086305c4825343f621ee3185083aca51e31f1d04764c3c611d61f5a9078c5dac11753f7185aa8e9c46ee30ea506f249dc654c220b105744adc6174a08ec99b8ca1c415f52371855c8224a7ae3080105e6839143da925718fed830ec2ed60aeb060382bec60e12e7185f28f984184a0cc09d38c7f6c1876176b05758301c15f621809a38c22c43f0124718575830ea70e30b59057c4a1c615d60c5a9838c260c47020e829fd8c5f3454c20ae914d88aac42eba09e5044e823b27b630af90ba483a4411a125b18b7a82f1417c929b186008a98415d22ab104f285e54144209a106604aac6180217cd04d28369411da0e290660492c619f208630ba987d4c3dc520b1860085f3414520c29047685ea419812b31860082b843ec20cc09e98c2f343ffe084b069585d9412ca1eed041e484c6179a08630496834b43dc526318bbb832f415bd2a318400833e4179a1fff0fc282114168e1f47057387b9c1bae0caf048f85c7c3e3e0a9f04cf8367c1a922d1112a88a3441b9a09cd11688bb4412ca38d104f74bb462f160c4b05e9828cc3f660bb310c848b4619f20bd90fec835dc197a1f9e9c68c9d44180128d1860087f2c1866084b04b2827bc4ea3230104bd827ac19c217610f75833025aa30b6b0bb5837aa4aa30c01067c82be416b2249104f7825942f16084b062582f4c18660a330fd987f2c17660dcd04e68864417b21fd906bb87e7c11c20b6104e98330416d60ceb0f7585dac15d609eb047d8381c12f6349090c8c31c410e21fb1058489a46171209f09d48c31c410c60e4d05268f24613e20e8d0f714d2463eaa21809248c300419c21761066082dac19d61eeb0bb582bac13d608fb0703825ec780225e09688c300419f20af9043182d4c2ea61f53046987b8c3f3e1fab05e985e2c12ca09ef045e82d6419c21761056a8330460230b6b067587bac2ed60aeb04f5823ec1c0e097b10c048f861a7a0c3d04764b78612f608ec9af0c293445c125e185aa8860273c31eeb190082dac19d6176b057582fec1c0e2e209d70c3134109a22e09970c35641aed22e186388218c151a0c8d1270c27c43dc60a730499829aa41c31f1105044fd8616aa09ee97b0c2be42f9a0d59153082ba41d060e291d304f58619f208630bec882843fba0ea318b0c2c4c42c30d930f714f9862f9a0de505f287e947c413a618bae823b254c30af906ac833a244c30de505f283a0c13060b5d068e823b250c3176b047d4c18611f60afb0bb582bac18f60c070ffd89f0257430c71043185e2c10960bd3061987ecc3f561fcb155083734139a2ea1844687c344d4309f104a687b8a55430c71067c83924129209f09650c29343dc534a18b8683734182a3b810be54c28617a61faa9050c33e42fb21fdd07328268c76430c4b1590c28cc17553321866587f4c2f953d218fc587f4c199535218bb58301a4a430b4d05244e4862f9a1fa30bd182b0c6e813e218412823b25c4317cd063187e8c2f460cc30561899041a253c219de08318a584317cd0fd185e8c158625409410c341418f209f09010c28241982171b0575833aa4f833b4106314ef0611f60afb0bb582bac180e1ffb0fd185e8c19862f4094e0c318c18f60e7b0bb582bac11f60bfb07038220c3f4617a306618cd0259830c63047d82bec2ed60aeb063d8301c3ff6394097a0c348c1a2537418591823b24e831ee906cc4ed062f46234119a0c214c1a2523418be687e8c2f4608c312a0c357411d939418fd18850462830c930689485062f9a1fa30bd1824744c83092304764e9061a36171b0bb582bac11f60e7b17408260a48830863056587eac136a2041842687b8a7f031fd30665830d26f031ee9047e823b277031fd306a54ae06100608ec99c0c2e4413e123818be68318c3efa0cfd1f004960614361f509cc0c260c71020e8298c0c7e441411218184c183a0c5d0308030be68318c11da177d05018344a45030a03067e8344a59030cf90bdc87ca4153138818be68318c18060e03047685df41a2537018be68260c1d0608fd0601823b2460317cd059e828f411d935018be68318c13060e83047e82bf47c0308ed0ffe8344a6c030c010be6830a4145238009900c27ac12f522018619831ca78030af9063182b4c3da60d129c00c23b41982300184bd827ac3dd5) (ReplayFast.packedGroup 6 0x2ee91534480d614e20af9068d88ba46da927d5860085f342fd608fb0fa883a0c15063655060e8328411da23d9101c487561d660bcb176acb4941b9936d5860082dac1cb60cdb066087ba46c913cd58638833e418b23295178a827c251ab0903072885d442fd6176b1baac396c19b61ee905cc4ad5614e20af905a485d2414112d55868d87c6c2ed616eb0bad82d6c13d20b189f2ac7ecc17a624a49b2ac300419822d510f704a95614a20a08992ac200414aa2f389e2ac2be42fd60c1b0bb585bac180e17db17324815618e20cf90431835a4652a16f30f79827cc13e21fd30619828cc1a160c8b0fe582ecc1a0a1fb1075c82e243e261ecc9d4ac216418b21ff6994ac31c419f20d690f79827cc18660a33064582ecc1a0a0d0904384bc5618e20cf9062c835a42de61ef304f987f4c18660a330f658322c3f960bb3068287ec45e320cb905c4827343d9a0a5504c64885618020deb19b28d992682b08010638833e4179a24a505e98374c3f660d6b0fc0827c43fa2087106d982ecc7b4a0c33051987e74173a1fcb04f987b341ad20e8d04fc87e4c42612ae599528300265cb17cd0f5e823b440d20d7a9a72c7f443e621f809c72c2f4c51cb0eb304384c3963eaa0e51048182a0c7332179893b2c7ffc105d3b65840088d94180133658fe087b8246cb0931045087ec43dc20eb305608892252cb09e9068c4c5961caa09cc90b2c2004564a0cf89732cf0042f0936658600837ac2eb61ee1041085c6244cb176b0bf54f19611d61fea9632c2f2c7af2246585e9830aa70cb080106e08371260cb0c55069285d927f4b0dc505b24be96100209c106e0825a416ca33a586f9824cc14953da58400833e413660bb30fe9828cc2ee609f30625835a412d20b65062c82f04105132a5865087ea2454b0ab10fd84f29614aa1ece9652c318c780225a89252c20045e4a0cf89452c200419f21fab05e98bc961d660b730579821c4564b0d6904b48270418b208289692c86441399352587518268c724b0dc31492c350c3dc531259e0088602424b17cd063187ef410fa0c829312c212c57420c330fe583734139a0c8d16e24d09610020c7105e68ade4557217650fb287e74158a0ea3195c85eac15a223c5849985ecc10e12dc5843185e2c3f160c4b05e987f4c14661fab065582eac3dc61f4314024ab1610020c71057c82f343ffe0e8104c0827841bc20be10bf087f84190e0e470ba387f1c1c4e0b27045385c042ee23a7905ac822d4708a09cd05e587f2c17a60c3306158212c1b562b3904d685b742eca1f9d15bc83a8a708b0bcd043185e34750a16dd06ee826b418560e2b05e9830cc179608ab0755821ac1b9a170d064687b8c1b262b790fa182a8a6d0b0c0104708a222750b0bcd04318c014460a2b390bb2826b418560a2b071582f4c3fa60c3305e582e2c10d60dcd05528cc16191a2ca09182c2f3410c6178b0fc58212c18960bd30fe9830cc14660c2b0fd58352c3f960bab04d683734198a0c8d050a87b8c1bda280586c98328a600b0c9d17fc8ade455712ff985e685f3410c60c630bb28389418ba1f9d05ce834943eaa2b79075183aac17a6080b04e5835341d261793074c85e1c12060e510bca8dea411760cbb047685dac11d608fb05038f0041a26177d05414ade63fb20cf899bcc2a34191a3e789ebcc2004179a0bcb0fe582f4c18660dd304258c2e27cf30c71043187ecc3f5626a09d3cc2004179a0a810740826041b8e2db91bdc8ace4135a23390b6e823143ec92fb9844987b8a6f7308630615838ac17a60c3305e5821ac7d712db9843185e2c10960bd3061987eac3f963eb986e6827346d730c8d102049ae61b9a3ae104e64aae66cb20862995cc2004179a08a50fce87e0449730ea306e982f4c1d5530b9959c826b42dba2f398bb287d94114a0ac50fc04ace6198a0ddd0fb248ce6179a09ad0b6e85c943f8617650bc58212c17a60c3313c487f2c191a0dcc9d1cc331452b12a39840082f342e1a08c51a5083734148a17e505e582f4c1c952039853d839ec11d60aeb056d8356c7a312bd9867c87f641c5d23d98be68281c1c0e0907047582bac2dd60adb073d82d6c6f020d989b6cc31c410c60c2b071582f4c18660bcb0639821ac49b30dcd04e682a34191a26a0906cc20041d66178b05e587ec412ca270906e682734164221910552821cc72b31fd305c54a56619f208630469837743eca36598bc58212c18960bd30619828cc3f561fcb05d583734139a0ea306468858240b30cf5057a82b7a5f330a71057c8318c15fa0d130fbc85e1413720c190504825441731399993b4823ea53330ceb18ccce2a47801219986fc85fe41c0a24b11ba487eac14d60bd3049983acc59330a73178c4d26617961fcb05e9830cc1ba61fb306d98bc6610020c71043887ec410620c311c0c48c66123a08ec9e8cc300415f20c63065087c8454d20d990fbc883a43dd12e198b90835a26c330d9106988eb2274332ff1053b4a8661a420d68990cc27c43dc60eb9073c8341268333b6905794906614920a089c0cc7e041a6209f0980cc2f3456d20b689ff4c2c6c3e3608eb0b7582b6c16b6274099f4c2b6c54d123e9840082f34199225e89af4c28c410e125e9840082f3411920c69062b487a612060d5506414bba615b608eb050349ba61a2608ed1c448381a65d30903153448ba62ef20a089e74c7f6c2ed60c7b06038f0044ae128e98683827ac113520e9857e8344a7ed31edb04ed87d643db127698bb58336a76d30bd30fd94ada672d20bdd04d648da6179a086306de82ef4182a0bde9cb4c2f3416d20d9d0634485a610d624b09f34c2be418720ae913e08ffc414b52a69860087c84194217989e34c2f1455e12c698fed83a943dc924699af88fea46be231a91fb8481a62ed60c7a9fd4c7f6c6a423c009bd4c29ec1cf608eb0575832ec12761fe506ca4b6a6167608eb067d496a61a260a0305414a6a66a420bfa98d4c31ec2ed61fda9f54c2f4c3f5624b09b54c31241cf21ee29d54c318c3f4617a316108330c10a6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ecd1811c21344549202385e6826b418560bd3075983aac13463f5d0fea821c27b870bcd055683ab43e4e099712f64a70e79fa2ec30f938265c72f92ec38400831c4179a3b43056887b441202348304d582eac3fa60a330bb98332c13e60b691641828d4103a08289da1c200418e20bcd04318e20c13020e010b80835c469060eab04d5836ac175617ab05e987f4c18660a330499823cc3e960c2b0fd585dcc1a160ccb064587f2c13e617b305b4835a4590621830f8687b8c79060cf9075c8341414f2087906d44860e179a1ecd1141826b4103a08350f6a832d43f61228385e68f20e3f9a08289641c2d0c1051348384d182d0c6e79388385e68aaf456060bd3057983aac1ad20ea3042e8c7725607086306e987ecc3e961fab19fe8c40c134632fd14924c40e100209ab06d582eac3fa60c3305198332c3f9609f30f6682da41ad230030fc0826a453b9300384008218c13820bc1061a838d43daa0d4310204cff618e20cf90431822343e1a09f10f71839e465fa09ab06d587f4c18660d0b064583ae41a0932fd87518370c63b93cfd867c8218c1b6e23e9057985bcc3de609f305e987f4c18660a330fd58342c19161fcb05d583a8c13460d431fee4e5f610020bcd155e8d7741a5a315d05b4835a410ba09a90bce83a8c1d5609ab06d582f4c3fa60c3306e987ecc3e961fab066587f2c3f0209c105e08a6f43d9a0c35071a87b541a86382c94dec31c419f2088d0f868f7d413e22131073c898b2557b080105e68267c16020a2d1b9e826ac17561fd3051985dcc13e62f3d841482da26e7b0cf9043183a8c13460d431d1e820a416d20af30b7987bcc17a61fd3061987eac1a160c8b0fe58ff72747b0cf9043182dcc2ee61f7305e987f4c18661fab044585f2c16163fdd8f7182e4c1b260d050f66822341d7133dd840e87f247bbb0b650b9087e026bbb0bcd14ee830b46cd929dd94768c77618e20cf905e68218c13463f5d05a18350c111a09ad0615838ac17a60c33048587c2c18e6086b190c4fd76179a086307518268c16860d4304d6830ac1c560bd3061982f2c10d621610f664c57613e6225d05198350c175609a2932ec2f341ad2211d042e892e244bb08630579827cc17a60a330fd582eac3dc60dc307514fe76164a176497cec32443f220cc093cec231469413b9d85e48244416d217e916f885bca5b3b0d1b143085c6c11360aeb04f5839ec1a0e3c9c974ec341c60e1369d8bb58301c69213a9d8b86829541b99329d8bc285dac17b53c9d91808c1c2593b0b6b0f7585dac13d608fb04bd88c0413053f1d8648823ac3ed60cc0938ec2f3415e609f305e9828cc18560bab1dfa826b24a3b0b430be48a4761346314d05b44847667da08009f0ec2004179a0eb30579892944ada1fb1043882da4135a0d2104e08e07612561f810499838ca403b0af304f982f4c14660dd30fd982ecc5e3133ed85b4835a4179209a90fc04d7b63f3a0b6492f6c34b46cd939ed85e9830cc18561ef306d58bbb6135a316d06b449bb618e20863040683034127e1ecd05a18a3343f9524ed85a18268c51db0eab0bd582f4c12660dd30fd98d8b24edb366d12b682f4c1ba61fb3178c85ecc475a33b492b6c2f341d5624a518b6c21741d45216d8f66826b45cdb246505e54d9b6179a206d05e983acc1d563bf504d6838ac12560c330499831cc1c662f189036c2f341ba61fb306158bc64135a17b31dfa88eb6126617aa9ed6cc7d42f992dad840082f3411920cc9066b824dc3e6e0db7043b830dc12d20af30f79827cc17a60c33051987f2c17660bab04388268c10620d430fea8dcb67cf21ecc9396c300414e217510fa883a44114224189696c20043f020bc904e082a3c1b1e208d0bc74f8b619060c9511164d8b62f662f189316c218c3f560d6b0fc987b8a445b0a710fa682454162a0a8905c64e0b6109a21309416c240c1b31302d97f88ade42fed3fcd863882f341712094d0fd885ecc126617ab1dfa82a8c13460e9d07114e73612060b9894e6c26443e2931cd875982ecc17a60a330615827cc60313acd9100838aa559b17cd06318280c100626e89666c2c64781a09829266c30ac796a0e2a9466c30cc1b5609a29066c29c418c60991066a8260c11f60cfb0bb5823ac1a360b3b15aa828341a1a171494a6c25843f01314d9590827ca429b17511f26c7bec13d60a1a9b26c33e44c9b0d491c264e93610aa080307414c936180217cd04a282d141629344d8538820246519384d85e68218c1ac2204d995a8fe3643ea09b306d982ecc2f661fd30619828cc12660cab0fe58312c2f560dcd0fb28268c162617ed0fa14da3619aa09910b8a4ea3613220b189546cda144ee1328d8600829c410220a11060482a9c16323c011a9085d6a411b0bcd043883acc176617b305e9828cc12660c2b062585eac135a16dd0bb287e741d45310d863d825ec2ed609eb0fcd87bac6d0a0ae89506c2f3410c61f830f6a4f03661e20cfa9606c2004656a2bb50fd84e0361b9a09cd135c8cde417a620d897fac37347bea09cc93fac5f541b993bf585e68218c1706178305514f7d6111a1f0d1f3c4d7d616120a3092fac3ad4156139f58625828cc176531f59e7a823b243eb36f51f7ac5d945f6a1f649b7ac5e2c10960bd3061987ecc3f962ed49e7ac31ec1cf6176b0575823ec1c0e3c010541483d610020c7105e6826b418560a2b0715824ac17a61fd30619824cc1d660e8b0bc582e2c18e60e33043887ec45e3221d5052a8315470ca0b65059087e04154a1fd1143ac5cc413e1307585e68360c11fe09ac97dac200410e21fb106e08aed616421f8099dac2f341d46085d0fce8f6926b6b0a55195a8c954536b178b04258312c17a60c33051987ecc3f960bb3176a4cad61ba608331e5ac2f4c18660c7310ea492d615f20b8515aa8346c2e36176b0575823ec1cf63d35066a85bf412060a829e9ac5f342fbe17ef061f823b43eaa0903047e82a0a7c6b09910b7e85c626c6b28d5057c83a44192220350bb585fac4faa1f510f828f0046caa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29649c1dc200419f217d90fee87d9417820b689bedc33e42f723df29dedcf56c55563edb1aed87ecc53b6279a9aedcad6c69b61fab14edc2b1417a6178b0fb24fb6e179a0bcb0fe582f4c18660dd3042588b6e64aa1f650662826b269b7080115ad87eac10d60bd3061982bcc1d16178b04198a56c3f012b5b86388218c496224d89eadc38ac6db2355b8619885a24ab70c7117508218a52b708010638833e4179a08630fb285d94114a172106b4839a4180a081d04e683734135a0e2b1b6c830cc1b8a086b17504de6e129a09f093cdc2004179a1fb3063982f4c18660af30bc5820cc1c561f81155587d942eca08a50b908fdaa4d37080117f58dbac5636249b148d87ecc61360c72924dc20043f56086b184dc2f4c1866178b0419838ac3f022aab1fce4ac6e6436291b0fd5821ac17a60c330bc5838ac4235291b92588d86c1b99211b95558e86c138a1f649b0dc92c4752209cc9d0dc2f3455563aaa990dc2f343f660c7305e9830cc2f160e2b155587d9460ca09c504d64bfae10020bcd05e587f2c17a60c3306e9830ac10962aab0fb285d9460ca0b2510f5c26b4138a1f809775cee043f1536eb86388218c101a0c0d0b664cbae17820c33042587d9259d70c71043182034181a09bf0b668b9b455553f6b84d6820741cd1376b96f98a52c1d06272b18384cdae19f208d314d58341464920c2a92b5c7bac64022eca94b5c20042eca1f650b9087b143f01366b84388e7d416c93a6b840085c841a420b651cfa87ec258d71fb104388348413821f809435c3acc1d16178b04388e1943ec937ab84f9837cc1466093305d98292c7de93dab85e682bcc2f1625ab85b4820743ec929ab9f0482f3263572aab0fb2486ae3dea3c2115848e4846d3a0bfa9d55cc19413592aab9d9582f3265570eb30bc58fbd279570bcb199587f2a6957378b13258bbc27157170d041a4a2ae1ad233a50bb2482ae52962df307418d4044e5729a91d544ecae2fba09dd04d64ccae17a60c3306e9836cc6855352b96ce894ae6b96392b8bf58286c2ed609eb063d8301c3df630709315c31c41ba6083305e9830cc1d660c7317e54d0ae100208710fd8830c468e1302b865885b6240570c011de5829c25f9708710fd885cc446a53bcb95aa823443ea20c51052888384198135cb8600829c456aa3db1046887d445f3a0a089765c2dac19d6176b0575823ec1c0e30709165c31ec2ed62ccb847d8d32e1d0633f304c14e32e180217cd047d82bec2ed60aeb05b5831ec18760be506f285f143f8a08ed0fd2833024a970e8311408260a52973b8b06314c52e3e6e0db719d988fa25c970bd307054d92e409617cc9325c5f3416d61eeb164e85dac13d608fb05fd825ec1d061fa317c585e8a40970e8304c18be2e1aba23189bc5c318c7d163b8b863d839ec2ed60aeb047d82fec1c0e0e8304c187e8c2f460c9319a04fa2e2f9a270b0bb58301c49161ffb040382bac2dd60afb051d8898249171fa30bd189f047e162e4907414fc2e2f9a0be51a85837924e1717cd0fed82fec17ca0de50fd185e8c6a17171d0fae823b272170e831df98260a62172df307418eaa417f6176b063d8301c43012a0b847d82bec2ed60aeb1605c31ec1876380a9205c5cc43f61380b97388300250170c4d05da4c02e1d062c21040385bac14762ef11cf84efce15fa08fd15664cfce19fa1f7d15664f7ce3e52089896f9cb304741230611e7a4e7ce2f920b6894f9c2f3410c60b1304a1885b25de70801063883aac2f560bd304998374c3f6617b304f8821c43f6228f38fe88d1c261e70bcd043182bcc13e60bd30519830ac3f560bab0f718268c1d4609430fe1826b272e708630f7187eac17a608ab07558d9ce3e8609a29339c2da42f922c729539c7b341d46178d04e18354a58e7080105e682da41ad20bc90654822a457653fb3841987bcc1c560b690be488eca5767381d04d64cece4b120cf891d9c2f34423a09ac96d9c200419f20bcd043187ffc5386251d1ee18d8cc11920ac904438340447d20af30b7987bcc13e60bd30fe9830cc14661fab0b9987fcc2e560c8b0fe582eac1d4609a306a187b8c17260d93068287b341172170d06be85c442fd136338400831c4179a27d305c082b4451ca0bd30615826b462ba0d69042e8a38c1d453fd385e682f2c73da1fca93e9c2004179a08631cd182114188a0e4505a383204165a30e306a18b44c6f263d531c6987b3417961fcb05e9830cc3f560dab0f7182e4c1d4538d386388218c2f261ee30fd5829ac17a609330465829cc186a23538418827c27aa70cf904318b14c3d9a365307518364c3dc627f1152487eaa6ca70cf90755836ac17a60c331f3c8322c7be12c538638833e41796082b05e9824cc3f660a8b1ef8827c26f270c71067c8218c1ce22713178982f4c11e6080b0fd58f9e43dc61ecd0fe5820ac1866093306d987bcc1b560a8b05b4835a41d460d0504c985f0c1bd21fb106d48262419312f1385e58cbc43d9927138638833e410c60849073c8b6243d992d138431822342e1a1fd5170987b8c71ca1faa9f09c31e41b512e1386388218c51c60ea306c982e4c132617c31c09827c471ca1fb29c09cc04c7fc60d689809c9f8c16d23fe384f9828cc1766087093f1ce39419f208f30405836a453c60d050645830cc1b66087094f1c31c43ffe0de9064c8262417221fb106d982ecc18660a330ba587f2c189609cd05b28395251c723c50bd54c38e18e20cf9043187ffc13460eab04d5836ac175617ab05e987f4c18660a33049987ecc11e6080b0fd58332c1916174b0fe5827cc189617b3041a82da41ad20b65044687c342e1a3df504f887b8c139a0e790fd8834141662098906f4836a419320dfd072a4e68e10020c71067c82f3410c61fff10118c5741ad2265d042e83aa42f3a0ca904d4837842fc21771075183aac13560dab0bd582f4c3fa60c33049982acc2e161fab06b587fcc2e560c8b0fe585ecc78460a63141185c341afa1fe90b7c8c08c3f253c23867c8218c3dc60979065c834125047) (ReplayFast.packedGroup 6 0x17fd13164dabe18e20cf9043187ffc3d9a0b8904f8820c41a1209090ba18341417d2179305be8bee25e5f0c710584827c42e620aa516a74ccbe10020bcd04318a73c19920db70680822041c5a172d12f4821dc15e616f30f79827cc1be61fdd16d982f4c3fa60c330519824cc1b161fab04c587f2c17560a4b06e28268c1d460b65055282f0c156a1ee3058987b32539f38b71847838ba439f0c71057987bcc13e60bd30619828cc3f661fcb05d98b33e3d9a08710fd887f444d2128cf840082f343f020dd305e983acc15e60e8b0bc5821c41ad20c5d16a7cb0ec16c9354f8615838ac12560bd30619824cc11660eb30639838cc749f0c7104388bc646be9224f840082f3415e60e8b0bc5835a413520d210490894dc135a0a2b071587f4c18660d730639821ac631d2d8f867c87ee47c25258f863882c242e1217c098c7c31c419f208630466822343e1a36a904f84aa3e2f2632949947c8dc419f1228f8638833e410c61ee304c682e4c3e120d049847c2004179a1fdd16d98e7dc5bee3e0f05b4835a43fda1fc904d183aac17560bd305198374c18963ddc9f07c31c419f20863057985bcc3de609f305e987f4c18660a330fd587b2c19161fcb05d58268c1d4609430f718364c17261ecd068287c2413192df785e6820742fda291c9cfbc2f347fa6397706b48eddc65ee09a9129b826b448ca0e8a997bc2004179a37b70fc08374c1c660bd3049983a2c1d56092b06e283a8c6bda09ac9dbbc2f342f160c4b05e9828cc18560bab18b6826b272ef0c71067c8218c15e61ef304f989c7417a60c3305198897413960c8b05d58298c134630f3143bc5c4c16260d050f668bede10920d4c9bdbc2f346b6e0b6904f989c741466085d05d583a8a6b6f080105e682f0416ca0c5d04d6830ac14560bd30fe9822ac1d560b8b04d183a8c154a1f43055a8a7ca716f0bcd0616834b417fe271d0fee8efd416d20d69075585eac17a6093306e985ecc626d25378400828042e423fa4989bcb1ac10012137867c82be4179a0863140b82d4c13a60c8506c28df5c155a0ead05c187d8c132e0c2d069682ffc2fb23d469bebc33e4179a0863112b822b4195a09bd057185c5c12de0bbf047f820b412c60aff1e0085f643fba0c070bb585d6c4aae0bdf1dab87e2c10960c4b0fe9830cc14660cab0fe582eac753a36729dabc7d942eca0ac511abc2004656a37ab170c87e024aaf0801195a8deac43ea0b6906b482ecc1b920a331f1a8312c78762d2c912bc2004179a209718168be5c108a0c4505738387c7f2f29b504b24be5e572e0e17049b8d6ec6dd52b97840082f344b2e0da70680838b45d8d25978400831c4179a30870480825c43f2e1fdd16d98ad9c59ce178b06258292c17a60a330499830ac17560df317764825e19f233170bec835fc3f3e1f97043b8ef6a662f080105e68845c108a0c45070f87e7c12ca1fdd155c4845e6c2e0e17049b8acea6c2f0801160b8885c1b4e0d0117634885e77b62de70fcb4b05e179a0e2d1d1c87e5c77b528178400831c4794e0d8105c082b442e2e099711d34af9e753a170d04628fe042f952de785e68218c3fba3fd306e682734191a342504d6830ac1c560bd3061983aac10d6216107514b39e179a1f650bb2837141d16098b05e987f4c185616f304d6831741ad12b6785e68d99c18661fcb06e68a99c13460bab0519827cc189625aa9f33c2bcc2f163f7a9b33c2f343de6084b12d54a99e179a08630bf682c4c3eca098d0fc587f4c3d95286785e585f2c3f960bd30fe9830cc1856098b04258aaac668d23a7867c82f3417b20871075982ecc17a60a330615827cc18962aab05b4835a43eca1765040e8adea794f0801057c82f34404e08450622832bc1c3e091f0b8f87c7c133e0d9f04b285e2c10960c4b05e9830cc14661fb30fd587f2c17562b5b125883734139a3d6105f78ae84600e1f9f0faa87fbc183e0b5912a3837645da12027867c88d1c126e1f3706db82f64578f23e9057987bcc13e60bd30619828cc3f661fab0fe582ecc49622ed49763c33e410ee08d30bec87f745b6623e9057985bcc3de60df305e987f4c186609330fd987eac13161fcb05258ad6c668f0dc50fb248d1e185e31869ea3cb11c728d2d479bc3831c26a8f2c0d04b24951e3dea376a9ca3c20043fba09a3138e83aac17560bd305198374c1896383b0fc04891e753a33211a9d4b11e10021fdd04d189c741ad20bab0b908fe1e14662f87862585d926f0f1fb305658a61c13e12b87852882922670f0b0904c648e1e10020dd3056587e0411621f250bda4a61e2e62280a98c3c5f3c797630869f43c30144d0d2e878fd18d92c2f452687867c837e42ff224b119d987eac10d60bd3061985e2c1c563f7a9843c33e417b232069f83c200414021ec50fb28259413ba2aab05528e56414552d0786e9820cc17a60c3305e58c41e10d6210786e68956c13992e078fd587f2c740d260784358e81e1b9a300704e64c81e6b762afb1bfd895ec17a60af30bc58cdec7ef5300786388218c109a0c4d1e484dfee1002279b0fc08a7ec55560c2b071582f4c41f535fb8b7e8260c5b52368c94fdce8ec1866086b125883734139a2ed11c7d8200255f70dd3071982f4c12660af30bc5824ac7ef538fb8bb285c846f560d68907dc30cc5af53f7b85e68aaac7b560d690bb28adee18ba09ac99bdc38ac18660c7316bdc21ac496221d492bdc200418e20cf9043187ecc18561fab1555892c41b9a09cd1c3d827c41d1a1f090f7185e4c7775387b8400831c419f208630738821247cf21f131dddc341467660c8b197582da27b770c710fc485e426b77080105e587f2c17a60c3306e9830ac3de6084b155587d9474760b69115dc2f043f013cbb96758dbac17961fcb05e9830cc1ba60db3042585d943eca0cf905ec8bed256773bdb16758dbac179624651f6d4d4ee118a38aa929dc20041d66094b043885b0414293e3b8b7e82644419a214d04c14e8ee10021ef30425835a4787717210bb24b0ee2faa0dc49a1dc396c3eb6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa83040182a54d0c20a1d070e82c541a761f3b0bb5827ac1cb608db14b25204614e20af9047d833ec2ed608eb068d8396c3eb60a0904f4826e4163147e18600829c415f240a1237085d4411a20e510628829446caa08211f1a83464137209e9050482d6c2dd61f1ab4f0c233c1ace7ee0b8f0cff4c72ed51e18b7e82644429a0a82bf70c33e4d6c20df90bfc8373cadc3314b061790b828dc3175b0fad85dac11d60c7b067d8fe7c10060a82a170c92c4676637490fd5821ac18d60bd30619828cc16e6178b07158aaac16d20d69042390386179a3fb33bb0826b498420828bbb0c200467ba0bccb3b0c3004168217413d508269ad6c31f570b6790582e6c30af90b7e82644162a0d3b059d85cec3e76176b047582bac13d60c07067d82e6c11b62ca50694836e42e314161bc3089d92fcc30e2b15558fecadcc30eb305799f682ecc316d306698344accc308d1064895c82f4c30c7106c485e241092318f0f665498610020c7104318362413e20b090fe887b343f021793045883532f0c308472030561867c1e39f2b430c5f3411da32e511655418611660eb31af45018618e2086336d082034181a0937063f87b3417961fcb05e9830cc1ba60c2b06d987bcc55567da186b48c4dc16d16da1857c8ccbc114609d31c3899a828b4317cd063187df419fa26e8a4d0c31c418560e2b05e9830cc17960c731bcd87b329d430c3307158aaaaad430c331fd959a86f5420b673b905ea8618020a7104088304410120c09069382a9c10820e410f639028416a21ee106f582fac2ed60aeb063d8301c15f63491061e8fe7a81430a1b3c90827ac187a1efb1a655dc864ede4820ab90c300414e23db10fa88314414a22020a590c31ec1cf6176b057585fac2e36202aae90c86041d060c7b1d2085dac2fd6202aa290c30f4749979218bf58286c2ed609eb063d87bec7f3d6121868d85c6c2ed60aeb047d839ec7f3d76218be687bac602209eb069e8b782b44317cd05b587bac2ed609eb047d825ec11da0d3d0fbe8260a9843080105e6827cc18960d6905b48317417820b64a410c200419f20bcd043187ffcf0026b41050082b04439e5cc106b482da413821fc905e082f243d8208710759826cc1b660bb305e987f4c18660a330f99823cc17e6080b07058362c3e560e730fe58312c2dd21ecd05b28f6ec18ba20f5055285e0c3f06084305b18b51c17fa08890b7c8326460560da8ae60c2f3410c60add04ee85f74a18268c105e9830acde8168c1863883acc17962ccea860c2f3410c60c730619838acde832aab183a85e0c10860cef073f833fc667e083eb5a0c200410c65e81056e827742fba48410fc0939043f660873063982f4c3fa60c33075982f2c1b960e2b0fd887b3455560d31045882d8c1a994e41b32082f4c18563f6eb320c31c419f20863045983acc3e160bcb043887ec45e321ecd0698822c414620d09068285e4c1a9a0dcb0fe9828ac7edd48418638829c419f20dd30419838cc17a60c33049983acc3e160bcb0639824ac10e21fb10f668aaac60ea09310bc682e2419de0e7f067f820fc13e234cb07048342411f60d050bb582ee41a360c9b15aa8ae1c14115e818400831c419f20bcd04319dc043f020dd30be9820cc17a61fd3061983acc15e61f0b074585e2c17960dcb0639821c43f620b690f6682e2413e208310684834142f260d4d075a82d94103a0dc4bb80c2be4179a0e2114f782f4c1ba61fb304e5830acdc020d69220085ca4135208a90554826b42e9e0cef073f833fc107e172f0481839441af230e5180f85bf47fd22b54b700c200418e208630b7987bcc13e61fd30619828cc19661fcb05d987b3410e21fb1178c82e241a4208b105188aa3c1a9944019dff82f32f0030bcd04668d9fc3f9a17dd187f88ffc53de0bd306e987ecc783e3bff86b482da4103a3a6a91ffc200418e20bcd0fc08374c2fa6083305e987f4c18660eb3057985e2c17160c73043887ec416d20b09040e827c416ca173105524c3fe10020c71050087f24138a0b69057985bcc13e6225f05e987f4c14661fb306c5834cc17660aa512c78a1d43f61367f84008300418e20a7105e685f3410c62e9f050082b0443be0d830bc18210c19de0e7f067f820fc667e0add061e834f411da0c7b073d825ec2ed60aeb04f585fac2e361eeb15aa8330418a2175104c883a441b1e0a0905e483a2416d20af30b798897c17a61fd3063287ecc1a66258f04f84ccfe18020a71067c895ac69960cc1047d82bec3df60c510bb582bac13d63e3b068d8396c19b60beb050d8363c3dd22b55101585d4417923b65065083a44505a0a090ba78e77c2e5e1f290bdc831a415b22e4b05794e77e15f2083905bc8fda243bf08010638833e410c6315f04ee8aaac18560a2b0715824ac17a61fd30619824cc1d660af30f8585b2c19e60c730719821c45e3209c10584831a413e2098d16c787c4c1a09315f840082f3441ea279f062e8897c16d20bc104e08d9aa44bf080104f9837cc1466093305d98292c10e20dc105b24fe7e2f9a34cb069e823b24f3f0c7106b48a2947caa0af304f982f4c1466341506e982ecc3f620d891e6a881525d3f354f154f820fc5556349e954fcfdbc693e0cef073f833fc4e3d349f85e6826b4519e224f04d482f4c1ad23e5506e98f07a4e3f0af905e6834b45dde0e2114f782f4c1ba61fb31e0f835a42e5208a9180f85d3c2e0a2b5504818394461ca16fd1ff44f07e2de609f30fe9828cc19660bb31d274c07e18020af90b94822a41552174f0b978240c1ca20d79187285e642dfa0adb1f8e8bdba53df0801075982bcc54321fb09777c20043f020dd30be9820cc17a61fd3061983acc1d16178b05c5831cc10e22f2f0fd84fdbe185e2aaa97b7c2be41af228d493b7c200418e20bcd043187ffc11920cc90564836dc1c5a172d12f482bcc2de61ef304f982f4c3fa60c33051987ecc10161f2b055587eac3fe6172b0655839ac19161fcb05d9821c43f6236af046682c2413e2173106c48262416620a2318a587c643e26) (ReplayFast.packedGroup 6 0x8eb04f58256c2db64ef0b994c2be4d8525529047d85bec2ed616eb068d85f6cb051552992a58318aca530c472514514a62fd60a1b0bb5827ac18f60c070f7d9cd2460e1412997658da148c52176b0bf5823ec6b9628e91838518a61a360c071ae58f93460e14a29b9e4829dae4530c713264833e2c4530a71057c839442ef272d0b614c2be4180e0d070bb5827ac17b6089b2c14cad542f096829867c832e41172098d1b96580a6179a08630fe68370c3dc639730fd5821ac14d60bd30619824cc1d660833164c5cf2616ce43c8a9e4cd9b41bba24eca1e4c28bcd3917dc9867c8218c197208b90f7182634934165c98bd596724126617b2ace4c902c5de569c9aea499924e6923125060388994d2917ec9857c8274c197a0da2a764c2fec3ff6176b057582dac1a36081b38245ab263dc60dc304d65cb2616d60ceb0bb582bac2fd6171b15aa9998299930bcd06ee85b74135964c987559232417a608b918e45a3261d622520a464c33e41b567f4906198252475e17f498638833e41d560dab05e9830cc3f660c8b15508a082b6930a2105945ad261a766349059d5cd262f9a0e3d362458d262ed608eb067d9f922ba930c7b073d825ec2ed60aeb04f585fac2e361eeb29245a5261c0e0d070575827ac19d6089b29245f92618f60c071e00989229c930af904428b55456a96649847d87bec2ed609eb05b58346c143652499b42880aac49317cd05418260c14ba6c498b9e823b298930c7b073d825ec2ed60aeb04f585fac2e361eeb3824cda146b955049867c821a4f0a21f990502838143ff20c59042c97944f7114789a62882be2f71352892ec498e24eb120e0f064798222c7131fff0bb7821fcc1115d8985a78213c129e4d08bac4c29c418c60903374498224141a0e0d06868377c2dfa0e511b4682e5441e20d3ab744c29c418c60d39059c87ce4175e0991072885bf417325089058c54a26180217cd0fff85b243d9209c904db820dc12ae0b5704c8839442dfa0903068c83664a11327690bad5822615f217cd063187ffc9a12087d053e8349c192e1f7f043685f7c169e0e8f04c883944496a51e10ba887c14a01217eaa684c300415f21fff390497fc41d2e17970620825042fce0a6704b3826442dfa0e5104819314415060afb0f7d82bac13d60beb050d87b8416a172098600829c415f21fff0608828442e4e1ec70fc382e1c120616fd200482a0ca3c208fb0b82940262ed60cdb05cc5002615f20c851a2657fc615f21fff35f885d1c164e08a70b638361c84a21786b5f8c2be43ffe64f105c285c1456aa0d1b058d85c6c3e36089b0bb5823ac15d616eb04f5834ec11f60adb073d82d6c1a0e56f104c787fdc9de31ee93b78c3944739956f18be687ffc95e20c6d04ff892d43e9d4af18be689d9499e217ef07278d2441ca2090320d8533c6132216fd19269fa42c9e3677113b2513c610c60af304f982f4c14661fab05d58268c1d4617c3041187b8c1286271cbbb8c2be4ecc20c62b3b8c2be42f9a71710bd6831b4187e0b8f0fa7826442dfa0e51048185d44a3c2081b050d8274c15d609eb05bd87bec3d7a0c82b8b8c2be49f620e09293887c14190a09851e2a9e9c42e1e1ff707488a352f4e30a912de885d442dfa0e510727549c6f0e26951054882f9c13be0e4f2518839443fba17513918828faf0e30d0f0b8787fdc111e0c67074883944946217510fee902842f1d4fb18600829c415f25d312cd88343c2e1e1ff707288240cdaa2177905048346c7fd2176b06f585fac2ea21f510648832843dc159b1b4a885fbc1c9e0e51048197ac4c56141b19e9a825742f315eb1853882be418c617790fbc828241a36089b0bb5827ac11f60d072958c83a4150562b18be6922c42fd60a1b0bb5827ac19b60c7b060387bec2f323d3504ae8860291630c010ba887d443f82365506508cba461ca0adb057e823ac8e220e3b0ff25ecc618020af9321885d443ea21fc11b2a83284986232e8ae98c300414e20af90f8283214130a3c011e2a8301c140e0d070bb5823ac13d60deb056d8226c14120a510ba887d443f821ee119748393c13221ff6a518d5f44139d72318bf58286c2ed609eb063d87bec8a423d34a618cc39419b60e19194e590c615f217eb060d8286c78aa176b0b75827ac1b720d1b066d8301c2fb61efb17cc8b292afa353d104c885bf4f7a369512de8c2be43e0a0c8504c29ea42a7a30af9068787fdc1b1e0a0f04878395c1ca20903376887c14190a09851e008a35478aa0a07064887d4411d633e91b2a5bb4614e20af936a8835e42ef20c0f316885e3ce32240a13968c28241d221750b168c200418e257510fd8821c419621f310598827c43f660873063982f4c3fa60c33075582e2c10660ea30fc08208c19b20aa517d255d4610c60eb30bd982f4c12661fab0bd58268c1d4617c3041187b8c128620f4b6a8ca3546c6a37550bb585fac11f60a83067e96242d2a30c010be696444128a0b45052087eb4e6c15e51857c87ffc137a0927044b832dc12de089f05df85dfc11fe0bdf05478353c84a309910b7e90a441ca24c518f8283214130a0b851e2a85d42f0a325f132c85614610020bcd06648335c126e25e91a0c8aa82ff235b9106388218c12721f8f0507824bcfcc237091bed56e46179a2aa10fd9831cc17a60c330579838acfcc20d6904d6832a43fed5591842e826b2cb230cf905ec97a42f3230c71043182134189a24e0b8c8c346cc242176b061e8b32afd230991214857a46159e7890b748c26449d2342910f8283214130a0b853d48cf00478aa0c07046885d442ed60c51110a50a4615f2591104428ad541a362d550bb58240c11f60a82bc48c5f3cd3c15891860085f3419220e91070a95c841aa24711066087dac602208eb072e832ec1b2947118600829c415f20c630550822841b2a0cbb055d823ac2dd60b1b050383a6c14120d130ba6823e4149159118be685bf4132247e12d08947842ea23e3b04018240c2fd61feb343085dac11d60e1d1a1d568462f9a0e510528920446996)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f04a142c7e8c2f4608dd14785b2163eaa69c8a642c335498924128aa42c5bf4fd2164858fd5821ac17a60c3307158f99a910b16fd04c883354852160858faa9afe2810b24b1043183734660a09cca782cda14ce0a0d033c8259c16180229c11d048b12411060bfb2efc85dac180e3e6907148a2a419816d0586fb8358411bd7505873b835841d5d650586b08317a8a0b0d6105eb5e416180217cd06319f0148ff2176b063d8b1242ff60807047585bac1b360dbb0fbd8296c15d20b1d0f7e82ca419860a930610828843e697c0586008318c7b920afd0bd18b12418f60a7b073d85dac11d60aeb0fcd8d3241976093b0703833a4174209a10ff28344c18a61f94a3fcc2fecc7f25bf9866187e8ad7f35bd93cfc52fe62f9a091d068e88722c7f317cd0fcd85dec79915df98be68b08411da08070bae85bac14b60ce8bcfcc300414e20c6320bc82f3cd5b20a39069c82ce42e721f39072387d9c15ae0caf0637825bc19de17e336bc82ebcf9f209771b42970e2f9f30cf917f883524c6f244f9067a83584eaf144f9860085f34135e4239180583a0c18f60a7b0bb5823ac3fb60bfb06ed837ec17ca0de50bd18309416ba0cc10bd282e841b427dd8b1bcc5e845de209af2ebcc33d4eaf16d798b7e8264459997579867c82f3414aa71591ead83814555635b51f6d826b4198a380ca0bcd89e4179e0ccf14a58b7cc13060e831d5485fec100e08eb0b758366c14b641d9053b589e619f20869289c85e845de24339223c833bcc2720d8ea23cc33e4c0f25fe9062c8383c5be609030741581e619f20bcd046794ee4115a0cad051385c5c12de0b5f1bb5833d41a920bdf052a8c61aa77343b904d78c42a87730cf92cdc8221c1b4e0ad7049b8ddac1a920bd9067a99b62b37308010638833e4fc725b3904c082f842de20e47070085c041ae2177114a58ddac5be60d4905ec833d42d8e098307419418414aa09fd1d5482f4c474e268705fd82acc10160c2b051885dac55560cb3060387f4c710209b30fc585f2c2f0e1fb10bb282734590225f4ad9cc97c462160caf17f8833d4adb23186a19cc33e43f8e0917069b821bc123e0bbf073f8323c1abe0c5906a482f6419ea76d8a89cc2f3cc47161399bb583164bbb17e398400831c419f20b81056887d9c9db2376b04f382f9c1a920cf506b082954474d623986679636284732df31505826bab8733dc90fd185e8ce0720c7b188685dac185208fb06608d0a41d0570399b258cdc44ee160398bf58286c2ed609eb063d87bec6e0177d99f6d8caac1b9a09cd05e98cde2b7b30b6b0f7585dac13d608fb05fd825ec4c117dd98f6c87c8abbb30cf904318338c3e4e08df041f829541a920d61067a884da93b30c0105388204418220b50a0ecc5f346d0a0ae917b08b5229db35ad9057c5db66502e56d9b8ac9cb62cdb30bd715e3829543fad5ad985ac8d2aad5b30af9072c882aae5b30c553c4854b66e2b23087062a82154f1215cd98400821c469ca1fb0ba6ccbbc4b1b154d98fce83292c9b32ef11015513661c560dab23ac56366aeb270d929ac880aae1b30d1b0b8d8226c2ed60aeb04f5823ec1cf60d07189255d6619d63199180851d66535609a2bdacc5fac1036176b057582dac581553598bf58286c2ed609eb05b58301c3df63c012e9055566180220210538515662dea2468bcacc30042f9a094506a282792e2b30a55159d5456619f20cb904be8224afcb30c6114a65796610c60dd3041982f4c18661f0b0b6582f2c1d56086b04d183a8c12860b430f7188a3c1b261eccb62cc38ac53563fb2ba2cd4064179a50591fe98e5dc4cba09ad061582f4c7c39505994d587b7418560a2b0715824ac6cda0bd30fe9830cc12660eb30b6582f2c1b960c730435838cc10e21fb13ee49498466d54d99b5549266478025528b2cccfecc18660c73155094064e03149998f7d98aa413d60a5112c05066619f217cd0631828bceb5217a123f498264137a0c7d045b87c7c19fe0bad043687bdc2dfe17d939d482dac3ed6176b0475834ec1af608fb065d884943d7a08e50672946a2c1330cf905e68318c1a260c0705038381c120e176b047582bac2dd6302d0bad82b6c19d60b5b1f1a8bbc43dd246693b7899fa482320cad041682d7c151e16f7282487f7418b20d4912ab5046614ee0cf905e697fa48c320ead046f83524716d4619ab34833e43ffe401905878293c1a925019380c8a6ac18560e2b05e9830cc1d660b4b05e5996a418e60e5510c883732e03371e113395406617ba251d2c3050066a0921fdd37f457fa6752a0cf8b7f4cdf5cb7222aa11db48f6aacfd37b69067c51fa618020a71067c85f3418c61f4d06e482084b0d20d131e2a8301c140e0e07068385dac11d60aeb04f58c0b413360d3b04dd87eec10f608fb054d82b6c1bb60dfb067587aec11362ef106608388418a20ca104508cba42ea2272d04c883a4412520a0906d6833b43efa1f1d070e82274d1920c831f16827542e4617f504fe83754166a09d90be8919a4bad27b6985ff821dc15fe178f0bfb82b7c18b20d4928248c21abad30cf905e69a5a43e5a0cad05af85bdc3fba504913265a5a614ee0bcd0431991a4ecd20ead05c1834b411be50491ca35d9a6a4d25669ac288ccbc17ad4669840082f34188a09ef06bb9412454615269853b991a4639a746906978397c196217b0ba34c7f74ff2239f6b234c33e418b2085927d8561a619f217cd0631826f43f7a0a7d045b87c7c19fe0bad0f7b85bfc2fb273a905b585dac1336175b1d46824a2e7530cf9177885d7c1a921fdd28248d93449da276cbad4daaa43f9e3c00b2d4c7ffc16960bcb18b2566a6145e1fcf0fab9a722e35316cf3294546a62e060b03058a835441b295ea98481839441b2a08bb065d85dac11d617eb058d988a2d5530c07245485dac2fd63db0b154c29c411f61efb0bb5827ac1a360a1b1ed882822c95308d11e3282ceaf1530c7104388bc64670d48a985388301c1a0e176b04f585fac11362a550fa853ca612060e5106ca832ec2d76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac5074a88d5c1206085906a75dad619f27579184387d5410b25b35056e92a1443ea0c7b053d839ec1b660bb30bb5823ac15d60c330519834ec1976093b0fe58312c1b9a09cd0bb287d94161a178d071287d14f66a0e4f0ff28394413297b358b7e8a732b66b5485072783944e1b2603915aa85d4415226468ae9ac200419f20bcd0464833243e6e62c5043482f64578e0c59042c8395c1aae5235040a9439412d20add0faa8240c1ca270d9301c8ad54d46b1751054897ac491615235a44287f5ac46b6c8506fb508d610020cf93f4a837643ff21ef905fc9775414720e4706a387d9c19ce0ad70f6b832bc155e0c6f04b7826bc175e0e0f052a82f647ab67b4504bb832f4c7aa73d58730821843f0163d5bdaa9ad54d50a1faeaeeac7d5c19f25c552b2a9d15410020c712f6a8360417020cd1056887c1c2dce17172e4a8319abdab0c01067c82f64e9aa08c10b8385e9c11ce1ee7068b8225c14ce17e71b448f56cf68a7b5535aa886ac142d74d584239e354104e0d1f298a5e356d1aa08c720325a35680ca0a8704a387d1c124e0b870f638261c7ab67b45065e9ed54d6aa21ab05e35ed561002442505e65ad56179a26b916dc8fb6c179617cb0fe582f4c3fa60c33072587d2c1a9617e50b6a905541a220ac5376282594133a09aca0aac2004179a1f8111c387c941d3a3d30ab2ac215494aa0a55062a85fbc3d8e4014a52ac33e41bce0def056382f64d3921776ae2ac33e4932a78553a2ac379c1bde0ac705ec97b92f0ab7395282a829542fde1ec7240a541568b2a0cf905ec95e54858a479504f085d1cfd8957958fc287d1cdb294795a5ca9bb942fde1ec736ca52e56128e61c4b9cac5c1c11ce1ee7068b8225cddca17e6b6cac33e417b2459521629e654918945958be39c312f32b5ac520e29fb14ddc94995867c833443e0e16e705ec99b12fd2b08010638952541b020b81066882b443e0e0ba70fb385b9c2e2e0be704f38319c14aa56c52e4ac33e4d90a1fa7062c88e9aa92b0c71043198c54101a0c0d0be38209c1a2e0937059b831bc1c3e0d1f04df8257c13be1ecd052a82f2ce18a0bd306158fb6c55565315b642833dac62b0bcd043198854115a0cad0b718289c124e0897065b825bc113e0b5f054782f7c14aa7e1506b090b12fc2b0cf9195a9b2142dee0c59140b82b746f5621f505b482ecc17920a3311ab8be1ac42b084723f285fbc2fce0daf05f787f5c18be170f041b82ebc3d8e7015240ad941491897015bff282154c02b0c55200ad41249c897fe5867c9e5143dbe67e50fbb83164610d67e5b3b282be28fcb08cf397285e8410027de5056b832bc135e0a552ba25f796abca1f850fa387b9c1bae46c4aaf2dbb9417ae0de70beb837bc158e6ac5042a96364187a4a853b1092c82bdcb6c850bbb5bb9610020a5506b08398410c27b450fc087d24150e17a729625cb9610020bcd207287d2411920cc9054385e9c15ae09d705eb8395c14aa50e531629239619f20c5906345439615e678a50f795039610020bcd3db282114188a09ef052a8fe5acecb0cbd061c9be12f6cb0c01057c85f3418c61ecf052a9d5e4f28a3d5b195a9df6415ba7a650b6487b243dae0a57071b87d5418721ef50fb48f0843f360a5b074185dac2dd60a0306038201cb7f20d12bd32c300414e20af93e3285d0410120987303282f1af8cb0af93c328339c155e09770fd787d5418727984bc32c300415f2406504608219c142e6065861c886aa80cb16cf3fd2db21414ed5fa58400831c419f27da506c082e0415a20cf10b8b8265c3f2e09e7046987f64874b3a3910465f69619f2086337528238c3e4e0bff046987f6477ea0eab06d585eac17a60c33049987ecc3f9617b3176a5ba9619f250a505eb827bc15be0de7066382d7c12be0b0f0beb837bc158e09af046987f64656a6c850bbb83164970a6c593c52c2f4c18661fb30fd587f2c56b550a58638833e4ee4a16f1051383a9c11a62ac4bb92c200419f24345229285e043e920a870bd382b5c13ae1f37043b8395c11a61fd93642833e418ae0c591b0b5149610020cf905e697894108a0c450fcf8259411a61fd914da5789619f2422504938225c196e096f044f82bfc11a61fd9364285bdca44b1fdd1b2658896158a253aa112cf56c8b8a08570f778217c134e0c773b6293712884b270905e585f2c3f963edb05e987f4c18661fab0ff9832ac1cd65bc50fe6839f413da3d312ae282062b78b0bcd04d685d0c1d3a0a9d3ee283234a2b17dc5843187b8c149a262ca6e2d75e4eb8b6c850bfb55716164a0d110fc05171619f208d30fec93324747235b5107a5471664aa09acb0e2c22bc838b6c853a825fb161ac25ec5b64283a1add8b0cc5073e82852ed8b6c85181655b161ac266c5b64287e9a8d8b09ef06b096b16d90a0d76b562db2142eee7b45104454b1613ae62c5b6428315a858b0927044b832dc12de089f3a62db2142ded54c595ad85fbc2fce083705d787b1c918b6c850fbb5c31610020e17049b8387c6dd6095f05e58398410c22248aba2c398410c21f813da2c374c10660bd3061982f2c18e6086b15ad50d161c3e0e17049b826fc18fe0d7f1b758257c58ca09debca2df614ec8959458759836cc17a60c330fd587f2c81094145840082f34188a0e1f15185391610aa4a28bb22c2004656a36f50fd8821c4808a08b10fd987e0417a60dc105e5825941d6a09ccb622c33e41bf217f9060283814496237490fd5829ac17a6093307599811614e640458fd896e1410e15f85b41483412df0b1ef535fc8e784c50957858ff695642cf0b0cf90588822e411115b85840098e1418e14b85b73088754759a29aab1c2c902c51e609f0bec2c3acc1b666d8585e9830cc3f662e06aac2ce5a41b51658592588e81a8b0b728507195e6163dea6bf8acc2c7dd469320dcd0b868317c19aa6950a0c2c215440557e85867c882243eea08331ba4830cc1bf20c7316835ea163eaa58d8ad42c95ac4a556a858f7a98212950b23e10be65ca161266092b04d658a16990a) (ReplayFast.packedGroup 6 0xbcb14ad521767d0e0cf8b82ed01744ec9505d8fd987eac5235405d9c389f074e73a5b9d23ce90e743e3e0d9f3a0e51e76137a08ff3a0e56e7614720e6f04779a072e73b1ed7055b87edcd039439da6ce82b5c116e0bb7240e5367615f217cd063195074813a7c9d3a0e82db418860a4304098304c154e17970bff8274c197a0c3906d182fec3ff6176b057582dac1a36081b1b4298a763eaa202aa14ec33546b957c9d857c85f3418c6096d0fde821f414260e1306938325c2dfe09d3065e8220c3eaa6648a04ec33e415f217cd06319e474e83a087d05098384c1a4e0c97043687bdc2dfe0bd93abc8c21c13a617df0faa8216418b20b4f0747839448439791d867c82be42f9a0c6304098304c154e1797063682fdc2ffe0bd93abc8c21c13a60c3f0faa8216418b21f4f05c7839441206421d925a94782f83b0b370637836fc14fe481cba0ec333cd039541d867c8234c3fb260ed2cc69e7b2d03b1f57240ec33e415f245ed0ffa8209c1a2e0937070f8347c137e36eb05e587f2c17a60c3306e9830ac1b66084b32f68fb6c7dea09df05ec87f6419ee416d06bf597b659d65314a2f6c2f3cded979ed867c82f3410c61fd910265c7b610020bcd3fb69c3b43eca1765061985c943e4a08330715887aa8ddb0801067c966349a1a0c0515d0965b43eca17653f3687b1418561f8105e982c84179627f506d85e3b61b9a09cd0f8682234f32170ed863987f2c4c0d60ed867c87f6492d97f6d8bc59b61410956f6d840082f34f2da1f850422831143e8e1ee70f9785c7c546209650bc58312c17a60a330fd582ecc496236f50faa88b44b1b1796d85b3985b2b2db083311008b41a92db0cf90469893349991616d84679e9b282db09d3287a5f9b610020bcd0fb285d943d8a16c50fc08229413597a6d857c82f3410c6592d05a987c14190a098505c28274c15a61ed31e008f154180e0e07068385dac15d609eb0fcd833ac1cf6089b15ec9e6b4195a0dbd05de8249c113e0aff31d682f7c4f3a5fa529129e4b42ded63ad867c833546b9636850b7b8df5c18b2085905479cab41a9d79ad8400833e4179a32b51266914b4f95a0a8704eb834041c5a1fd7066a8d72c6d0a0c5733c68bb1c18b20e573956c5bf413222215042891e22f95b0bcd04319e514fa5a5ccd10fa8caac1b660bb30bd982f4c18660a33049987ecc15561fab0fe58312c2f5609cd148d87d542eca532d075195d443f3a0d93071154cb6134e0a3f2cd490662fa5b2aab26648217c134e0a3f0bfb994b619aa7048a296c5d5c8449792db9a48aa32b25b0801067c82f348b1a7acd31168232419920a8704eb87cdc1a020e2d043b87f64d45a1fdd31625a8b6ce9a0cf90feb93214a899622d867c82f3410c6702d04938227c105a0963057f8234c3fb232b530a687f74e989702d867c94f34af9a1fd918168217c134e4c852112828faaf9b0cf93de68234c1c5d7bcd92668aaac9992085f04d39d712a79b5ccd3ee696634eb997dcd867c87f64605a09a736425d736b09a32b510fa8caac1b660bd3061987ecc18561fab0fe59df64523656cd34a68269c6c9a0986ab66c21a4a98a0c4726425eb3619f20bcd043182b74b99a48cd05438249c899a09a6ae66c33e4179a086304eb8227c10be44cd846987f64656a598d1fc65233610020bcd15ec9ed3411920cc90f9b834041c5a5c4d0feb99d36a1ca096931625ed362f9e598d2c268cad443ea32ab06d982f4c18661fb3061587eac3f9677d9148d9a53410d27c4d2a625a536909a514d0faa90932a29b364d053b5853643ea09b306d982ecc2f661fd30619828cc12660cab0fe58312c2f560dcd0fb28268c17aa1f42a126d5214cfd17c4d866a9a132b89b0cf9040a83354d09a544d862b8bb1ca46a0c59072b56136c09a0cf8b426d3124e691484d867c8c0b4809a604d86fc98e32809b32b5195582f4c185677d9051f8e1343eed678d8400833e4179a0d0107168315c1aae0859176358e3619f217530fa985fe41c0a74f4a6c6c33e410ee0c5704698b6b28b1b08a331069a632b31b4d0d20c65a636188e16cf33465c63618e21fb319c08eb22831b34992906821c457420dcd061885f546a8d668da946832f4e51a3a190be79f432951b093104ec5ca362f9e548ca946db21419f2488d2a469e7d42dee0c59247a82a3aa91b0cf90bab829dc610e0c59247a8203a911b0cf92046823dc17b2690ca046d7c34b61a7d0caf86c33e4179a086306de82ef4f3ea0bdf070289e72b61b0cf905e68301417b22ba1062b984343eed7d0d84e785d5ceaf20a76a686c3acc1b660bd3061987eac3f9624b117fa5a4362dbe0b3f047b830dceaf1610d9d4e8f56c118a0bcb1f6d8259417a6099d0fa5826b415da16ed151c8891c124a2a0ca906c866419f1620d86ea8311cf81b16cf22065703617f61ffb2606c5dac15d60c07057d954a2881b5d3534069b2147431680d867c82f3410c658f50ba987d4c1bf217f90702957d415ba0cbd2cfa9d3d41b7a0bbd0bde820b42dee5af506e982f4c2fe6286b311287fa416225060aafad17d44d0e7fa4a2fadb214f3eb3ca70b7b567d6179a0863056e832f4e9ea0dbd05de820b42dee5af506e982f4c16e60af31435988945e795af584008deac16d20d69189b82ecc14660c4b0bb287d942e4222baba7ac218c3dc637490fd582f4c655558f5995a983d4ff4948f5866a95214a1eb0cbd2642583d619f20bcd0431821a490ea4235040a83354c4ea0add2542887d418f60a7b073d826cc1b660bb30bb5823ac15d61fd30619828cc2fd60adb0b8d8356c13161ecb0fe58312c56aa1ee906e687d9494ea0dbd0bde820b412c60a8f06e28263418b23b9ca53acc21cbfd262293b78589d619f20af9140b83164bfd20a8f3ca287c3c4a8e0903072883a14160a6d50a43addad4910a0bdf067c87d54b76a2817386c8216456aa0d4f301c8240c1ca26a34addac33e415ba4a8510fa829ec1cf60db305d9823ac15d60c330519832ec12761fcb062587f94139a17650fb285e341c4a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17070bd38239c3dce089706f39648ce7aa5122bdd1d168c2f4208473a0e826bcd90953a3840087f1c122e0d3704378247c177e0d5f21ce9968eb24673d4a2d1c2004179a64a32551822b4195a0a2704b782d7c8f3a0e61043087e04990a0dd305ef82f4c2e1a08c504a588da2954752a307239b212a54742a3051c9b212854708012c919b21415ae0caf04d79cf54873964a38400831c415a21ed1047887d9c2e2e09e73f9190c8c17cd7f238b868231457ce0c3512588c284119567238fcd8316c14b6176b057585bac18f60afb04038ba1a86470d553d2e82ba41aaa7a5d14a59703454c24523a14285f32f2477e5904005648e1066355b2cb65248ee1da4ea138f65448e19ea705cb091c2be43ffe0b5904ac827dadc471fdb061d85dac15d60b6b068d8206cd7f95a238b7092762d44708690667833e415f21fff3ae183614f4067bc304ff85c9c1d2e0e9f043f87dfc1bfe0bd925fe9ddc43ebe0c0707038341c2ed60aeb04f585fac19d6089b0baa99362f7870af904e98217c16fe09a70b7f8215c2ffe2ff125fe82b7c8afa7cfcbae1c7ffc9d860c77042f82dfc134e0dff0b7f8215c2ffe2ff125fe82b7cbd8738713761d6b74f9f94ec3857c9530c1bb20a8505e787ffce5867f83045e820bae5877f830fab87ffc105e1fcf0b67828bc188e0b673e7e5530e179e0b6726a19630af1870cf50f675630e19f20bd925fe8311c3f9e1fff041785f3418c6634305b685db418860a430bd68278c19be480305d182b54117a79fcb1a1c7d543d9e08bd0fab85b3c9db14d43867c825d4c2860bd925fe82b1c9c8609f506fa82f1cbb0609c6b0a1c33e498860bd925fe9590c9c87520d362297e0aac874bfd3e21827d41bea52433821822fcbb061ebea921c7ffc3e7e5d830b5f5f10e3ffe1f5f066f9c10a98870cf905ec92ff4ebfa09f506fa82afc2e7e6c452ec15c10e95065783045e8bfc4ff074bfd0f6757e0e9f06723d052f53e0e13ea0df5071f55e0e19f20bd925fe87b3c13ea0df529c18207c80055383a9069760c3eaa0a1f3cee5760e18e208630fff880747956262b2c819e3b468560eb306d982f4c18661fb304b9823cc14160e0b0fd585d2c2eb20e550fc69240c3d9a0cb1218152a0e18e20cf9043187ffc17b24bfd0beb827d41bea0e37051b9b114403a3cab13159e3b468560eb306d982f4c18661fb304b9823cc14160e0b0fd585d2c2eb2590332818235c19620e550fc687b348607088d0f868c63c13e21ee30bc48308c605565038fff8236492060e54ac81c5c34bc7a1ecca481c200418e21f8d0f668223413e27a610b988d864e31a1f8105e49561491c97a03857c87ffc136e09d3063b5c80e18e208631d038a46c139a179317db5b00e16ea77fd10835d00e18aa69e0aa01c2be43ffe0b590fbf5e00e15f21fff05ac85c9a90070af90fff82d6413fd6003846a895aa80070b553cee5fff611be0cf53bfe8cad4b5e977fd842a8315414aa7860a3fec2be414b22ef12e7e5aff65de235caa5fec219419ea52d8a9fec23ec3df6176b04f582dac1a360a1b266e5d7f62ebe0cf52ebc92bf4610d79fd85fd85fec3ff6176b047582bac16d60d1b0fbd8206c15f6098315aa8bbc4853a1f5104689d3f43df96afd9c688d72a95fb0855306e5cbf6c5fa1f55282458bf618aa42fd867a985b2f9fb0ad521ae573f656aa08d10fa89d3f618020a71044882a4463020cc0ac7ec2f3410c60bc30fe187b8c128609aca07ed1cf418560e2b049582f4c186609330759831cc1c6674bcadbec5f34127a1f3d04765cdf6178a1ee50fed830ec2ed60aeb068d8206c6b95757d84318373462c209cca2bec2cf43e060b030b81828f47b59717d8fff82bd41bfd617d875982ecc2f6631cd05e9828cc12660c2b04f985eac5356673cad3ec318c12a60a53053a5c9f6a0921ef738d4589f61a36171b044d85dac15d609eb047d839ec5d39647d8400833e4179a0df90bfc892c4676637490fd5821ac18d60bd30619828cc16e6178b07159f98455560b6906b490384199a5dbd05e087f2456f60d64aedec2004179a1f81041485c84103a0d64a2dec7ca489e20d68acdec2be418c609030fbc94ac2a37b17cd068d87c6ce1b2176b0b7585d6c11f60b5b05418240c14ba09e91972838746a9172bd8bba8b6caa57b0c07070385dac15d608fb073d92a14721574bd86ba90112a97b09030728922c415221750ac5ec31c41d5617ab05e9824cc1ba61fb30bd987ec416625cd904f85dcf619f20c593a2c59cf6e07a0d68a39ec2f3410c665c904d183a8c3f860bc304d68250c3dc61fab0435829ac17a60c33049983acc10666044ac9ec5bf46d19693db86c8240c1ca22b550ba89ecc415225eb0af1ec31c468560c4d0759826cc17a61fd30fd9839cc13e2083133c25c8f63dea0e5ea91ec33543fad623d8bc58212c17a60c330fe59f772987b0bcd1ead9ed147db60dcd04e68cde417a6178b116d5c0f6179a09a32bc283a8a807b17a915305ff7610020bcd0fc282114188a1f470f738375c195e0e1f048f85c7c3e3e099f06cf828b4bbb97ddd862a94172bbbb71dd0fcf99374d3ba08bd3cee5977615f20b59346e5e77615f20b5921ae5a77615f20b59246e5c77619f20af9046982d64a9ba0add3d6e8215419aa0bef1312839947ec17adda46e96b7646020c7b073d825ec2ed60aeb04f585fac2e361eeb266ecbbc4c53974dd8b7a8abc2a9bb58dd326ec215415aa405d04f75637686ba48dcb46ed037415f148dd84f79c17414aa6014b06ec3154a09140dda9ae87c14190a098505c28f00478aa0e07068382bac13d60ceb044d8bbc48539535d92b59d9746a55435dabac9d362fabb0bcd04318374c10660e3305e9830cc12660eab0435824ac535609a3075182d0c1a866ac8bf2ec2d0c13595e5d857c8356418722546bb2ec2be416b2256b177851976134a0d94bd2ec7e6c981a0c5ab52ec7f6c981a0c3ab92ec5bd478d1525d85b5968842ed60803047d83a0ad8bb7e6d1f83830ac3f02279b05e982bcc1d16) (ReplayFast.packedGroup 6 0x514bb17e8215414aa727cbf25d9c2ccc960e470fb3833bc90a609aeb325dbc2c3d9e38710faa8358410020c71067c9362c17020ad10f838265c1b2e0bd911d3821c41c0a0c59042c83acc1b660bb306338399c17a60c330519830ac3f960c4b1555827342eca178d07129038ca57a0903072885e546f5208bb25428a18473014d8bacc5827843e8e082706539222ccec1598b85e68218ce116688b05568238c3e4e0cf905ec833e415f2234707028316410b232b506c785d3c91ea090307289d22ce1b2603915aa952f4160a693cba45c2b74950a21f51bd482ecc1c4a3f86b445c211ca245488bb045833e2e1170d8304539448ac11771591ead8381455564c3cb785c33442e0e0b9724298379ace170855318587b3af6175a85061e92a14b4420c7b113290a72c6170a55316950c2e2f9a0c6306ea9802c1b060c4305218204c182608a705538365c2f2e0bb704778367c14fe08ff066f82dd4a816420b042a8295490060c3f25058358417ed4a0b857c832f418724ec906d15082eb2464552be05c5dac15d60b6b068d8206cc539540b857c9a02c17ee0d592c05d3914a245680bb369998cc3eaa504928915802ef5a60add065e92a1418f60e7b04bd85dac15d609eb0bf5834ec11f6171b070387bacc3e60a3905238251c2ece08e7043787dbc1d5e0e7705ba927ccf1e65122a4f9c2be42f420b59314e587ce15f20bcd04319adcc155a0ead05c187e0c3ec608e30f938329c132e0b970677839fc11be0df705ba913cc2f42792306e982d64853a49e2a279da3ccf1e708552c79c2954c1b968f3a87982be416b27f72a879c23146a763d210fb25fdce19f2083f05ec99dcc18b248f506c759dce19f27ffd06fc85fe4adc16b73867c965cc3fea1fc7048b834dc123e0bbf06af82bdc16ea0d612c99830141c0a647cacb9c200418e24c7306c082e0419a20ad10f68833c43e0e1f670b8b8279c3f4e0b753f9182f9c70e252730bd090a72a4e74273042a9d1ca84e70cf911d383164e9660c66a639c211ca8e57473862a9c9f2a8e70af905e68218cc76608ad05718249c112e096f05af85bdc16ea0b5923699eecc17be0cd523ce98bf4b6257bb3840a85c3414aa08c511b48bbac3ec963b3867c9c8cc3f320e050ffc9bacc104e0d1706378257c19ee0b75062c99e4c111e0855052a83154e966650532095bace19f254b304f7826bc4c620de7056382f5c18b2085905878293c56aa74b3365991b4cb3096cb3842a966f4a97974b3866a933c2a967080105e682dd4ee660845062287d1c3dce0caf06bb98a742f420b6520a2988f4c0657733867c9e8cc18b20d61040082f34b26608c9066482a1c2f4e0ad7072b825a456aa1ef3061987f2c3eaa3a9d2c8887f5ab26766d3331987d54a09259232ac99f9b418560e2b05e9830cc17960c731883598ce14aa08c538295e8ce12ee098704338315cc8657233ac19835dc12ee09870433833dc18ae177705ba8e1c4c86746d3272291bb2f067429d0fbb560ce3eea7fd304af99e4c18aa6033842a900ce14aa5b12bfe9c7b3c70e2080105e69174ce3a608c9066482a1c2f4e0ad72369839a415e61ef305e9830cc3f661fab0fe5892c419f20bd936015174e3e8e1ee7065798a742f427fdcb8e9c358410027159336987d54c82659232ac99217492466c5cb369c31544d3546d38bd098a72f5a70af905ac9c64c12ea0bcf216954b4e10aa62d3862a96c4a85a71ecf27a98215414aa0c55226994124199e71a8a269c5e84d1a6086921095a34ea1a648d384bb8261ce82550d386679fd4c16ce6c84bfa9d27648a521ec6b7a9cd024c4914f53b9a9828e41c8e1f67056b832bc18de096f06779554ae6a77953066885c1c2f4e08e70f738345c112e0b972aa9d648ccaa7512322a9dcf5410017953a4a98209c194e5662a4a9c2f34d90a6e53232987cb42e2e48530b7b5b94e10020c71054085bc43e4e4b62a329d9e4c84a60ae70f978267c1aee559306b09364a84a7080106389614c1b020ad10f68823c4132e7f23207182f9ab0a760532fc99ad8a90a70d6128915c14eab263d5b18d55814e1b6e0c5722829448abf270bcd043182e0c3f060ce33df159e4e1c2e0937070f831fc6dd60cf705e587f2c17a60c3306e9830ac10967a92a6c9c20048b260bccaac9c5e2c7d522ba0a2c9c2114188a0964acc9c5f1c1c2e0c7f23495c64eb9261ff50be38209c1c2e0d170637831fc12be0b75354991a4ee18a741cbd49cb3acf2467e6cb549c215414aa0c5504ef96364990a17a132095724ef02608550fba87b3c14e20af90be68318c14aa0c553589828341a1a0c27058b8378c1bbe35fb292e96c4c15ee0c391b4299c8ce2255b1386b094122d6270a71057c85f3418c642130434830e4ce4671a9069c87ce41a8e0ce705f182ebcdaf2525d1b429c44e54c20ae92b0987e8c8a461f1d063d85dac13f61ec2ab09c2fec2ff61ffb0bb5823ac15d60c7b06cd82bec83b20982a109d9d84c82617a12a0983584e82708672c6c5504e1ac20976b209d412412ee727cbc09c2f3410c64ae3055683ab417061f83067187c9c194e099705cb833bc1cfe08df05ba9ef8e19f275e306fb9b41417b221371a4c8381418b23a9d06c7923d4107d75e384009878c1cc208610fc0932141ba649e3841f82f4c1196353ab0f1c33e4990a083f1a9d8891c11960ccb060282f4c3fa60dd30fd9826cc5e314ae38400831c415f21f7529d19598caec60d8105c08334415a21ed1047887d9c2e2e09e73f9182f9c81c60c3936315038e19f21fa706b088e9c18b24885063355d8e9cc64b630b838225c1bce6b63a2b19448a96c708472ab194d8e179a0863045685b8c12de0b5f0b7b835848b195563a2b19d0743d9d4563ba829648ca2c609ef0bbb82f5c4111516384008398410c20d61062b835dc3f014e63857c830e4c0c5566384008300414e20d4104f0820243e0e0a8704a387d1c124e0ac732d190bf2d8c7080106389818c19a20ad10f68823c43ece171704f39fc8c990a0be6b031c2004f746)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e1057885bc42e0e0c87072385d1c3f8e0e27059387c9c114e665b38ddd972c1d0d51bb867c9ccec10d27f3b205d85f643fba7cbb0bb387dbc857546bb86e9838cc17a609330bc583aac12566fdb075150aeeea0a5122be5dc218ce17608e304cb8efd41d5617ab05e9824cc1ba617b33c91887d2e177701b070b98f6c6dd540bbbd9d93ceafe7716d7059b85edcfbd54f3b8fff87bfc152e0b6f0fdf9006af6774ddb3aed983ac2dde665ab99dd54ecc3b5533b8b6b82dbcc1d616eebe9dc30043ffe0b41324d85c9aea7760eb042f554ee15f21fff3f1d833443e0e0ba70fb385b9c122e1f1739e582a5afc77763b0b6b82cdc2f6e465abb1dc7ffcb4761eff05b787efca1b55a3ba21d988ec11ce08af07379a0eac477543b261d9196c172e0cff39ed530ee1a2e0dbf23ed550ee1a3e0b9f232d510ee128e082706539196ad0770af939ed91f6c8cb60a390437823bccb960e76b7edc2f343f860ab504d6833141cc947db857c87fd418de0a7f25edd972c19ed73db857c8360c9b9563db85e582f4c1ba60c2b3c918f5e29bb760eb06bf5d76ec1d60bfeaaedd83ac15fd65db867c8234cd1b579db856a9276c2f42635aa4eddb3ac86b6178ea8edd8bac4ec961db8fff9bb6c1d2e5aeb042b5bb6e19f21fff06a496b6ccdb71737043f9eb6ec1d60b7ead6dd848ca5b56adb857c983ac1ab217f6a96dc7d5c4eca689b30759926c2dfe085f0f779d712a9b7085534e45936e15be2059052a9696cc2d968db857a9236e188e40db13b25436e3ffe465b0faf5036e15f20b590fe785b3ceeb54f5b9a928218aeeb7695b056a87d5c16ce7b5b851782f3ca6b638d1066790d72a6b70ccf31addc96c86b9435ba67588c04f3b95d5b8431831cc14e60c3304999c46c89b25eeb05358e492d2b7715b232d85f5ae2b7615b232d8337ac2b77e5b232d8357afcb70cf906a49996c8cb60de704d797b92ccb70869230d5196e14aa445b2d2dc33e41a927b4522a95c96edf562300a92dc3a8cb1fa09a2a12dc31cc14e60c330499838ac89b2711b0535963f288b70a55382d8aa84987a36d926645c16e179a1fb3063982f4c1866178b0419838ac56724cc928e259e6e15f21fff05ac87d7ab7370bcd0fee9966c17a6178b075587d941cca09a33c918258465720b4322c25966e19f20bcd06e987d2c13960c2b3c918f5c47db650f30fb282b34753a0b431dbb83534140a09ad06928a2aab537256b313e894aa95371fdd3c4d5ca6ea6ba2d9d1180831ec12f6176b04f585fac3dd66afcaa4dd83ac2dfd649bb0758269a893766d318475e26efaba79232c995a26ec1d617fea44dd9bac18ed709b8615824ac17a60933071988224dcc16f1b840082f341ba60ab306158822453560ea304d582eac2f5658bd0fe9828cc1266177304f985ecc10e21fb105588348412d2216504a182fb4651d711b8715907aaa2371fab043582f4c18660eab07159fbaa9c370cf906fc85fe485d6647ca30dc33e4102a481b05a98234c843617d7052a9f7aa84371fff27f59606c14aa4f6b0b738245c3e2e0a973f2587e5ab0371fff32f587d7a90373ca5380dd7fac9bd64beb200ddf7ac9fd64f6aaff5c7ffcafd60a96a7f5c7ffcedd60b26abf5d37acfbd64beb30759dbac3f2e4f6aa5f5c33e42fb243eb2cf593daa87d70d6115625f7ae190e0ba727b55b7ae6d720dcca6f5c331c13ce7b4522f5597aec1d60adea2f5c8224a2461eceacf5c200418e20ad104f3829541ac243a4a0f5c36acfdd729ab075157bae179a0e2b3f2e91362edd760eb075355baeeafa0ea2b375c228ca5d546eb90449d2f2f5d77923134d56bae18020cf90fa083524c1d552eb8fab98bae4be260eaa175cdd24f2457ceb85e282554e9b96cebabb5833e299d70c7b073d825ec2ed60aeb04f585fac2e361eeb23fe5c3ae3ffe51230faf583ae15f209d30b6796daabed70def22a99e5b29ed77b453c919222aaed70c59351159dae15f24f290b8297aa2b6d717cd06319b1ac3f7a087d05098384c1c4e0d270f8b8325c19fe7e6b045e832f42ebe1ef738b58358494d5716b842a8315414aa0cf52d895f9aea8060883047d87bec2ed609eb05b58346c1436629d0bd09c9aa94d751230baf5c9ae6d0a2ef10f7b85d7ca2460cf53c795b1aeff5608bd05e7828bcb0d5646b85e682ed4a9b20db4ac35c333c188e0b6720015c1ae2ed608eb047d8281c62497faba1859e30c97556fab863d839ec12f6176b0575827ac2fd6171b0f7598a72975741cb301585e8470e20af90be68318cc3560c4305218204c18260aa70bcb82fdc18727ec905fd9f02c3ff561aba755833443e0e1f67048b99b129d570ccf05e7982ac197a4a8515448da241bee0e8706bb839dc2dee0987067b8315c18f60e7b04bd85dac15d609eb0bf585c6c3dd6418522a99ed14f06560abb19597cac16ce772aaf95c33dcfa56085524695dcaece5609e1364259caed90a09470fa38209c158e642b052a82154fea5632b865382e5cc4697d2bb8159d4ac13c217072f625d4aefc560e770b7b8261c10ce0c570bbb9154c3eaa7b450fbb989f4f6157e2ba7158251c11ce6c84a715d90acd90a17a7044b8379c102e455306e9820ccf68a1f5505e9830cc2fce5e5d05e5831cc10d66585050b590ae150e092705639154cf68a1f553fa95c0ae3e8e1ee72d62580ae15f267cb04d78337c1bce0ac706af9972c2eed67cb857c98f2c19a21f070fb38245ce7970d9732e587e9ac7970af922e58360c194e0b9726e5c33bc1cfe0df732e5c3564d90945cb84238e1c4179e71cab4e5c289419220d14b8e5c333ca24661cb842a9c6a283970af905e68218c10d25ccb0f96822b415c60a270b8b8225c12de0bbf047f82d7c16b2536306b09452ab9970c712fa587bc414720a470bb38239c3e5e086f0fb7823bc1d5e7505057c82d64a2966f6cafa5dcd2c3f8e0917069b8247c1cfe0d5f06b099b4c3eaa403328915cd2e10027e4b0bc08221c150e0da70bd382b5c126e0db705db82f5c186e4505057c82d64f81a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17a5374b85dac1a760915058a82c3413220dcd074787f2c18b256a0b74bc300416d60d1b35fe833043fd60c91047582cec16294a9795bc82be49e2e4a4706f39025c10ce58e736b388224102e24cd05ac82f1453566317207e88c04142e6b17063d5025e15f20d59055e98c5ade2f7923224d53c5e15f20b592b8bda91c948e58070bbb9639c8bd56b178bb585bd458d17317b93387d5cc62f0c010be69385c3f0a094506a285b9c13ae0aaf068f82c7c922e6cfb0bf75245e1aaa7e1704f287f6ca74e0c3abf0bc37bcde0e5f6ab70bdaaa478014e178600829c4c42e0811060882024181246c7250bc335493b247891c955885e16ce6416a10bc31ec1cf6176b0575823ec1c0e3c011a655905e14e20c633b73834e43e721f67056b832bc18de6827040a83554efce4fe7b323825daefcf0cf904349639cfbce09af3c91884dc18b2085907078213c12066e88bef3c33e4dace20890bd789334535640fd0fd7896c4107608eb0fad9691c1c1e773d062c9b984a0320bd31fe994172edcf0a7106319ea143fea0a0d06868245c1a6e091f352382bdcaace0865056a92a1c102a6d67069f82f14bece20892c73c374c10660e3305e9830cc12660bcb07559e99abecf0cf912668a6ac81fa0cbf12d885bd4107608eb059d836ecf66a21c906478390c18b2630704d15b59efaba5d5b26869599aaacf0cf906af9996cde0e7aeb3c918377c611e0c59042c8323c129e16fd2c9e8b6a443d17667a28290172accf2089178c5999e102a45fb367d5e99e10d6092b14d594c1a94cf6cfb05f35c99e1002098104f085c1c190e0e470ba387f1cca4e5467857c83354b5361f05064282614170a3c011e2a8381c1a0e0aeb04f5833ac113635cabbd3c5e849b4d57a78fff833443ece09170f8b82a5c1b2e4286b9d3d3d6cfcb953a78bb582bac180e0afb1e0083554aa514da7857c87ffce34e0d83065382e5c19fe1eff06ac9991ae34f61270bb49229c3ffe5aa704ff82c9c2e4e0e970fbf9c3ac566230012dbe56a9e157a42a72e538391c19ce0aef345350a9e13c2512305635729ec94e17070fe38389c114e7c4cb253de29ca2460de6bc53da29ca2460cdeb453d591ccc8d48a7a3639a09cd24e5f2720e382af4e2f95f278fff90514ea4e4b2704de8289c112e0bbf0bbf823fc810d4b27a6139949cda4e45c70bd385f9cb4760de6b693c7ffc1d2e45c6ba93c2194157a6dc6b293c200418e20e810b7896f1ad24f1fff05b782af4838e59c6b093c2be43ffe52c723639a09cf44e08e705b7823bc1ab24026bd13d889c2f4e1ee7068b8225cf48e17e6b113c2bd4828a61233fe3823fc984f1fff045382edc14fe09ff061f9116cd1f56827851c82b5c195e0c6f04b79191a804f0af53fe3dbf1c2dc259c6b7e3c200418e2414535e383a042de20a272de3db3ec2d8d6bc7a2e382194db8e664704de822dc1b7e68fb0bef5b71e3ffe0eb70fdf85dfcc9f61fdea2e3d29acd48e70eaace3c291c19ae1f2f0537836bcaa760eaea0e3c23d413de095f066383abc16be0bd732ed8317a8d8f0a8704a387d1c104e09273d2387b1aa58f0ccf057a82be43ffe58c704f085c1c3f8e0e2705938229cf18f0d5921435631e918e16e138755231e15f20d5928a399d1ce68e1ff504138345c14fe52872cc98257ace8f09470473821bc11de5287289183abae68f41452ea38249c112e08ff33235751eaa8e0a870b709291c158d5547bca385e9c176e6646bca3c5b84e28e664725238337ae28f4a4706f35451e1a4e0c973b2382dac2ed608fb06aa88492ec8f2b3125355591e157a4a6ab323c333cd48d464785d79e91e15ea6cfaad23c5bf475196a4785e79b212948f0cf90fec97e1aa48f0c010be682dac3dd62c9d0bb5827ac2dfa1f7d04cd87e6c3fb608fb04bd823b41d06175d05ae823a4b69209e4afc3c2194c10d6f87869d82cec2ed608eb045d831ec10b6083b1fd85ae1e2d861734a5c3c5f343e9a0b6b0fb587bac2ed608eb04f587e6c3fb60d3b0fdd8246c2f76097b0574833a48d0e08ed201e82ea411ba0cdd04d8827941bca0e7505e282fd28d0f17cd0fbe8227412296a87840183a52950f68fb06ef5ca1e2f422a30a943cacc453326002a143c2be4f89a4c850f8283214130a0b851e008f1541c0e0d070575827ac19d6089b32965821ede0e6552a043d576c900e710705ef5bc1e1ba60833071982f4c1866093305e583aac10d6092b266494c1eadd609a2b183c33e41d5609ab06d582f4c3fa60c330fd98272c3f561ecb064587f2ce4065f84b883c2be4179a1f2d2aed82d7c11ea64070b7b8356415f27c4d264287c14190a098505c28f00478aa0e0706839017415d609eb0bd0833ac1136429cb203c2be416b27cfabc03c2354b00f65dd22be9ca6a900f0cf906a482bd415f277fb05ac9bb0c16be0a553e7d5dfee15f265cb0b7b59fee19f21fd905ec8af643ffe63fb074b821fcb5b563fb8fab983aa87f760eb0f775f7ee2e8e16e704eb822bc173e65daaafdd83ac3f2d65fb8fff94cea8bf77b4528fd5e7eec1d61f9eacfdc7ffc3e920eb73075821daa3f708010fff85e043e920887054385e9c15ae09d7069b822dc1d6e0bb71c389bb0c17ae42fb36429458a85f7796d05eb5f3ee10ca0d613a0e5b3eed77664fb064382e9cd1b564fb8fff9a3ec164e0a97346d5a3eea1f609e10f839a36aa1f70af92a3d83564a6f64f7b04539a36a9ef7577b0b839a36aaef7477b07139a36a8ef75b7b0ba39a36ab6f74b7b0fe39a36a96f75bbb07239a36aa6f708010638833e419a20ad10b6887b443ece16e7048b87c5c1b2e1f0104f382af43fb25a7b060b82ec41b660c330fe582d54aeb20dcd159885c348ab21fe6ad3dc218c17620eb306d99651417a60c3306c582b2c3f561fcb36f5991aaa8f757bb27dd981ecd1b60cd10fb385b9c122e1f172f61581ee2e0e0e470ba387f1c1c4e5ec2a7ddc229c1b2e68daabddd996c2eed67bb85ac9bb0a8f77635b1c689e772b77765cb057c5aeee18e20af90fff82194a376) (ReplayFast.packedGroup 6 0x77af85b39601aaf5f0c27058b9aebc1abe16e13b975aebe10ca7daea5d7d4abc8b5e0c27058b8357cfb5f6a47254d82bdadb5f55af24d79154cc95d55af853285b74a79145afbb2b9c6bc10d261cab4d7c379cd90949afb75782f32e35f0bcd395783154c8260a6522a99babe1ba60833071982f4c186609330755821ac125673a704d15cabece5e1776a957dc2bc157a2301063d85dac2fd649d9339782bdc969d64af9476893b41d4609a31b368350cc05170af8600829c4de5e0811060883024942d6f2fb69795cbcee5f672f057b55cbe16ce5466b397df574bab6208914768bc641d660bd3061587eac53564f5b12768d9b2da5f0b6705e790a1aea5f0a71057c8318cde9e0a0d0706824341a1a0c27058b837c417e20de3069f9833c178a5fcf055e85b84d45e4b8704c29491ad45f722f0bb5930bae45f0e1b069d826ec13f6091534e587df4dced4c2f857c85f3411760c7b3fe7823b43efa0915059d9be1c11d60985067d9635aff9f09a5354357f3e2f9a0af737679d73c5de238d105b587bac2ed609eb35db87f6c1a7609bb04bd832fc2dca091525fc8adc2eb9f0c013b6788c0418f6097b0bb5827ac3fb60d3b0f7587b94d3960cc10bd293b3add9f16f52767daedc197d76cf860082be4d76e0cbf12d885bd43fb6083b1c659ed642ed608eb05b582eec18f60b3b06dd9a72c126a0cc10bd28e02410ea364b075082e143ea160cf86af97d3ce1ee0af6afa7c21a4b7ad6f4fb6a794d3cd69e474f236b9043a8e9f1777208785e84b0156b4fb9a792d3e10ce5806b9a7c5b84821d534f84c39872ca5ad434f845d9c1ac19755d4fb5a482c52da9f0c010538821a4b11e0add2c278204418220e1104e39513c158e2301051e915f4178a0c7b053d85dac11d617eb069d85eec160e0b150b7e91684170e0e9305a885e8415ca08e535db9463c178d544fab3b9e13cf6ae6f16bc27de95c19f1584fa4478300414e20c631180915f418f60a7b073d825ec5b3a176b047582bac13d617eb04dd85eec1c0e1eeb357e827441ba20bd1040b82f14821e0ae50472834d4d76e0d8d050b8344c18ea0c53043a5463e18e20cf905e683164a0326c5930be9c26c7fa639730619821c43f6209ad065c831cc19160931132e8341442525a7d04f983624146609f105d582c2454e5588f9e749c23c911f70f70f675c23ed76e6f0f3f878205cf3b97f0fbe758285cf3b96f0f84e39c974178d770f8fff9043c148e08e7066b85b5c115e0e6f05b7823bcd21e650f040a90a1cb00e0e77075798b4cf9f5650f86d79643c8f760eaeac87c2954d775690f842a82b5419aa0eaf35dd836ba821f17cd063187ffcd7ee0e6d04b6835b43f7a087d07138325c116e1f7f2a4d9703c10aa0cd5367d85f7ab81f4c0f246d85f7a981f0af92bfb82a0c170a75a8a207c33e410c60ea3288d9c46c1d567229061982f4c2df20a7904b59fd24de361ee2abfbc23ec3df6176b04f58286c9ced6bf785b39cfda97ef60eb042b5cfde10021fff347b83a04190e174705938229c1c024feb04519a7dc10aa0cd532935a7de83ee65270b6382954c3ef47bb0663507de19f2081521439519cb00e0e87056e8331c2fb20af906b09b3dc1b0e09910b7e9ef44170a088528de8ad52d9ef0cf9062c9d00cc90a501914338b39c76425306b47bd83dc4ec948f7842a9291ae1ef6ed72d8997e1ac1ef17cd26bb967eceeee67770fb69d4eaeeef17cd0bb69a26aceef1f5730759b2142fee7377376182b7ae6ef0865332d828fc19aa7d77be7d8358418aa6412a6bbc228cbcee1f4904eb82edcf2ef08950faa91eecd3920bd7062b83584ecce0a553209579de112a4676b73bc38c4d70d4e7785b58346c6b955677862a9639cf5d54677ac5b9e6dc3eae1f552e3b989dcf0ee71a8b13bc2054d9f60a552bdd571dea8ee08153ddb82fdc8f755477bc3b82fdcb00e1f76bc3bc33e42fb27bb70fab9aedcbf6e57172c0396c4c3d9d5fb7845f87afce59267b722db8337acf6f16f507529cdf2f76f4db732ed830fad76f425b335b8a6ac1856092b05e9824cc1d660e332375536de3eae47bb332d8317c8b6f5b1325235e6de18020cf90be683514168a1f6d0bcf829b416ee17d90faa972dc15ba65db3d5b59ade946e2089207e5eade19f217ef3feb8313cafae085906879ed5c41126598ae5bc2be4cbb617ef26cc82e142e0a088507429cca2b16f0c01053885f3418c608692b1b87d54dc6e09450ba285e7c2fde081f2a1d837bc157a79590fed820ec1876176b047582bac1a360c0706dd8206c15f62b551e00823443ea20e8304c18294414060a09068982a2419120c930b9a5b8de3eae69c93bad830faac6f0815066a87d5c2f9a743705b6966a2946f0dd30419838cc17a60c33049983aac10d6092b292d5d0de18020af90be69b214128a0d452deb837bc157a09e526cc82e14d4b97fd7848183944ced624b5370b94782afaf16fd04c893924c952324cadebd735c3eae1fff2eeb82c7c193e0e9f3eebd872c948d5dd7853887ffce3ae0c09069385c9c3d8e0987066a9a35cc39677a6b8ebc7ffcbdae1ef7057b91d5c13ed5ed7a76b89d92ddaf0c55252353b5e14e27ad70ff88325c8ead46d7a7229de9af5af0c63316b8284c2fbe0cd52cd454b5eef4e7656b16bc318cd48e081323ab5735e3ffe0d47067387b5c155e0d6f0bb782bbc9fcd58d7b7a985f32d1af0c01053887ffc1682174104088304410120c09069385c9c154e465704c351d5e9c8a4a46bdabc31c419f20bcd04318374c2fa6083307199f57417a61fd30619824cc3e160bcb045583aac1b96086b04958a6acbcb209a30751826b4b1fa0dc3143b87d0aecaf4c5706939e00cd4ad4657a3c49fd4af4af0c59042c9c822d4af0cf90fec9291cc62e0ac71180831ec2ed617eb24ec5315e19f217cd063192a5c3f7a0c7d064b9500c3fb24a470baf96e5c3dee0abd1092823ec3df6176b04f582dac1a360a1b214e56e5e19f258e710449b59c499a173f37118a6ac178a40fd055f85bd43dca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca81063797b0b95039281067797b0be5030cf973808234c5da99281e14082354199e5806e140c2d5579020baf2f4f6f206cbb6e700ee40c2bd5ce019c81867c8318c3fea09130fe38245c1a6e173704378247c163e0bbf0bdf839fc12fe0d49067cb9c04114608d3057a87f6470e2ff0106af9291c8cb6085533378377bfe030cf973808234d5e0268db06ef6bc0619f2a90173808228c11a60815046a9d4bbce030cf90fff83524cbf67d3b2cfd9b37ccdb6f50113b29dddc3eae8c012afd9376c97ee75db21fd9e7ecabb660eb042f82be416b279db056f9936c40b2615efa80c7ffdca02c50125fb83a5bca031fff244d826db8a038c0113b2983aceeee43fb356d8217ceb89a90186ea87dd419f2b801046985fe4180a0e0504829f4ecb3f66cdf32fd87d5c3ffe8c0147009576c2efd8e01cd0089d94eeee55fb30759376c97ee75db3cfd8217cf9be7e852906668063ffe0855610087bfc13fe0a97074b85dbc153e0e9f043fad003840377772afd983acf5b64bf73aed9e7ec87f6085f6a00630063ffe549b0fbf6d0064ecad401b0759376d08026adb2a6d85fdb08034e1b2f4f82b7b70030c71043187ffcfcfe1ef1051c838e412720a4704a385d9c11ce0cd70b6b87cbc115e086f0537839bc16de1f6f047782dc43ee20d630bb1985fc15f20b592cbf9b21419f20e770bec967fc19aa0ad506d783abc2e1a61feacffd1bfc1b5e170d30ff97a7c1d5d61ff867c87f74c7b66bbb046282b34140a5b9b235d9d3fa8dff0cf9040a9601c1d5e1fdd317f82814f9f562ffba7f8374c17a60b330bf982caceefd74ffbc919bdfc17a60c2b3f368312c14960a33049982eac1be609a306b482d0c76ed6f7f857985e2c937d777f85e687ffc1ba60e33157d82f4c1266096105b982bcc1d56092b0b888268c1d460b4304d6835f410ba1fe91641829a2b2ff08553642839dcbd3e630b0757585fe19f20d4932fd5f9fe18e208630fff9f6fc3fea080d060685f1c104e0e17068b824dc166e0c6f070f8347c137e0dbf0fdf831fc14fe0cf906a49376c3d9a0bcb0be587f2c17a61fd306198374c1856177306d987bcc19f20af90fec92f6c179a2089388d8a6acbdd60871042e89bb442c97dbf867c966fc100a67faa6dfc2a1c3e8e0ca70f6383354d63d79bf840a9dbbab37f0cf906a4946fa937f296b06b45c6fe14aa4cbea8dfc20043ffe533f06c082e0419a21f0705d387d9c2dce09170b8b87c5c152e099706cb957ece17e08553a5f82f9cb21e4cbfaf4f8279ae97f0af9040a9e2fcf18e1fa6bc5fc2be416b2580731698279ae17f4a67359f821a419aa38712c038279c3fba0d61067c82be4e57a0c59220f8319ad67f0af90fd383564af4d533f857c82f3410c61fff2df79a0fc155a0ead0fb187c9c194e0b970bdb833bc173e0e7f067f830b41a5a1eff3aed8efd41d560dab05e9830cc1ba61fcb261f837342e1a083f06aa881b416b26a4706fb9e48c887d4c3f842a9e0fc1bee20891036510feb00e08debc1fc2be41ab269c8b41fc200415f21fff30ef85e043e920887054385e9c15ae09d7069b87cdc116e0eb72cfd8228cc7be0c5706ac9a91ac7bf0af926ef9999c3fae523d2ff75377e15f2085538ef85e8416b25e9f05eb829549ede1fd6b8efd7a7cb1e60bd6b0efc7ffcf6be7d3b3b6f826dca3b60dfebb6fc7d5cabb660eb3cfd90fecf5b672df06aa9337ae5bf0a3f2c879606c16aa4cdebe6fdab6ccc8e17f6b66fc321c9fd54cdf8fab9576ca9364feb30759e7ec97ee085f2ddd85fdcbebe0a3f2c8797a7caf755f5f857c82054aebe0b592c0355d7e15f2581b05ac9f5daf6bf0af90fff8228cbcbe09bd05138249c112e0cb704b78227c177e177f240382f7cf18e0af90b7b82d64f00e4087296982d7ac2bf08653e7d83584e5f95e5f840082be43ffe4e9f042a9117c130209e10b838321c1c8e17470fe38389c164e5bbb074382d648f76781f0663989dcb625445fb2cf9b6bcce5e0ccf0fab89d9415f217cd06319ae7c12da0a1306938325c3dee175f06ac82af4a7fa2124b5cfc2be4873e098706ac9976cd63d439fb0919b67ccbb64feeb6cfd976ce6de0ddf0bf392312cb3f1fff0fc287d1c3dce0dd706578247c3e3e0a9f300f827bcbd3f0af905ac91eea9d3f0801057c82f343ffe549f0fc282114188a0b470fa387b9c1bae0caf048f87c7c153e728733dd9607aa93f7e1f224f5927e3ffe709ea24fc7ffcca3e666730919bc7ce13f0d47067387b5c155e0d6f27f385dbade3f1f570fff820bc18c61f55358f9347c1426631eb58fc30042e820d27233787b1ac63f17cd268f825b4192e59a90f7b5347e9fde466f37f787ddaca3f0af90fff827842e0e0c87072385d1c3f8e0e2738dd82c9afc3f0cf9057c87ffc10d2672f04f085c1c190e0e470ba387f1c1c4e0b27329382d6419aa58070663835843fba2db3062c8361c883f16fd37485e07e18aa61f6ac0fc2be413de5e6f3bb787f7465c1601f857c8295417de5fef85ac9dbbadfdf57ef352353fbe155e7bef0bf755fbe14e217f10bf39efbe1aaa76eeadf7c5f3418c61fff05b685db41b06081306098229c154e179705db8367c11fe09ff344d927bcce5e0bf6a4f7c2be41ab26eef066f97bbc91b60c3eaf77c2354b3516eefb6d797e1a9ddf0869236b5dbbe10020cf905e69cdbc2f0208c9066482a1c2f4e09d7069b87f64b00e0bd727b785e84850e0c570fee825a415e61ef304f982f4c18660a330fd587f2c17567ddd320994c1a9edf476f3bb7c2b743fba4e45398b51dbe9aee428706ea936348a0a0c56b9b7c2004179a666f0fc282114188a1f470f738247cd2de17a139439601cc02a09eeb4b7cade4b00e09ef373790a1c1aee5b133e7d579be57420e64b737c3154c47a0e65056e9db9accdf16cf2337c33e43fb2752f25d795ebc84de0865254d9f75a84df4c6f05638379cd90a72aea637c300414e277af0408830441c22486f33978261a90df17cd055e9085c869e4faf047687df42f8a5d4ea7d7c200c8cb9) (ReplayFast.packedGroup 5 0xd870b7e8264415f2884127487848710825ec2d090f05043eae1fff631085c9c2ede087f7b1087d7ddb82086977e07d8863ffe08654c10a9885e28209f6d310c21a5e041c6218631a720594420e1306938e1c5db82086966e072887e442086976e07c88615f2cc216e1083565844280210563708871082cdc10673a4a04135ddc21c42085ddc130e09774760730873042d42104bba55043eedd4218538833e415f2e70104518234c1ab288210404936fb30430cf973808234c102a590ec410d927d9b81f021867c87ffdce0208d30faf9196cc246bc40c010c7ffd5f8217270bb7821fddf83612363c06bf0618020a71067c82be5ce0208d34420a72041ab20abd7ee082044182208090693abc048d8e08552d1191e242fd60a1b0bb5827ac18f60c070f7d89783fb83884166e08339c1ade9680f6e0e0d0410ca81c0e6e0e87050682a9c172e08325d588217def2e0c33e5ce0208a30469a6705848248f73337667062fce8c41062f6a70619f2e7010469a2104102a590f06f385d7cd909a1c18432b1e0503831fff4420bdb0413ee0af704c3825dc3dee8ec1843397b0bed830cf90fffb9c0411a66bb70417833e5ce0208d34e409236c19f20af90be68318d5202e7010469a210566820ad575a08e1c50e821fbd043e831f414fa0c97043685cfc2fbe5c0f05e285e84e4d61761067082dac3ed6176b0475834ec11f6179b056d8376c162a0915109282a0c13220d51074882c3415ba1f0504c283a3c17325559062c8ab94169e0e8930be916f4881e1fb105978270c95198741867cb9c04114608d33cdfa4903d6830af944208339c1ade0b5965406cd0614e2884104048349c3d8e7803578060d0619f2e7010469989dc3eae1fff72a0827dc2eee1f7704bb87bdd2a8338715c20795063ffe854178a087d7b0a830cf973808228c11a6f14104d799e6c2ebec841062f7c50619f2e70104699c3dc1ac208552a0e7050619f217cd063187ffd5202e701046985db43fc60813060982a9c2f2e09ff1c389cfdd94820bf775208337cc4ee1f55387b7a90710820ad53dad7290619f2e70104518234d10824eeec920e210418be17e72f61709071082af0134d785ddb78830cf973808228c11a65bd6d620c3555108259a8c620c33e55202e70104518234d108208f52c8787ddc8dae68f6dc20c33e5ce0208a30469823d590830d553cdf6210619f217cd0fff87e143eda17470b73822bc1a3e089f064f83a7c173e179f06a482be416b20cf973808228c11a60af53efd93fbb8f030cf95480b9c0411a616e13b8766e0610020c71057c87ffc19a20ad10b6887c1c174e1f670b738245c3e2e0a9706cb96eec3f4e0b59067cb9c0411a6dc8178c09996c13ce1fdd296982ec41d660db30bd982f4c186609330fd587f2c2f565306f8c0c33e5ce0208d305d883acc1b6617b305e9830cc12660c2b0fd587f2c2f5629ab298382154e37e580705f365a06179ae7016d4087cb412de48073c0382f7bb503ea81065797b0bd503)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2aa11a0c829a3b4c3c3a1057c6698610020af905e687ffd1082afa1042283114168e1f47057387b9c1bae1f2f06578387c123e171f0f8f82a7c133e0d9f7090827bd48c265cb06bb6918619f2e70104518234c2fb21fdd6430821541a92601ee430c33e5ce0208d3073285e2c10960c4b05e9830cc14661fb30fd587f2c17562aa129836be863ffedda1051c8291c128e1767047385b5c10de0a6f073782dbc3ede08ef7ed082195c7420869067c9d4141a9251234c1092bf3c7430af9073bb0e861ab2884136427f68710825ec30757776863ffe8da10f7f87efc2efeeb20c6d0c2f35ce0288414e40a7a843e5a09bd05138249c2e2e0897065b825bc11fe4807709082f7c16be0cf9057ca21041a924087042a83154b6260b59214385bdb3d430cf905e68218dce0208d36c508360c170608e30f938329c132e0b970bdb833bc19fe0e6305b1b848411be0d490feca608477ea0eab04d5836ac2f560bd30fe9830cc12660dd30fd98272c15561ecb0fe585ecc8aa6f28132e49e2a4b17a0c550f668ff341a99d8a186388218dd642080d060685f1c104e0e17068b82cdc18de0dbf053fb848412be0cf9057cb9c0411a6884106a4a60843d9a09df05e582f4c1ba6655322a98215418aa504905ac90a1c19edeb21867cb9c041a921fd90400833e415f21fff5480b9c0411a688414dc0a848413c2170706438391c3f8e0e2705938229c1c02e1210663a60842d8e0b5921439cfdc19aa0e870bd087f74d9ee) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe7014d3087d2411920cc9044382a1c1b4e17a7066b82b5c126e0d37045b83adc1b6e0bb7709082f5c3fb20af97380b698418ae1fdd633082d6510827976e330c33e4140a) (ReplayFast.packedGroup 0 0x39c0415ea0801067c82f343ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 12 ||| pos 26 ||| neg 48 ||| neg 72 ||| pos 76 ||| pos 90 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| pos 26 ||| neg 48 ||| neg 72 ||| pos 76 ||| pos 90 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| pos 26 ||| neg 48 ||| neg 72 ||| pos 76 ||| pos 90 ||| neg 103)) (b8 : f 8 = false) (b12 : f 12 = true) (b26 : f 26 = false) (b48 : f 48 = true) (b72 : f 72 = true) (b76 : f 76 = false) (b90 : f 90 = false) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 52, 97, 145, 152, 180, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| pos 26 ||| neg 48 ||| neg 72 ||| pos 76 ||| pos 90 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 25 ||| 2 ^ 52 ||| 2 ^ 97 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 180 ||| 2 ^ 207).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h52 : (2 ^ 52 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h25, h52, h97, h145, h152, h180, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 52/2=26 by decide, show 52%2=0 by decide] at ek; simp [b26] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b26 : CertH5.Sinz.extAssign p w 26 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, true, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b26 b48 b72 b76 b90 b103
