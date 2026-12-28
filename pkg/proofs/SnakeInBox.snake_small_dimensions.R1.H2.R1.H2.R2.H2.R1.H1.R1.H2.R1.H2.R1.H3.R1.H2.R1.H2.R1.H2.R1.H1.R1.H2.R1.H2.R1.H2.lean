import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 1275125763)))) (.fork (.fork (leaf 2348867587) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9866109059)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) (.fork (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 1155085) (.fork (leaf 24740957888517) (leaf 42333143932933)))) (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (leaf 112710479093893) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114908697059469) (.fork (leaf 114909770817677) (leaf 120899075936032527735685256))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 29139004465157) (leaf 83418980732527781374738436))) (.fork (leaf 83418980840616371656237074) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)))))) (.fork (.fork (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463))) (.fork (.fork (leaf 47832447049751) (leaf 84022336846697872777953286)) (.fork (leaf 84023517438318590189256710) (leaf 87421443301511))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423)))) (.fork (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48929945329673))) (.fork (leaf 48932092846089) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 6107127827))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 86322065875085))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005338427527))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 22542605918217) (.fork (leaf 57727112241161) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 129204361732267))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460010125))))) (.fork (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 131403384971407)))) (.fork (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 131403384938639))) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 106114751783081) (leaf 106114751766697))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 106114751733905) (leaf 132504104607913))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607889) (.fork (leaf 92484965266054652776169490) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 29140480991253))) (.fork (leaf 64324987412517) (.fork (leaf 33538661720085) (leaf 64325524299813))))) (.fork (.fork (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702322573477) (.fork (leaf 103915996881045) (leaf 134702859460773))) (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 34638307680295) (.fork (leaf 30239992635415) (leaf 65424633258023))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841255))) (.fork (leaf 135802505322675) (.fork (leaf 135801968418983) (leaf 135802505322663)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 69823350956079))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64))) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))))) (.fork (.fork (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 55530505183301) (leaf 42336097181701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 136616439954784637960077444) (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676))) (.fork (leaf 1630279) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 127008023060679) (leaf 118210990497927)))))) (.fork (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 44535120453641)))) (.fork (.fork (leaf 44535120437257) (.fork (leaf 57729796874249) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (leaf 51132727140421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (.fork (leaf 51132727140365) (leaf 59928820162573))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (leaf 130305886822541) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1712209) (leaf 53331750395977))) (.fork (leaf 101553901283135817486237712) (.fork (leaf 132505178579145) (leaf 132505178579089)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 121510330785941) (leaf 121510599237829)))))) (.fork (.fork (.fork (.fork (leaf 134705007239381) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65427317907527))) (.fork (leaf 52232641372183) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 135804653084887) (.fork (leaf 135804250415255) (leaf 118211661586583)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 103972048106303450790821912) (.fork (leaf 119311441764553) (leaf 136903762043093))) (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201))))) (.fork (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904)))) (.fork (.fork (leaf 142661511833270045606740120) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003676356763)))))) (.fork (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 105181121517887267174711324) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 143871470702081848601379020) (.fork (leaf 143871470702081848601313436) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855))) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)))) (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 53332690018385))) (.fork (.fork (leaf 53332690018337) (leaf 70925010280529)) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))))) (.fork (.fork (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (leaf 128108474425541)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633))) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))))) (.fork (.fork (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899561) (leaf 128108474212521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (leaf 136904835670185) (.fork (leaf 147498100627510491568734376) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))))) (.fork (.fork (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 110621361578709332567834702))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727)))) (.fork (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107217) (leaf 132507192107185))) (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 141303419314385))))) (.fork (.fork (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (leaf 138005287166179))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213253971786519461942))) (.fork (leaf 113039213253971785714155574) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 151729562424653919393988790))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8523833459))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755)))))) (.fork (.fork (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (leaf 69827243663455)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975))) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969))))) (.fork (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))) (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337))) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4325653)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (leaf 4342041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (.fork (leaf 4243773) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4309317))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (leaf 4260169))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227417)))) (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4227425)))))) (.fork (.fork (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4227433))) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4276597) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4276599) (.fork (leaf 4227449) (leaf 4260217))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4505997))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4505999) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4440469) (.fork (leaf 4522389) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4538779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4555173) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4555189))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4522429))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))))) (.fork (.fork (.fork (leaf 4522431) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4506053))) (.fork (.fork (leaf 4538821) (leaf 4407751)) (.fork (leaf 4456903) (leaf 4473287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 4538837) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4424153) (leaf 4473305)))) (.fork (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (leaf 4473337)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 12080021515)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))) (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 876555) (leaf 1925131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))) (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 876563) (leaf 1925139)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256)))))) (.fork (.fork (.fork (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (leaf 13423108168))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))))) (.fork (.fork (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 116559507521576))))) (.fork (.fork (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))) (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 11543207980) (leaf 12550766636))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))) (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 117659287601196)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 117659421818926))) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677818926)))))) (.fork (.fork (.fork (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476))) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (leaf 117659958689846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))) (.fork (.fork (.fork (leaf 13423304776) (.fork (leaf 13691740236) (leaf 13825065019))) (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (leaf 1925187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 116561923440716)))))) (.fork (.fork (.fork (.fork (leaf 117661435084876) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 13691084876) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 117661569302606))) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 13825302606))))) (.fork (.fork (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796)))) (.fork (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796))) (.fork (.fork (leaf 15772319828) (leaf 131955623329876)) (.fork (leaf 14228021332) (leaf 16309190740))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390))) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))))) (.fork (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16108052592))) (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (leaf 16644923512)))))) (.fork (.fork (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 39193231434)))) (.fork (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39595999320))) (.fork (leaf 39998783592) (.fork (leaf 40133034092) (leaf 40401535092))))) (.fork (.fork (.fork (leaf 5866057) (.fork (leaf 48861127243) (leaf 49666531917))) (.fork (leaf 50471936591) (.fork (leaf 6243057) (leaf 6324987)))) (.fork (.fork (leaf 52619682389) (.fork (leaf 6505233) (leaf 6431319))) (.fork (.fork (leaf 6587163) (leaf 6595163)) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9291934c23b412d214409e34c500472121fe90b34874a42881286993088798a60d3148d1454481a63c5a17ff040582d2c11aa0b550b768537267531e2d0511822b4295a1ca29ad4c5fcc28161d930e29820cc2fa63ea98e38856c413621c091d54c5a242ee12aa98bb887934394522a98eee82b7411d92ca9900085102695314ab0a20492a6394608130a324a2a63d563c411054c2cac2956172b0e5586fec2c0e31d09594c51ec5f1223298e5585fac74a12d298a21853d26a53140109f585fac2e561cab0b75852ac5c5314711b14c5944288126298b9584faa74531fff0a668233444531c71051187ffc2c9a0a4d1c14c5dc4394616330b29828aa7f933dc904388a1243fa213eb164885cac37f631d09ee4c5bac3bd6172b04d58701c280e31d098e4c71c414461fff0fc58212c3b261793041987f2c2a1617710e5187934146924c98a00824b472121f2104b48a74413a92f498be8853e26e9316b50a8a8275446921ef505da48d262c461fff04e6883426a930b25049687f6472121fe90b7e85ca466112e498e928288c3a0a3fb10fae8770c44931d631e24c6f8c39452c498496857543baa085514e84a12614e208710a3887f447e212f898a00829c43f76147b053d85cac395609ab0b7585fac3d5608710a38871442ca23e898bf887f44288136898f71827124d13092d0b8d823ec5e1132898a0087eec14f6172b04d585bac2e361eab0a3887fa47e131ec10a204bc263dfa16fd1384ce4243fd20a1d1984c7e7411d923098a0085bac2e36087105908e426164a1fd90bf44c42629920b249084c5cac395616eb041d85fac2baa3a510b90821c2441315d50eea85bf43dfa179d0e0e823b250131401047d873ec2e561cab059584fac13d61c3b1c784cfc628021fbb0a3d829ec2e561cab04d585bac107617eb0f558e3c25de314010e038581c3c0e172b0e55826ac2dd6083b0a5587fac71e31dd50a208e9446ae120f18b95823ea7ee314010dfd8201c280e172b0b55826ac16560a3b0ef58fa826ae309c10a38495c6280209eb0e1d8c5c610e217210aea4f9c611f61cfb0b95872ac3f761c070ffd8b14244e317710e668728a58e31c710e9287ffc129215490bb84c1c6286217f09038c764c3f953fb18e92874143eba1d5509e18502c67631c530de548ec6125a179d0e2a4b6c6164a1d7d17108e6c62a4a1ce494d8c20e4164931b18a00829c414a2145112a84dac6125a23d10b114eac628020a710e038581c3c0e172b0e55826ac2dd614ab0ff5898c241631401053886fec280e172b04d582cac27d61deb13184f4c628020a710fdd851ec14f6172b0e55826ac2dd617eb0f55898c610e214710a20850c478a122318b958701a786314411618c54543ba93431851887e5410e23ca10aea4c0c613560a311a504ff46164a09250b66859224fa3092d0e118508c3e063c9091e8c708c284609430ea18798c3a0608ec94e8c245411d931d184968588c38461423058187c0c75a322110f314ab462c460b030b71825d279a334510b114b3462e5613eb1d2849346125a1c230a1187c0c422120d18e3a859d439c6174c9ba8c51944ea317c50bb84ed4628020a710438851c428621c510b28895462fe214410bf58c546395614aa90a8c701c5922172b0a18899462dd608709d28c29c4164a0b490fa485fc278a308510bf84b1467a2216229a28c23ec39f6172b0e558701c3ff63f918e118508c1606229093c8c588c3f76147b0b95872ac11f61bfb0b03853f43846142305818d44243231623047d873ec2e561cab0fdd8701c3ff63e109148c250c3cc53c918ea1823b259230a710e038781c2e5609ab0b7587fac48213f118e2885fc25e230a71047d873ec2e561cab09f5827ac48213d118a11894446a2316130f3149446125a1c230a118740c42230b9d04764f846384626111b08c538c3cc5261184968708c2846141d1108c790c11d93c11856286fd43a261ce49208c5fc438a214709408c288c3ffe1c8b0fe585dd46fc308cd0e5149f863b261f8a9df0c5cac2dd52be184968588c2b7a0bbd18604b78628020a710e038781c2e5609ab0ab587fac3c22091104908918275c314010b7d8fe84135609210fb58784269c314010538823ec39f616fb0b95872ac13560b2b09f5827ac3ed6366099b0c500414e21c070b038781c2e561cab04d5855ac2dd614ab0ff58d9863c2209110a208730416c21db11e30c7e242fe12c618538870c448c313e10ed8874242fe130618f7e8b8842df93fa18538823ec39f616fb0b95872ac135613eb04f587dac3b621e11048887424634313e10bf848686106217f09f50c510428e209c10eea49a8628021cc10b60851c43baa3ca18af58b2862d560a3a9a50c77ac10e124a18538870c427c21db10a2885fc27e430b250b118f48414fa1e630ff087b8c384a1ce49e90c24b411da1c1d0eea87b543e1a0a549890c74943b8a1ea9052c4b886125a16230b3e879f411da09bd0f31488863a4a1e450de485c62684314011ce0872ac2956147b11e085bec13561f6b13e0c784412221be119e0c5d84288123c1849687bf42dfa1dbd12e0c59f411d939c1853882dac2fd61e11048885f8411c217f09360c74943db229409560c24b427ba16dd04764f306125a16230f7e85bf43b7a17bd1860c23b414fa1e629fa0c29c4164a0b6b0bf582b6c39f61e11048887bf411c21c990bf88512439c929418e92877143d521f989f20c200438e21e1f055f8f602748314010496824a42a5238009e20c26ac14f52c418a008701c2c0e172b0e5585c6c29561fe90bf4824a42cd214409dc0c200438e20b2f05d78f606110217710fc98960610a61c329cc0c29c4164a16230b8d87c6c1136172b0455872ac27d6159b0e038266c16d60adb1a808cc0439ca16250f1285fc43cc608e10bde870442cb209989980c2c942c460a930f498798a6a030a7105928588c158a16c50e3285fc43cc617e10f3e8736274031401049687fa42fd209290a94871a414d2380184768a00628820a7b1000c26ac3d55) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e2d0511857f43bfa1bfd0427878bc159e170f0ee2820143c8a1779055c8ab562ee61d930ab948b5638e21d25051187e4c10a61c330a1585dc4394609450de28d9526eab0a710b1185e34109a147499aac526c44312355840087ffc11023b8105c9853345672179305994855610fa0a1d0ff44b95611561f1a9b2ac74942b261f930ec98214c39e6142b1ef24b156125a0a1b0b8d823ec3fd214fd102ac287415513f959174873ea5f2b14010a6c854843eb13b958e9287914379224950e744f65628022e951fdc86fec280e172b04d582cac3bd63c94974ac50043f760a7b0b95826ac2dd61eab1e4ac21c428e21c311b1449256156616b30ec985e4c3ce61d73051c82ae26e2b1d930e7949c5611023b158ec98564a562b1ef504ea4cc562a861e62918ac701c2c0e172b0e5586fec28f63fb8948ac24b43846142318e887c0c380e08ed0b95851742e363908910ac79f414fa1768960ac21f414fa14fc920ac74943d521dc5180ac74943c8a1bc90e748df9615661eb30ec98214c3f9616f31ef2c9da428c92de58a0082c942c4617ff1fb2851fc144e1c6f0edf85324514a1c930b498798c380e16070f0385cac395609ab0b75852ac3fd630989fb2c500414e20b2504c982abc6cca14610e308509c2a4e14c9041c870442ad60b6b0b95872ac3f7639389b32c2c94768a3cb90a1185324164a092d0b118a294167a173d0e368768c107231a50a7e879e411f61cfb0b95872ac27d61dfb04f58a464158525a58fdd8ca242e56230898d2c2c94125a16231da289294167a173d0517853f429921cfb1be28d296395609ea9252c2c94299228a597c48ac62614b17ff0def850f43eed2f258bff87a9c287a0a169d92c2c94125a17ff1092850f413ba17dd0a3f8289c38de1dbf161248496164a092d0bff8561c3cee1ef70b7b857dc3bba0add1612c53245f1208ec9212c5ffc404a1ef7041e875da404b17ff0a1e828f4133d37c58538821c428e21c310418871446a5217f096e2c5004125a16eb0af585cac2d560b2b0a4d8e4243fd226c58b34879a45ed12ac58ac282a143d9d22c58e55851ea798b1ed70ba1854da698b0b250ac287a143bed28c585388588c108a1c451cac4bd162dd637458b95872ea4e8b3be10fdd4ed16125a16230bfe8755c79721c2296a2c520c384535458a028771428c939458b8d87aac78d131458ed9871cc66713e458400852842d4208809322c2c9429ca215119804c9162c6237849122cfe1416493c458e9287aa43b8a0b789222c2c9429860a2519424c11610762cd1194c4fe162f7a16c504cc4de16164a14c30512877e439ca08c50b1c4f6162c461fbb0a3d89e442e561cab0dfd8581c28461c2304a18d8424d0b0b5d132c4ea1611762a85845587baa650b27e90dfa86fe43f2a0b689a42c500414e2092d0b1187ffc139a09b50b7e87bf47982240505518584c1226087d048a85074143a36050a208e7e42e9a0b090f84877026c0b1401053887e5437ea1e31049085fc43c221509155c4901628020a710592824b42c461e6304be8538c65f216e30bca82e7473f2144110bc85fc4119224f89cfcc500414e2151504ba8730412a20a11048882e242fe12af98e5582b6a65f3092d117cc2eb42c460aa304de8936249f3140105928588c56f21e63053e8297429fa0b211e08821f256f30b250b1187ffc139a0aa30f6287b3439ca1bf50a988549242f30a710592824b42c461e310dfa85e2438920a490b668228439ca1e630fce87b8c29f930798a8a8594438e93fb984968508c65721c2293dcc7f843c213bb98b038cd843956257091dcc5dcc29f13db98b118b14429fa17bd14344e6e62802147104388214438621440975cc93442df936b98fff8271c281a0b26955cc26d4142132b98f8188ae6168608ec9e5cc500437f614070b95826ac165613eb0ef58e94461312f398a00829c43e2208910fd84ace627a21588999cc20643f312339858482d427a7308fb0e7d85cac395639398e0387fec63a131398fff8279c381a1f26971cc5004125a1fff1624877542baa09150a8a823b42f3a16fd047d873ec2e561cab05958701c3ff6144118e88279c281a0b1691ecc4fac3fd6172b04d586fec3c0e36b094ecc24b43baa15d50fca85e54501208ed0e0e87bf255b316b51af48966245b3092d0eea85754122a2c18926cc25f429f938d989f58d4a461b3172b0518899427eb32a1909fa4bd662ca237490fd849d663c1a17969dacc71cc62412b598b558201a66b31d250a82874142c0a09970eb78e566149e14830f2888566384614790bfd822ac28b5265984ae876b274b316310a61821c4162616eb162cc5cac3a0d345985418578a48b31d250be287f14445130598ea28519240b3179304394fe66115615070af14de6638e21d25051182e142f0a146491ccc7f243b593d999df082caa5b3314071818882c24b3316b50496877542baa1615160c4fa663a9a15e2974cc214c37a536998b5a883a24d330a230fb185d8c2e3132998a00820ec1476172b0b5582cac27d615eb184cca1245c512099841d828ec2e5616ab0e038201c63a12b1990548f7246a3214009e8cc250c16252d1996508201a6a333fc91714494662de614649c8cce944523328491da84c466125a341919f44f866380e1cfb1e604d86611761dbb11a44e8663c3a08ec950cc517411d9321984558266a443339091e0ccd9a43fd12c198bca823b268331c3b0b1d872ac13561cfb0e4d8bc227fd314bd05018238a6fd33ce90e7d49fa63e860a7d05894afa62e8a08e299f4c54343baa14010a868bba26bd3083b0e1d8e7a62e561cab0e03873ec59d13ee98eea8bba6589236e98a8a851024dd3093505a08505255d31d930ee94cba613a208809174c72ac38753ce98e558226a59d31efd15f085bf249d30ac11fb44e3a6164a08c90a708244241d30a150eea4fda62a42144097b4c23b42e52144093b4c749414461fff0f898224c39453d69853885c6c2936172b0b5584fac2bd63a510bf8850c410e136698a00824b42a52) (ReplayFast.packedGroup 6 0xa7b1e604f20e37c61ec29641c23b437ba2dc49241c764c10a6144b0b16828b47e07164d05268d40a6e0708010f1687e2c28961d9304298564c101624fc9a81c71c414461fff041987f2c44e121038512873927c0721fd0fff4b80e2d2a08d49b01c288c3ffe1c4b0b258764c10a61f8b0a158dff268070a230fff85fcc101630038ec98214c3f96144b1bfec58b4145a0a4d1bf04aff610021e2d0fff85b943dca1eef05aa8202c10a6144b10fec58b474520a2c977ec288c597a1ffe937ec20043c5a0995054e8220479fb1dc30ac98d3f63b2615ca927ecddf43b5a1e5d187ec235429aa09950ff2822026efb17e50eae8535276fb17e5135e4adf6164a1fbb0a3d85cac395614db0bf58e5f674a21ce494bec701c3c0e172b04d585bac3fd63a510bd84e9f63a4a1ecf058282a5a44fb1c71051187ffc3896164b0ec98214c3f161c330a158bef62c5a0a2d0b268293444e12bbd840087ffc3ba617f30fc5826c416aa162d0516828847d520b950a1985e4c37e526bd8e928288c3ffe14930eae85354597b17f304058502c3b2608530e2987f2c28961bcb0b16828b43b860a4d1e244ccf65a7a160d050682d5a5a7b1fff05cf87834172d393d921e87c7a527b365504404c4f6164a14850afc8f6144fa222dd052d4e8f676ba1d24951ec5ffc15661d4b0e74827a4285208dc921ec7ffc2c1a1f96941ec5e4c2a95303d8f1687f2c28561d93042982acc2c962bdd8ed68cf762eba225c91eec2c942b0a1c2296eec2c942c4615851f084e776125a1c070b0385cac395608fb0a3d897042df93add943a8cc0255bb141d04764cb76397622dd8b9586fea79bb1d25144e8225c3c0a1c769c6ec708413d128dd8b66879f47a3120dd8ed68237438961d930ea549d762f261d729daec79142a312b5d84128519266bb13ed0af448d76164a1fff04e685a1429061c230bfd822ac28b608bb0edd859e455a23a5d84ba853142e99325d8b6685fc244bb14290af44f176149a38f50bb84d17638e21e2d0fff87e442c9a08090e9a850542bda16ed09e14ee7610021c7104c887a4411021cd10bb84d6763c5a38cd0af44e6763ffe275904af4c6763ffe08870f068749a5d3b1f3b0f7d87a0c12e93a9d85268238a553b331d0e924ca76284a16251f8e4f2763f761c0717104d27614f216790b82878e2513b1d250b0285414152d3f1d8bf8878e42aa21478938ec20043c5a16c91f0e4cc763a0a150505ab4f4763f2215b0968ec214c2795351d8b1185b8c29c61474948ec74942c06154504714f87610021e2d0564873a42ead3a1d84558281a543b1e63047688876458a16069e0ec5cac16552c1d853882c942c461ec5057185fc412ea1431045d8aa142f6127ed85928588c27d61c071d288e4643cc609eb0f12872ac15b61ce498f6c26ac3c0d21ed8a2a8aeb27ddb0a710b288b3b4286217f1057085534111122ed8b9587eec6bd12ced859287ec42eca0bb09c76c2c943ffe09cd0fca828c45f2a167d0f6686fd4398608850ab4827e27adb0b251b4c820ec6e1a172b0fb287eec55b1216d859287a146e192e6d841d85cac3f761c0719808d7a264db3f990a7d489b628022b2912648f4b268db1e0704d587faa70db0a71041d828ec2e5616ab09f5857ac2fe21c5105d84aeb63ad2167d146648eb6115e0b25049685d1c2ece176f0feb87a7c3b3e1d77044f87b743d0a1bdd16664aab613de14010538824b42bca1de50ea385bbc13aa083b051d85cac2d5613eb0af58e944565b147104388714460e13d2d8a208b4b6165614ab0b95872ac2dd617eb1c8c484b628020b25049687e04108214170a8b85b9c3d4e1da70f428bce42dd61eeb0af585cac115616ab0fdd8c034293609151c848cf3614d208ec91e6c2c942e36149b1eb485cac2d561f49059584fac2bd6260c9766c5e6c14b6163904fc4eb362ffe14de9566c58ec13561c9a9166cd3342dd53ccd8bc18728a599b2b2904764d3362e560a5a9266c5ea413d138cd93fa8bd32519b08a10e6c85eac39560b9a97a6c2d743b59374d8e9285af4168a0b1895a6c200438e20b110b538269c174e1bc91ec64e53613ee338d1d464c5363ffe17b70f0685c5a5c9b1fff04df8783438ad3a4d8fff8747c3c1a15969126c5004138215c10b3c4d1362c461c230a1185c0c4521304d8419828cc3b261c530fd985ecc77e93b8d89fb86f24111d338d907a85c3a471b1e450e5c4f63610021c710e92874442e2215a704d382e9c3f4e3c450f228ab5439713a8d84278cf543d521e2e9146c29c42c461e630e618720c2bc61d4d0bf8850c4176217b509fa4dc3610760a3b0b9585aac165613eb0af58b43674a2260c9a86c2cac2956172b0e5585bac2fd63a5104384b83647ea16229b06ccbe41699260d8a00829c410e214710a18828c42fe208510a204903637f62cd116cc4a036143217589806c500414e21f110e48823c46c3127f595fa878b277eb1419048c4afd62bd2089d0e7448fd62c26091304fa4b7d6285627689afac2c94130a1fe916288c7d656b2149a90fac530c3cc53ef58b9587eea5deb223119804dbd63c5a0ba9058e85de413860b3905744f3d62a7608ab0a7d4d3d644621bfa927ac5cac107538f584128728a51eb0af70de48233a41eb09f70de482b3a5eeb0a7105928762410921ce495bac20043ffe15970b8b8515c1102080d0ac989f842c593175850e821e242eb092d0b1187c0c160630c0933ac71cc3b261fb2953ac588c38461423126882c0c2c26147b0f318a1d639561606983ac5004164a092d1b1a8b4d437f617fb04038501c2e5608ab0b55826ac3a761cbb0fdd85dec11d608bb0a4d877ac3fd239090fce871a416421f21047687c0c1652091d1baa8fcd4299208709f9acccd4176a097d0b118244c2c261bf4999ac29c42cea23390a3a4b4d6384624d10a4187c0c3f76172b050d85c6c15521fe89b1acb0d44c6b1bfb040385cac2d560b2b0fdd8cd52586b092d0b118508c49a2161305ce87eec10f6172b045585c6c3ef63a0104be4cf563a4a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f549b0dc764c10a61c4b0f5984f2c44371dad1c0d827a258371e2d0ae58ff8c7037169d0ee14a06e285a1dad100dcd24c3f153feb8f1685ffc41b937eb8bc9829ca4fd7244b04964efae67d61cc304fa4cfae2a6215f491f5c71c43a4a083313a8897ae14461fcb0a958504c394521eb842987e4a7dd71d25047b8541428ad26eb8fe28728a75d70a250f314abae553a23130efb48bae38e21e2d0fff85a24399a09b10fe98594c2f96364b0ae184f0c2e3a16429db5c500439820ac1053c48dae10b63d6b9a6684fe25ad71bd50b9a4d5ae3b2623b892b5c581c3956257117784c5ae4b02164a90b5caba42ee53e6b859287ffc141a2d3d05428253a54d71ce10f5a87bf478d716fb04d587dac1221246b85388588c108a0a450a5787ef439c21eb513d5c26644a961efc95d5c712c55e6164a91d5cb2ac3c713dab85388588c39c21eb50f7e823ec29f6172b045584fac2a7620730bc6851343e6932ab8e72859642c313cab84d08220259571c250bf84d2ae164a16230e6d853ec39ca15130a7e4fcae27862f2b99d8826ca6e5716111395c5bec13561f6a9595cfd045e46232b8e55851ec79812d2b8e9287ffc3a921e2d051187ffc2b4226f31715ce12c27a61bd30be987f4c2f2608530e298594c3996144b0a0585f2c2c5a14d509e18758c2bda150293e5c714c13653bcb8f5a873843e6933cb84cc8cc0444621e9a96e5c8d2c10f135cb95a58701a4b9708310efc4e72e11f61cfb0b95872ac27d609eb148c4db2e58b208fa9365cdfa427d13acb91e687fa255971e2d0ad88774c2fa61fd30ec98714c2ca61c4b0a0585f2c3b5a1e5d046a82a743b853b4b8fdd8ad2e2e56171b0ff448d2e28b608ab0f8d87fa26a971d0d1ec24952e643214fa9ca5c7ffc2c5a0a2d1f018c92c3b262bbc9b25c78b4144615fd0efe8570a64973f030fff4892e38121f909e25c7c0c2a392c4b8a058d12e38a617d29225cce2c11d9384b90258a12e11aa2a0b0a6a4812e3ffe17f304058764c10a608330a25899ca67171fbb0a3d85cac395608fb0b038cc0415f9298b859285e6c14b61bf90bfc85c142c71268b8400871c43c5a1fff0ed68712c1496164b0f258764c2f2608530b298774c3de617f30df9870cc14a615b104d88f9cc396a2b130faa8288411020b950b488f82e2da217709705c737c3b59360b8f16827f4277e1dac9505c20042b6209b10fa0828841101340b91f987ffa48170b250496823ec29f6172b045585e6c3f76145b047687ca42d06349c91f9c72d44de621b30bf98202c28161d9304298714c1066144b0be9899ca4de715930fc98abce3b2608530e198f9ca79e70b2504968539440e613eb0bf585cac39561e9b047d851ec2f3e1eb50e7087ef462e609990f7e8207438321cef056f823b262e71ce10fde856627ce71fff0ee987e2c4ce728e30b164e9ce28020b2b054d8566c28820a1917ca4d1ce38e21d2504ec8b8cc706617709039c29c4164a1749046485fc24f6708330e198764c10a61dd30f7985fcc7fc61f930ad88264462a531b38b4885dc2436708010fff872d461f936b38592855ac2ed6172b0b558701c2db63a929659c71c43a4a0a230fff827a45c6616b30f59826cc2ee2179304298714c29e616f30a2585f4c28ca09b10fa285a243ec6142c9099c7b6413b213f69719c71c43a4a09e90f59826cc10a61c530b7985f4c686714650a04856c270671c710e9287ffc13b209e90b5987acc1366179304298714c2b1616f30a2585f4c28ca09b105a285a24145a142d0e5a825326da708010e38874943c5a1fff1ff18764c2b2608330a95822042ee216910ad886f4c2fa6251304298714c153a1c9d0a25826cc285a09e90f2682294282633a898a9c20043ffe088104ca823543eaa1cb50e0a4a94e125a163d04768fbd412f52c538b488d14e3da208809229c2a6c2b36280c9429cee4c5f2530538bcd8296c2c7215f897c9c749413b21bc913fa4ee4e156609b30ec98714c2b2608330be989c4a4b271d250fff825142c9a1e610f044fa4e2fe21e6304a185b3416253a93998087392552717f10bf0859224527172b0ab54f24e3f1637031a49c764c38952493851c872e2712715cb0be58764c2ca61593041987f4c4e2715b11dce826c2562708010fa08705246271d25058287414112d35138e0a87d524a2708010e9284f4c2fa617930e29822cc1366140b04f487ba43eaa09d90460858a2582709e91a09c764c156524138fff8e04e396a1f1e9409c2c94298a15510b3c4ff8e10021d250ee987ccc156615b104f487ba42e8238e296f1c20043a4a1fcb0a15828ac3b2608530b298774c3e660ab30fc9858cc2b6209b104f487ba42e823b9d1c71c27642c5128e39f54828b261c71fff0ae58920c27952f6384388e6e4434127638a0087eec14f6172b04d5855ac2e361eab12b1c24443c2217e9127487fa242c7171b044d8726c2e561cab04d5829ac27d61bdb0e0382dac15b6163b1980824443c2216fd0f7e8b1845c423f2093d1c24b44b4a3bb904768cc043dfa0a1d0e0e87fa4559a1dd494d1c26ac2c7531a39374828d2434716eb0bf58581c3b6233010f31820c4144a17f10a628adf259471fbb053d85cac135639449451c24b42c460b3d0b9e873f25e473ae11a704dc8e280209b50e1e8d0c4122226a10a204f48e62462efd046a853543fca14e7137e4c48e3a4a1e2d0fff87fe42b4a1f25055282c14140a1d0504828ed0c2c5a0a2d0b2682934798608d5054e88f0c6a061d930a658572c2a061ec291e1c2c94125a17ff0a8887c1c38ce1fe70e0b8785c2e4e1fa70b5382b9c29920b0d174a8b20c6f893cc3851185fcc3fe6140b0ec985e4c38a61fcb0e6586f2c394615031e414ed0e10021c710f168288c3ffe1f8b04258512c3b26179304298234c3b661c7305058712c3ea608b304398542c3996080b09e58dc0c11aa0a010f00879c412e21e9d054e8727414521ec309ea857842a060a5905268558c283209350a8c8758243070b2b0a5587aac2e561cab04d5823ec2c0e) (ReplayFast.packedGroup 6 0x2ce90fdd851ec2e561cab0ab585fac7bad217785468f9de624e2b570b7e894dc59d13a778b468ce5a54ef1d250fff8524c7e6e14651b8a8712a48ef22ed041d4e1de3d563c4110eb4c1de2b622c4b0faa4fede100216210e1087d54589609b095dbc200410b21c590e10857825b6f09b10ad8870842e82088094dbc774c3de617f30ad88ac4c29a936b78fde8f6ac54d53ab784d9856cc38a616530be98702c509534b78f1682acc2fe628b78af484fb429a920b794d88ce5a7e6f26850f164bcde726e1e2c9b9bc774c2fe6284a9d9bc2a345bc92b379bf3878b2666f155d170148cde56ae31270b7e8f3044a6f34f5153a4e4de2eba155d0ed64c4de50b621379eeb8f8de2ad61f6b0b95826ac3f761c070b7d8b3a2446f09a904404f0de2ba21f78961bc23ec39f6172b0e5587eec11362ad6901bc27442da235a697ebcedac288137d7848485d424faf16230b8186f0c3cc60a7d052e4f75e28020a7110398e3a412221e111b2d85fc243af0b2b0a5585cac395608fb0b038b3a255af3909159387fa245af172b13444f35e280226c504964d35e6842207309f585fac3fd6172b0e55826ac11f6147b0f038f30256af3d970b114cd5e177a351091abc22dc136e3387138e4d55e60ae092c92abc24b416561eab1ccd85cac135608fb0dfd829ec2dfa1c231fcb8508a44af092d0e118508c762e1c3b0e55873ec60af16fd0f7e8fe5e173a2adc97cbc500472121fe90e948ae5e3e42144099cbc588c752e3d978fdd851ec2e561cab047d86fec2c0e21978b7e87bf438461423134bc538c6a213a9784968885c2e561c07104b87fec100e1cab0b55873ec14762208904bc708c28462c511d8b8fe542df93b17849687754602e15d4918bce45c28013d178a0087eec28f6210919f84e45e100e14071fb885aac13560a3b0ef58c5c24c2f092d0b118708c7fce1422910bc24b410761bfb0eea8575438461423180bc587410ba08ec9ff3c220c2e063ad09bf3c5c74113a17789df3c20042b6209b104c88d14a7bcf080104f4857a43b52082904404a79e3f6608730ec985e4c2b26083309e989c4a75cf147b169389d8a65cf14010b8d820ec2fd21dd50aea87c846dd128e7859587aac2e5609ab053d89a226ecf0b2b0fdd893445a322aa699b3c2984122123678b1187ffc139a31270b7e87bf454ea1bfb0bfd85cac11561fbb0e03822ec3b762ce910ba829d42dc6174c9a33c2874295124678592856142d0a148713898211a7f4f08fb0b9582cac774d27a79cee8798a774f08fb0e7d85cac39563da78fdd870ec554d35a798d9822024b4f0b9d04be4e69e2ad6083b0a00877542baa15150a20874843c213aa78b68826c2554f3ee90a004ca9e299a08f49153c5bf449a21bfb040385cac2d561bdb051d824b42baa2c4919f485e7414a93b278bce85752564f14010496874a4165232689693c72ac2fd620729293c5cac27d620729493c7aa410b1312790c88f4e47ce2338a9713cb794112d36278fff8c7242c593a278e928288c15e61dcb1d6d85192584f1e2d0fe5850ac3b26085305598592c6c8e09e90af485e1c2b52239895e3c7f242bd133c78f168288c3ffe1d6305018a06a4b8f08010e388572c2f961d930b298564c10661fd30bb8856c4136222c78b488cba2798f1e2d051182acc13661d930e298712c3f961bcb0e5184f0c3b860a0315a3c7e0c3b5933478a8184f0a468f15e90fe48951a5a8f16cd0498891124a8f08010f16857a413d217c90ad4826a4770d36478fc987acc2c9615e91923c7f244ff52247849685bf415fa17ed043e4911e2ac2374c9c23c20043c5a15e904f485f243f920ba90ed48ee1e6a361dac95c3c79f43eb133879bf287492470f1c710e92855c429121671194382d1428ca36550e7985bcc3b2608530e2587acc7ff532878e9289c1c28ca0af30b7985e4c10a61ccb0f5984f2c2bd213c30de48a41a4e0f1d250b2287914620e1d9305598532c2b9615e909e18a41e3f9215029883c288c3ffe15930e99876cc38e61c4b0fe58d40c3946142d05168778c389a2bfb0de58714c13663ffb8af487f2429de27fb8f168a26c3b592bfb85118770c2786158305c184f8c2f061d830e01884ec2d5214ef040085004164a1e2d049687ffc3b5a14ed0fe4857b43dda15e90b5985e4c12a608730ac582534286a1cb50e8c850642f3209a90ac48220429a21c410a6082a4468f6227b04e48772415ae1ed7053c85c1446d5227b8baf8e6ec577625ba9a3dc5004125a15e50ef284f942ede16ef04f7879d42a1a2abb0f9d4aeee28020a710592852442f4e36bb0433496ee11be3aba9cddc2c94125a16230a0185b3c125e36bb8b828f5ac72753abb8e638caea5577374509fa4caee7176172b0ea782c94727617050be74e2ee2802092d0fff8273416561cbb05dd87eec288208ed0f8f821542abe1d5f0f668543437e9393b850d8216c29521678909dc200438e21e2d04f485acc136617930e298254c15a608730ac58732c2fa6094d0a8187f54286a08350b9687f243a321419052c8722413c209b1044082e44298139db992d8cc0253b71dad0e518592c10a6142a976dc78b43f16361b0a254eb6e2fc61dc2956dc74942b9613cb0ec98214c6a0616f3182c4e36e60b21770946dc5f1410d130db95428516a41b708291f0d876b25eb713ed0e1489d6e3eaa162104404ad6e3c5a09e9144d85a7479f92d5b851182acc13661d930e2987f2c37961ca30ec18770a6cb71f6109f08510274b717c90b308d16a64b71c070b9585bac5bc233609a2dc57a43a3220590b594a16e27d620f10bf587fac395609ab0a3d8781c4b352b9b8f038b3a267370a7109f58868453152d9b8e7285cac29b5259b95608b3a273370b2b0f5585cac135608fb053d8ab043df9269b8f1682acc13661d930e298712c3796364b0ed64926e27862f2b0af44a26e52360800984dc20043c5a1dd305598ff8c583609b10ad8857a43b5a1c210ba08d46e3c9608810b298294a523715e904f485f247c3717a904404b86e153a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5bc18b95872ac165613eb05b58f75ac78308010b3f87d74663d5dc18e6f9cd02db835ac130e053706c9821c70bae0c74347ced55c18592852142d0a1e2f056787b443b523be710b5823e2c38308010fae84f0c4d3615cb0de58764c38a615930a058b93c11015ac1840087d742786269b04f486f2c2c421c530a0582352d9830b25041c87ad4c50154c18e3e82962c98308330e4597d042ee158c18e5587fead1831c0904a652306100215930e458220413a21e950a7a57d063ffe16d1195353d064a9e0b24bba0c200438e209b10ad885f7c7cee1d0d101b878fae6830a710e9282c945f1e097f0faf8e33c16be56810df88599c1072684104cb9c50492830ba522c05c50610021d252220875bc3a0a1f5d18e78e47c48d63d1f0ffb82204f88217f30e058764c2ca61c4b0ad98c91c6b397c4184008235429aa162110f7827a468261c4aa220dba043d5d78418e118d55c284568418e9287ffc2a0a31cf1c8f916042c5a0a2d1ad496e04625e1d93055989cbc62d63e72adc0c2004481e08811f398faa43b2613d30be98712c2f261c53179b827cc1366290ea2c0c7494394a09a513b48ce1c3f96142b0ec98214c2fe6164b13975ba06164a1f310ac291202ad031d2505928d27ce0021ff905d2850142a0a0839364058a0670ee224ea140c509c282e2f2314515b206980278810a0b84f7c3cae448185468fd92f1035081244085b9cd801488190bb8239c63ed50818fff85e5c10ae169712278fbacea02240f2d008bcdcd6021e953f0082352d60308010fff8220456ea15930fc98764c10a61f8b0a1597002ea0371010419870cc3b2608530bf98592c5e6e6600b880c7ffcb4022f3733009f8062fe6080b0ec98214cec031fcb0a259f002cc031e2d199b897dc29a95a018fff8712c2c961d93042987e2c28567c018b16970064afe0a2cb600cc7dc2abd4c01859286f1c37ce1f3f0aef8295c285e0a8d0a648f652e003080105388588c2ffe1fff18e78e47c5cfe1c0118978764c3ba60ab30fd985fcc1316174b13978292c2c961793042986fcc3866142b13b4858b4145a3e730e268a6c44afe235f0a268717c737e3f3f13fa857a4121e0b950bae82d54168226990f5e8ed7c1299257f8e388288c3ffe08cd0a668aaa27cff09630e514b9fe10020b250fff8903c1102273f0bae8bcdc3896164b0ec98214c3ba60ab30f7985fcc285627690b168f9cc389a1c1505aa8588439d2083911af8e6fe14e20b250b1182134289a1c5f0aef8295c2b0a0a8d1f9f8243c37921f4f0a4187944717f1c23053a85fec115608ba9f9fc7ef43dfa3cf51de549cfe3c5a1fff05bf8e53c10a60bb30a398582c285613d513b4858b4145a39df0bf98502c381635a90ec98714c2ca61c4b0be9856cc13d215e90bd4876b43f9229b10baf8237c164a315f12af8b77c2f2e31f70fcf4b77e70ee224f1b5b8525a73bf08010592878b411aa14d504ca87a542c4209e90559826cc756e1d930e2987c2c389617d30ada876b427da15ed04f68f17c1072235e9dafc71c4141216090b8c48d7e164a08df18af8d97c4abf16e70f938953c11cd315f8b638231c290e246710bb4d97e164a325f0bcb8fbdc3f3d325f9c3b8893c3f2d3c5f8538874942c46084d0a268717c2bbe1c3f052b855fc3cfe0b0d047f875fc29fe1cff057f85bfc3dfe09ff0aff877fc27fe177f0dff87ef43efe090f0a4187d3c602a3b951d1e877142831349f8400874943ffe281f0adf8524c3a0a1f5d18e7858b4145a391f198fcf47c4c3e08809e8fcc4bc3b260ab30bf98b93a723f159305298764c2ca60ab30bf98792c4e5d261f84008e53c10a6142b18b78cdbc43de08d50e25858845825281f8e928ffbc3a0a16de9ff7c20043ffe31cf16978903c58de1d930ac98712c3f960881179b89da42c5a3cef0516487be10021e2d19b782354132a16210ed6827a42bda3f2a9e77c20043c5a316f19b782354132a16210ed6827a42bda09b30e2986f2c278616de99b7c78b43fe61c0b0bc98594c13e615b319ae8705262df08010a6a8502c38161c530b2986f2c2b6609e90b108b9242dbd2c6f840085004164a0ab30f7985fcc4e5e164b0f258214c2ca6142b052989da411023e7309e08a43c2eba1f5d0e0a820fc164e0b1704af87efc16ae0b55041c853242c4238770e748510427921f610b8a8594412221dc10eb5822ac3b55272f8f168bcdc696e09e9046a8f4be3d3a1dac9697cc4bc3b260ab30bf98b93c2dbd312f8400871c43a4a0a230fff820cc38961fcb179b89da42c5a0a2d1fe785dc43c9a16090e518204c7b9d3fcf8400871c43a4a0a230b38826246a061f631ee7c5194670e16f3197b857a2739f1c710f4485782639f08010fc58512c3b2608530ac98712c3d66080b179b85354729e15e91267c2304110138cf9dc78d3dc5dee1f8b1a498fa3a5e9f1bc91d1e4dd3e10021dd30485856c42a821e3491a7c7ef439c23dab1b9587bf24a9f158510bb4e53e10021eb30405827a42c4208d49727c20043a4a1d050fae85354118215e89127c2c942b0a3b769627c22ac2a761f349227c2c943a1a204e9427c74943b8a29269027c52147ced3f8f9dc78e43a5f1f1f5f1c8782d7c771f2d0f179b8fa3c6b1e083314c78903a6b1f2b0f1a4787f2c531f1fe50ec985fcc29a93e8f8f1687e2c28961d9304298564c1016228f90d9853542fca1dac9a47c2004561e1fcb0a158764c10a60ab30f7985fcc3f26290f04404ac3e38e20a230fff89da45f792d0f8b25889f410a62df49c87c7ad42f3d290f8400874943c5a14d5046a826542c4209e90b7482e9427da1dad113e87052681f1ccd0bb84903e10021e2d0419870cc3b260853055985fcc3f26164b04408bcdc29aa08d504ca858846eed25f7840a876b273ef1dad040a8220263ef0b2510fbc7cc47def15851d9b4bbde38e20a230fff87634171a082c997bc230410a6080b0a6a4b3de2d7216289a7bc71c414461fff0ec682e343a7e082d100d8bcda6eef1dad09f685ba276ef0b250a648c96c5e46) (ReplayFast.packedGroup 6 0x9b31dc985e4c10a61c5305698512c2fa6142d0ad8826c42d121c2104e887e44159a0813171953226be121e2cba44c78b43ffe15cd2104854b42eba49093b84983c43b26159304199e3c4be1309e90af484fb47f6d77098400871c43c5a08810ac982e4c3f261d930bc98214c3ba60ab30bf986fcc386615b104d8857a4381213ed0bb887d54d21316d105ca5242610021c710e00870a4102a15e9055985acc136645f10ec985e4c38a6083309f98254c2fa60b953cd88f82c1361420984009cbc438021cdf0400871c43a4a0a2331f8855745e6e1c4b05258592c3b26179304298774c15661cf304c5872cc386615b10ba08702439d2177104a6996c43ec61464b1f8c20043c5a268b3f7887a748be215e9046085d0460ed45f18400826cc2b661c530b2985f4c381615b10fa087d52fde31c7104f48b78c4f6609b31dc98714c6da617d304d882a2468e62cb2b978d3dc4dee21cdf0f16876b4af626db10bd48764c13d227b30ac99e3c62d6609b30bc98714c15a617d321d8583c610021dd305598e37413616f718e6f8bcda9ee31c4b0b258792c3b2608530b298734c3ba61c33052990ec2a6e308010f168288c3ffe74710b64826dc2c0209010f96872b47c3a17b7055985acc3d6609b30ad987d743b26179304298714c2ca613f30fe5827cc28961bcb0e058705427861dc30faa82e5417061d750e518758c285974718e6f9aac42dbd64718e3887ffc15661eb304d98764c10a61c5304198512c2fa65fb18a16856c4136216911d5455ec610021e2d04408564c3b260ab30f7985fcc13d21e9d1a8950ec638e215b113898892adb630ab30f7985fccd5a209e8b2d8c7494278a28dabcd8c71c438120a090a60526c63d36099b28d8c5cac11560b2b09f5875ac7bad6eb195f4874929d631c710e928288c3946094d0bf18582428c96ab18400878b43eba79312a98922c42bd209e90ef6870a4278615cb0de58764c38a615930a0589d6a91631c710e928288c3ffe0ab30b5987acc13661d930bc98214c38a61fcb0ac585bcc28961bcb09e18770c14061ca30df185f8c285a14650b0482532aa631e2d09f6857b4493579318f168bb6cf06209e93e189b8c42f526ad10ed68d24c3de56e318400878b487a208810ac98294c3b2616530f798572c3c961c150ee18b86c3b597c318f1685fcc28161d930e298712c3796381b0ed65e0c638e21d25051187ffc15661eb304d989a6c3b2608530e298b56c3b1616f30de58788c27863cc735e8c2d8c3ac614650a1682624159943d18f16917442bd209b3134d8714c2d3a1bcb0ee15174610021e2d0414823043eaa1e9d0ed68712c14961d930bc98532c2b961bf309e18770c172a15030eba8cf1ad5a308010e00858846a2552d196db82002c5a31d250592878b4144643110b898264c3eca08e50a729bd44135a15ad0afe82c8c2c2e0b2d0a56829fc3a0a6dc0b7a8c7d7c10021e2d3e489ba4492a216e50f728551c3cce15670597857bc3bde1fef0f0f87dbc16aa33010f5a8502c64b61c530acb85f4c40954951a0a88579c3a6e31cf177b5054610021e2d2b288229c2c021f2d26905594610021c710f168e47cb0a20a010f388745c3eba5ce12b7085fcc28161c0b0ec98714c2ca61c4b0de5856cc443558518e388749414461fff18e79a1047f1e162d051698e443eba43911a5b93d84b9c21d930429858243c9a1fcb0b79892a2c72315bf38c850e4610021e2d0fae8f47cadc208810bf98702c3b2616530e25856cc499a1dacb8c8c2d5c3ade0b27058b87efc2cfe39dab748c74943a0a2aeb04df8747c3a2e17b70eb782c9c162e15bf0fdf859fc7f1e39dabe48c749489221d0504df8747c3a2e17b71dc75124610021e2d3f8885b943dca15ef0e8f82d543eba2efcbf88d3c442bce1d371c6753c4610024b113d888229c2c024d20bd88cee3c3bce74110e8b52c463c5a1f2d1dbe8745c771d43118400871c43a4a7661058085c042a221d110eb887c1c38ce1de70bf387f9c2c2e1e170500879c49ac2172724a082c9497c20ae725089084476fa3ef70e8b528463a4a1ff90e8298d843a2d421185929d0443a2e15851d9b82b9ae8230b250f168288c3ffe1f5d176d8bbf41072162d051682934a1c21ee735f0876b43896164b0ec98214c2b96142b1e248770ad7c31d1d1e9152f863a4a1e2d0fff87d9cd9821d170e8287d74b9c22edb0b16828b4adc217f30a058702c66de1d930e298594c38961fcb0de5856cc3b5a7ce1172455b863c5a14d5046a870543de609f30ec985e4c389616b30ed69f3863d3a09e8ae70c78b43ffe4f6104298512c2c5a676109e186f2c38a609b30a058a2daa1c31e2d051187ffc666e08cd14ed5bd8665ba1422a7b0c78b43d66080b145b59d863c5a0a230af68758c29aa094d0ff985e4c2b1563618e92850142c0a1fa7375082e9a9ac31d250f16854142b621dd30be98764c38a61c4b04d98502c5e6e15e904f48535411aa13ed1e975d98610020b250f1687ffc874216e50f728551c2ace0b2f0af7877bc2fde1fef0b0f8787c16aa17f304058502c3b2608530e29820cc3f96144b0de58ac3c4ed2162d05168b9243ede257f0e8f8e43c15de1eef041c9b304eb8215970ffc8d6a2874308010e92878b48c4216870e538275c3a6e0b37045b852dc136e15b70b0087cb49a427f210a82902842e2d6ea18a00829c4164a0a8d0a418794451521c230dfd85fec280e172b0455826ac27d61d3b0a2d822ec3bd63a510bd8820c42c621c310bf882ed4288214c51126859d2814331f70b1b5fc863ffe271d055987acc13661d9304298714c10661fcb0a2585f4c561e27690b16828b47d520837366085c5a9a431d250bdb874143eba271d055985acc3d6615b30ec985e4c10a61653041987f2c13e6144b0e058ac3c382a14d4a310c7494164a092d0b1187ffcbb8209fd0bfe87ff410c614630a938545c157e13bf1c678fe3cd0821e5f0eab820e48f8257c10b3f8524c3a0a31cf1c8f858b4c7820a2cabe0c2c942b0a1fc2a3e0c6fec3ff6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ed934dc879943aca1f650a728cc046d6616070f03872ac135614ab0ff58f75ad37321d72f5c85cac2ad608fb1eeb8d1b459d15eb989f58701c7bae272b167455ae6135616fab35cc51946caa1cf30b799aae63b260853041986f4c4e2562b98e9285b648a717cb985928701c3c0e172b04d58536c3fd644b9903987392f1730a233b1c8e24c3cba1dc309e19ece43b0616030e5187f2c28561d9304298774c3f262712bd9cc78b4144608330e19858cc3b2608530b298572c2c960a2b0ee184f0caa7316032e1c594e63c9a142ca29cc74943b8a69d8ac9cc2c94398a17030a3c5c4e6164a51398a64876c2c2731d25051182d143a8a1ca304a6971a2ec731e2d3dd48e24ce8727a398ed68780c27856a398be5948e42ca61fd2a91ccea9c4b8d623985928264c287a1fc2ae1cc780cd8731ca30ec1876b2e8731e2d0eae879743b5944398e9282814120a092f1e3485b3ae0731d250fff84f2cf7b208530aa489462dfb31dc52ecc9a66427962c71042989462f7b31c710e928572c27961d930429820cc2de62c711ba85776669fa5d98b6eccb13c3ad54dd98ae082aa2ebb36ad93f6c89b2acbb30a710b118744c14921524b4ecc51946caa16f3174c8ef9ac3b314010a9086fa2fdb3092d0f6e98b62ddb3156b0fb585cac135616fb236cc7eec380e3301356cc24b415fa1efd04ce98b6637ba08eca16cd196416497cd98e92824b42ffe1f69334c82b6413b21ed9051b82b7c11be1cef055785d7c39ce1cc70bcf8537c141e158f0fde87384ecb21e7d0b3e9d164f2b24c5911a7858442ad61d6b0b95822ac3c761fbb0a9d86f5411da1fed0b9a5e566125a16230f2c9c964dcb21efd24d887a64448a081d150e5b966164a1d6519e55d966164a7259057e919663cca1d650fb2853946d660910b92cc23ec2df6172b04d582cac27d61f6b1eeb53166bd320b24ba2cc2c942aca3cf2b22cc288c156609b30ec98714c3f961bcb09e18770c2f0608430e518280c4d354f9989f585fc2ef330a230ee987f4c3b2616530fe585f2c27861dc30bc18210c39460a031345576663c5a0a2309e18770c3c0616030bc18210c53b5599984298592ad3331e2d0419870cc3b2608530ae58592cd9315e998f32875943eca14e51b5985842cd331d252a8c87694d1315a998400878b42a2217070e538299c2ace13e7048b9dc62d93313c30ee18780c10861dacb24cc27a467ba15a90ed6562662d3a1dacb44cc20043c5a1cdf0a6387d7c16be14ef0e1b8539c395e77199638820cc38660a330ec98214c38a60ab30bf987e4c2c962f370af4827a4c9d21dad3a948f86aaa331d2521f4874142a0a0aaf0baf8739c398e0b250bff828dc15be08df0e7785e7c3f2e16df0a6f820e4132659a8ad0cc29c4164a16230e3287094144a17f109f587fac2e5609ab042d8781c10f217030f315e066164a092d0bff855b4284e14170edf87efc132608392b545bfa638e20a2335f487ffaafd347e90e3859fa611061678a3f4c20cc3a665be98ac485dc2d7d308cd0a668e0a2e7d30b250a728264ce32143e98a779f7a63ebe45e8aef4ca79c5e9d6de984008564c38e6088104d4851628bd31caf0a738749491d21ca504d282d7c46ae1cdf13b48ce1c6caa1fcb0a15870ac3b2608530e2987ccc2fe6164b179b857a413d214c70f168d91cf1d264e90ed69d4a42c5164e984008bd6c3c5978e984008c0f410523e1aa474c28dce1d31cef0bff9a5a429bd40e98b258bcdc6c8d5f698a8d82da467354f698f2285192eed31dd30559827a4a5a215e8bdb4c2c9439ca1479057c878e2e6d3090728d88541ac6d308010e388288c3ffe0a890bb8870242d22142d04408204c13a20accb4b4c531cc2d14969a4588af1ae2d31cd30ee98f472c2d30b5f059294dc42d860993041c9bea2ecd30a7109f585e6c14b617f10b1c8972ad4d31d25055987ecc39e61ce917a782e6428c95c698e3887ffc3896164b0ec98214c3f161c331a07850b2d0d308530b258bcdae0d316230f318260c3c861fc2bfd4ce9443b615fa9942995ea2df531cc70e73976a2ef530b4309fc55ea63c5a3b9315ee9eea63896164b0f258764c10a616530ee9870cc14a62712aed4c70dce25256a9055782b7c2ebe179f0fcb966a6ae520add3660526a638e21d2505118d91c584e08530e51870cc2de61fc51c6d55aa6164a092d0b1182cf42e7a1c6305318795c15fa14c90ac28bc8af9530b2504968588c2ffa1ffd0f2f8755c3fbe158523e082a34104548a9849682cac3d56172b04d5823ec14f608ed0eee856f43df95729849682b7c3f2e6cc10eee823b496531fbb0a3d829ec2e561cab04d5855ac2fd64d298f558f75aea5308010f16826cc281609e90af487a7411821f54b894c20043a4a1e2d051185ffc3ffe748928e487004c8e26dc904f4857a42e821c29046085f243a8215b10ee984f4c37a617d30ec985e4c10a61c530469852cc3b661c730bb984fcc3e9609330a258502c1032142d0faa8e73c3d3a268b05ca877f427fa1bfd0e919370438fa1e090b9287164786e0868b6e4da724cb921d930e259bdc2cb931c710fff8774c3f165fb0b4e4c70cc10a6164b37b85472610020a230fff9f1242cba155d0bae94924110244c90419850cc38661d930bc98214c3ba61f8b05c58592c1362142d179b8734413a21d230566513263c5a0a232da48764c38962f371b05877f427fa1bfd0f3785afc377e165f2ae0923043c7e75c10bef56d2638e21d25051187ffc39a61dd30e7987e2c2b6209b11389850b439a21ed104e887e4428121465040982b341716178b0bc98214c12e60a4b04e5850e45e6e360b0521879bc2d7e1bbf0b2f95704ee81524985298594c3c966f70be24c200438e21d250f168288c3ffe4d8904408564c17261f930ec985e4c10a61dd30559873cc3de617f30fc582e2c386615b104d8857a4285a16890bb88502428ca0813056682dd43eaa13ed0e0a536263c5a60f10ec98762c3896718904f4932242f522e0ab8c4c200438e20a230fff85acc3d66) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62d134aac72d42f3d49558e928288c3ffe1f230b138567c2cbe15570e5a875242b42160d316851956164a083915ab8c49c3dfa16fd153a85fec100e08ab0b558586c29367854ba2ac500414e214610e3082842f0ab17772c2ac24b43fd23549102a5c1563f166ab90a25581563f3a7978a02ac500414e21f113c4a5be5616de31f70ad08565aaf2b15a10f8f59e5697ca7de8a3cacad5c7cee31270f7e85bf4117a2a750dfd85cac380e2e21264a91654d32a14ef1d9b98c528b2b098f054792f943d1d69958a7787494772629e73d4a95a543c8a1bc917a79545417321ce8ab4ac703c97ca140ea34acda242c457a958e9287294134a27691b2a87f2c14561d930b298774cd92b16331389532563ffe16870beb9fc84396a0836bc4ac500414e20b250e48823c410722366b04ac52d4561e390ebf8ac29c42c46178d042687d3c290638beb38ac2c9437b22336bd8ac29c42c4608450e228293c29062158b18ac5ffc12ae0b970ecb92f94862214b53ef455456cd721d24b28ad92643c5945158e92878b43c8a30153f0a8ce1c2b5223470576876b2fc2b1d25120a86f243c8a0a390a3282ae44eba0af2bd0ac20042b622c5304d85285638e21d250ee9873cc68654215840087494e02a1d930e698774c15661cf30ad8873a428ca17390ba087e42e02b1c710419879cc2ee6177105688f11438723b93229c854e439d147e585928561474ed5be5b9f287492d7cb0a9d0eca52f96a80a1ffeb9f2c5d14dd621c350f0450f963ffe59650a5a872d4d78a46e504298512cddca165d0e77828dc2ebe0aaf0e638739c759a0adf046f96b92ddcb13c324029e0c42bd257f904f451b962c9613cb24b256b96164a08390f8f871c4164a1fff38b2871042abe4b650f0c993e410a61c330a398512c2856092b2d128593448b21435041a85dc4444223870ea78fcdc9ee21f970a6487234aaca0a85135052d96141e17612ab287e5c94ca1d5f0a868fe9caf8a4da5048855596164a14c90e469e596af8a0910acb2cc38c44fa49659f9b84f0ae2cb14010592820e4ba4a1f9724d28283cbb4a144125328757c2abe7a658a868fe9c9b4a5ba4a532c5ffcd47213c30ae18fcdc12ba0b830e258292c2c961e4b0ec985e4c10a616530ee987e2c29a60a7305c58232c38660bb30529856c413623aa70e3e82064c6d22bb6add2c29c4af8a39a70488878442e5608e109f093e62bb4b14ab1d6e8860a9b4b0b250a72859942aca176510399f2e4465617eaa4d2c71c4164a0a230fff87864c9f208530e198512c2856092b2d12829342c9a24590e5185dc42abe1de30a4488e1c7e6e1c4b0ec98774c2b9609b11d538570c29a21d5f0ac1854347f4e57c5339285cac107615d5299287e543c2208c921a259c96125a16230bbd8701c71761e63198088be2a64b14010aea88b643a422800ae92c2c9429927c25327c8214c386614730a25850ac12562b0f2d12850d4106a155f1110872343a9e0a850f288ca64565214713d12cf664554d5a258e928288c3ffe55053202850b4950a15c2be12c283c2abe6c258a0087234af8a09110f0882384a04a1d21049084f8470da15d4a812c500414e20b250a2090d1443061f890fb28d432af8b156b05b585cac39560b2b1ed35af1610021d25051187ffc9f0a1c010e20826842d421e4104a097514c98a3f3704ae853a438960a4b0b258764c2f2608530fc58572c29a60a73046582ecc285615c3040c97314739e15e10a1685f14149a085909f18728ab98b1d250bff87e64d40a1458aa62c72ac16d564c58e928288c3ffe13c30ae58772c279630e30ec985e4c10a608d30ed9871cc38961fcb0aa58512c103262050df6820d4297a142d25028728a868b140112a8829c2ba8b79451f9b9881427860abd0ee58a0f437d97945851187ffc3896164b113e8764c10a614b50fc58572c2c56142b09e18570c2cba550505268728c2f060b830e6385004164a0a370e7782abc2ebe1ce70fcb85f3c3abe155f0f8f85324110a163105868d0c46a1a1440a022c5004125a15e50ef287b529f0b08010e92878b414461fff39428fcdc278615cb0ee584f2c379630e30ec985e4c10a61c530ac9820cc3a661db30f858722c3e961fcb0f158512c136608810fe085f043782082105749f414dc0a142d0ed696414c80a4a8593758ab6ae50b0801051185ffc3ffe1c4b05258592c3c96227d0ec985e4c10a616530fc58572c2c560b3305398232c38660bb30a158294c278615c304408257429d217c10de09f414285a55050df18206438fa1458be82c71c43ffe15cd0b2689164b7d15505851187ffc285a64051e24564163a4a1e2d040c8c514dbd217250a4e969e42b6a14f4b702c74943c5a17ff0a9687f241032314536f49a8163f8a1c7ca502c7f8c739e1fc50e2c588163c5a3f370ed684f0c2b521bcb13e582ba2a80b1cb51c67590163a4a0b450b5e8238ab00b1471186d87ee2900b08010ae586f2c3b261c530ac9826cc2bd209e90e14888daaff308010f168288c3ffe15a904d4876b43896164b0f258764c10a6165304858532c2b96160b052984f0c27aa08810414823043a82150305268558c2a697ef985508f2aabdf31e2d05118712c3f966c38ab7cc288c3ffe15930fc98764c10a61cf304c587e2c2b96142b09e18770c14061ca3275886f8c285964f98b258fcdc6c8d78f98f169bde45db6783115ad857a43b5a1bc93fbcc712c3b26309ab7bccfcdc38960a4b0b258792c3b26179304298594c3ba6098b0fc582e2c3866142b0529856c41362613931b48a9dacaf30b5d24b4515e642661d24bcbcc50042bf21df9059082da2e2f31c510444545e639de5078b0bcc29c411f616fb0b95826ac27d61f6b1c7485fc2ccf31c713460856c2f4f36fd90e92569e63a4a0a230fff8572c279670393dec8764c10a61fc50be28762c3f96144b0566994e4394558798e9287ffc292678b8b83cc2634284550798e6399ee2c0f3156b0fb585cac13561fbb0e0385becfdb22ce8b3dcc2c9415be1ce70bcf85ddc9652) (ReplayFast.packedGroup 6 0x401dacf6850044f223d39148a853f437f6436d0b958701c6bea1729183a85102e7db09f70aab856842b3d43edadc685ddafbdb16770f4b856843e5d4dedbcf685ddaebdb171f0ad085e5acbdb17170ad085f5af3db57950fcb567b62802092d0b119b3b4eeda172b0fdd8a4542ff60807045585aac2c3608bb0ebd8526c3fd22ad7050e821f415520b030b7187b042b820974b676c2c942c4626350bde8508c522a1fbb0a3d85cac3956171b0a6d85fac2c0e1fe90f31822643c2644b8bbb6c6fece6da0b030e1151db695ea656cbdb6c7cc45bc95b6d849685074383a3754b9b6c24b42e36157b10aa50db6125a24d104768201c3f3a16ab0a4d85fa2cadb0a710b119c6b42ebe67150ec282114288a1c4505228291c38ce09d7059782ebc3f5e1e6f0bd198eb4295e726d2f86879dae4db1d250fff8cd64dd0209970ea4951b42c1a15a13ed6551b62802092d04579a934454e16fd0fdd821ec2e5608ab041d86fec2cb613fb0eea85754284615150bce851043f2a1f210b90916d2e75b1fff0b069f6b2c75b1fbd0e7089eaafb5b1d250f1687ffc396a4be5168787e945e6e340b1f47876b42fca394ab8d6c50042c46712d3f16824b42c4678ad0bd1879dc995a09392a8687eec10f6440d0b95822ac2e3608fb0fbd85fa42dfa1f9d04be532b6ac9a0a4f0a418ab5c63ea1c22bc56d9a3456ae3e77189387bf42dfa2a750dfd85fec3ff608070b95822ac395616ab09f58701c10d6161b0a2d82dac2936207310ba824449a5a2ad72c2a534b628021c772c9685b0415821d5111ae564b6125a16e11a338a04ae25b1f690a008588c985a7e2d8b3199a343e9e7f150a4187544384614410dfd87fec100e172b0e5585aac3f761cfb0a4d828ec5892738ca616c7494905a1e6f0b87882dc63ee3e7704ec92552905b14c70e92900b4c05b09d90507500b6395e1d250fff92f343f5e31f7105b8f9dc2cae169f0ea4856848aa94bcd8e9287ffce39a08a704eb874dc63ee20b71f3b85c5c2fae08370ea4854142c1a15a10e5a9fc82e39b5ecd3f66824e4155e5434bf66d5934d9995ecd8400871c43a4a1fff0b808744438ce31f7105b8f9dc2e4e0b670fb3875242c1a15a10e5a93582d99b0a710b1187ffcec9a6f4d042287114165e28c53d8a8cd64132e454d0548858342b42568cb7a6cc7dc7cee31270f7e85bf4117a147d126886fec3ff6172b0e5584fac380e0b6b10398b88412221e11053087b84b899454d8400874943ffe1d490ed28fd9438ae14971638870cc10a61f933f7c903a2ec9b6a4d3926559363f762b570b958293c37f62d44b526cc49c774e08aeb926c5bf449a21bfb0b958dd9c3e3d5c4d8e9287ffcf71a1d490a5287a943b4a1c570acb8525c392e2c710419850cc38661d930bc98214c3f660a73207485c6411d20a58bdc6dae34b71b15a10fcb5ae368aaa1f96a5c6c5e4c1495738d8e9287ffc3b8e1de7059b876bc3bde173f0b5f87d3cfe2a090f390682a7c55ae0a910f2885e3c39ee0a570b6c854142b421d490b0695a36cf2a4d60b346c29c4164a1623049c950d42b1a178d0fc682134289a1dc70de38779c37ce0b370ed7877bc2e7e16bf05d1820e4e8ea0a9f257a99fd439ee5b0d2f86c98d4384614233bfa87eec2e5608fb1b1a85bf2b61b14012a8687eec7696172b0f9d823ec37f616fd169a857043d821c74aa86c9a242e561dfb3b06872ac39f61efd0b7e893442ff60807045585aac2c36149b2c2a5d836125a089b0ffd85fa4284627d11fdc851741585720d849687bf42dfa167d1268823b42ff6141d0e0e822ac11763754a206c50043f763b4b0b95855ac2e3608fb0dfd85fa42dfa2d350eac82b04142177f59aab8dfa4443167f58e9287ffc2c0a5af50bd287e9413b21ed9048785e3c7e7e1c5f0e5a967d48bea0a570ad0907d28beb0b250a649c4d2b3eb156b0fb585cac13561fbb0b7d88f0283eb1fff0b069eea44de62f373b7acfa3c6e6e162d05168764c64955af5a89a911d4d9e94af5859587aac2e5609ab047d86fec14f62eb8b67ac7494164a7975048787914379240e90429870cc176614730b79850ac4ed2146533ba8295c29923d953dba850baceeb1fff0b0697ea2f6eb1c710e928288c482a13c50de2850642ee21ca3048c8bd3c488e0a61045e8717cdbb20910bcbac5004164a1fff1f9f8717c97ca160d04068295c387e14c9329a824443c221761213a85104b4eb0b2b0f5585cac13561bfb053d89f4284eb14010e90828c410e22f450afa5d1d628020b25383a824b288eb14010592824b4f36a0a9f383ac955c7f4e16fd1bb385cac10761bfb1cd38885c2baa1dd50a118599410f61c7b0bce85454115616ab0a208596c27f61f9b0fca87c842e42163922dac27e4158579b5840087494164a1e2d04d08568415420a570440853242b260b930fc98294c7b2a1d930bc98214c2ca6142f0559855cc3f160a730e1982ecc28561e4b179b97cd4121e1e450de48d95415d213c505d4825e445aa1dad048182ae2be6b1fff0f0c8fcfc10321c5f0e5a8ac3c101a1c3f329a878443dc226c10bc79c4d416561eab0b95826ac11f60a7b11e0594d62ad60b6b0b95872ac3f761ffb13e85c4d64f821400a89ac20043c922c710419870cc3b260853055987e4c2c966a35054f9fbe484696a3592ab8fe9c734e16fd0b958dd9a846b08010f168bcdc67ba15e9106d827a2a86b1d25338a90154416e46550fb485814164a083915ab8f9dc624e1efd0b7e822f454ea1bfb0b958546c2f360a5b0e03858e45c42457918fb925543f2e1d250fff87524af2a45d50e579eb528bab08010e38854043a0217a10be382d1c3b0e1787111087ecc10e61d930bc98712c2d662f37328a5eb563a4a092d0fff915542e3e140f0f4782dbc2fae0b670e4f85a7c3c8a1bc923ca89054381a1bcf0a4f85d0ceeaa6a690ec9879cc389645150ae298154627977558400874943c5a1ca513b48ce1c6caa30150fe58b09c5f2609a90ec98ffac11021e530b768264412c214c0a2aac7ffc2c1a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46238fff82934d4455a23be1187c7ad44716bd0b018238ae447080104408d1742f821eb0be11c20043a4a1fff0f5087284c04614930e5282694174a1fa5053f85edc2f7e293cb011c2004bf867fc38e1b82202bf871d250ac987e4c3b2608530fc58572c3866142b0faf98f0c14fe0b051b2558f0e561e179ea1e1c20042bce1d370af78bbdc393e1f8b0f50872844e2979c38ac987e4c3b2608530fc5870cc28562b0ea0e1c57bc95857ec38e928781474f96ec3859287b147d3176c38b4182a0c10f966c38f168770c2b86364b05768540a958715e70e9b874fc397e09bf177b8727c7926145ea661cccf43ffd74c384968286c120e0aa90f0e8578ab18754bd3f7e5a30e65f20aa8a461ddaf4c18660430e035830e125a6443312182eb4ee8656bd32a15dd0e2a521dbd09f485c6c1136149b0b95872ac2d5613eb0bbd873ec100e20730a7e87f0c7302154304be5950e164a1623202185cac39d61fbb0bbd85fa41136149b0e5585aac39f608070fe194ff42a861e63197c8509448a62ecd0df085f8416616243849685fa42e36149b0b9585aac3f7608073a7e5910e164a16230a4182c0c3cc6154305128c14cc087172b2021c5c6c2fd17f838400850043c5a092d05118588c3ffe71030f50872841102159305c987e4c28a60a530ec985e4c10a61c530b2987e2c12960a8b0e19850ac29161e4b13b4982542b6a28e723b69240c396a09550f2a85554a60614fb0e7d822ac3956161b0a9d8226c3ff617e90ff48886455ae630309e49ec0c11da0aa90e8e851742b820ac10ed6988e438060b03043a86fb43cc608bd0ef1822d439461cbd0e075ec0e3e061fc30ac1853d4e60715d10be754c0e59d2179eb181c5004125a1e690b348f35c11da14410ff487c543e3608ab0b3d9ddf42f3d4903be0087ffae2071401049687ffc139a54fd35fe952f4fdfa577d217e8520c2f9e7bfd0f34859a411da0b2937fe988e437f617fb0b95822ac16561d3b0a2d822ec3b76167b0a2082ed450261f150ea8879d4eefa151d04de85d32dffb0b250b118550c2df21e630e628b72af7fb53fd18fa85fa2d7fb1fff0a5a872d4cf7153fd8592824b42c461c232e7e87f0c27d2154305a187c6c3cc608ed045587314137a167b0a83854743f6a3458bf7ec20043ffe26f31025826c42b626f7d04e8820cc11021d930fa087e2c16aa0b75051650bf63a4a1e050ea7573f6125a148305949d3f645721fc2aa7ec7494394a09a505d287e944ed236550fe5828ac3b2616530ee997df62c666f7d84d8972f42b61777d8ade8f12aaefb1d250e028574413617b7d849685c6c37f61fe90e118508c3c3a3c90a1bec7ffc3e3e080d05069e5f4164a09930a9f89914107d797d8592926f42faa617d0f6f95574107d617dbdb6854fc565214010592824b42c462d2d1d6588f34fd7a17e92b0e8f35c299238d91ce58a4642dd61eeb04f585cac11561cab05358546c16b61cbb0efd821ac3af60b6b056d9cef439ca67bd0a2093ef62ed217290fce9cd72cf7b14010538852042a421c110b8485b82e77b14010b1199764ab7a0969059087c8437ea1e130e61556f628020a710a2082b04382214490ff0526f6c37a1edf390e820fac37b7b6d220e8257afd7b2b2911e68b4b444314ebd847082222ed7b0a8d3db655af63a1a761cb35ec7034293d46bd8e729eaf629b60adb0b95872ac165613eb315ec27ac4c1942bd8ef696262f97b0a8d322e572f610021c711d5388b1c2ee154bd8fff8774c37a61d930429820ccec0148bd840087494d8ba33871b2a974f43b261dd30ab9873ccac7a146504c889da41102082b0ed485e4c39d22a3d0fb9874e4566d5d3d8400874942ee61fcb13b49545428ca0af30b7985e4c10a61d730de9958f4132214b10440876a439d21d3905bc558f6100216b10f688220410521ce90abc872e2e47b1c710e928288c3ffe1ea9120a9bb74b3ba1dcd0de6940f439d20ab319c38764c128a1545316e540f610021d250f16850a410523feb0b8e82c74dbba09450aa285ce42a7223eb159b8764c3ee61dd30bc985ac417263452b6eec20043a4a36550a328220439e61ed11ab5567763a4a7a95210a82514aa2951dd8f16857a413d23de70a149f672ddbb1c710e928288c3b8a1ea9120a9b17413d209450aa282acc3b2662dd8419876cc38e617730fe585dc410321ca305688216427c614f8ac6ec7eec45ba0822a46ec2c94125a16230ab287314ca3a1e6304a1829f43f860883047659d7670ee2136a3aec74943ffe1d49322e82e5a96bb1d510b3c5cd7629fa1ee3043e58d76164a1bfb0ffd85cac395613eb056d8e5f2aabb515d3cae85594ecb9795dbb2e82c942cca3a5115be88f62a2bb16eb0ef585cac13561fbb0e038501c6d61765d96cc821c414623d311d588dac2b4bb1fbb0a3d829ec2e561cab04d585bac2fd61eab16865b176670e36551ef35d1765652545d9154824b2c8bb092d1d9b8777415ba2cccb42ec24b4f33a1ddd056e823b43f76147b053d85cac395609ab0b7585fac3d564e9d159487e5ad73b0b250b11828942e861e6305818208afb3b0a5305d48594c3c961dacbacec520c3ca27b69041151676570e1e62bcced1a743f76147b053d85cac395609ab0b7585fac3d56569d274ec215c5a1a1edeab4ecf61456521456a34edc474953a1edf16f28515a953b23d90fcb8e944d93a1c070b9585bac4c196c9d96cc8dac2993b0a71059282494144a3f1ca24ec29c4164a1623378e871943c4a16250f3185fc4160617bd1f4c5bc7614e20b250b1187394158a16c50bf88a3743cc56b1d853882c9438ca329ca98ec89343aa20974a18ec2c94125a162305518289410fa1e3918ba5947614e20b250b1187394298a1cc51f495c476165614ab145485cac39561edf0dfd8581c6d61761d945492872ac3b1401049685fa43fd20a690e348bda2943b441d200e5c876164a092d0a648b664479a17e90ff489694e83b1c230a11851747431441d8f5a9e076965269b8ac0ec26d43d6a0aaf14549edb49bda) (ReplayFast.packedGroup 6 0x1f7b0bf487fa439ca0ac120c5852642a5233090a7e5062e125a162305548b154175a15130aac825f2cd171401053885c24b9160b2b0b9587eac2e361fe90f8c82b042dc15c8ba24585cac3f56171b110c9782c2dc1448b8a00829c4164a16230fff8273427d6141b0bbd8701c2fe26d0b0bb0888644c6a16c50a208226c29361e630e5585aac39f609bb1edc826343c623fd0b685d782c2dc2086b0a35871ac11561cab0b5587c6c29f61e1b0ead87fa4ac3a68c304e25782e2802092d0b1187ffc139a0ac10b6087fa43e36089b0a4d822ac395616ab04ad859ec39f609bb040391a54138a14fd128882b8c131a62390a8e8f242e0171401053882c9475ce497339b9987cc2aca1709147389a242e5613eb0bf89e7cc3c2213e10a2082b042ec21fe90f8d8226c11561cab04ad873ec8d2a1efcbcf9c75acddb208ab0e4c8256c8d2951f38a7187f0ac3e7140104968a39c4d12172b053584fac2f360a5b05ad85dec380e20730b1c963cc39561e1b044d888642fd21fe9056082aa428820a1d0a909bb643c2158f38a00829c4164a162305b582b6c39f61e110e7287bf42dfa30610a248544c5b621fe104be85484124277a8b9b9c9a244a4e63739473824443ad60b6b0fb59bb6411561cab04d58586c113616fb110c9615292e767b3116b8500414e20b250b1187ffc139a0b2b053584fac16b61d3b0e5d82eec380e20730eda8ab5c1136149b0e5585aac16d60adb0e7d826ec100e1e110e7287bf42dfa3061130b851242a26098d16d887f843d9a17430a98874842fe967b3859287ffc139a1c65147389a2455ae53b38b958226c293613eb0e038741c395616ab056d826ec100e2617246e82632d3671fab043585cac11560b2b0fdd87c6c55ad5eb3934485cac165609112d598ab5acd671f2b0ff0822ac2cd55ab3aa628226ad567171b1cf48226ae5671cc72959c73bcd96562b38b11872ec380e2e0d0f315b2ce3a4a0b250e1b998cc3ff20ba50e028541482661f5f0bbb97b8c883a7d93217e8757c2f9e14830462878a491863b4b11a5821e4ff061cf93e5c5ccce14e20b250b11874346a9623d90e1188c5440e61bfb0bfd87fec2e5608ab0e5585e6c28b61507056d9f8ca8267143d0bbb5f8ce39ca4c9d0e128798c2fe217bd3761598ce3a4a1e2d051187ffcb1a61f13044987294134a1fa527e985974287a47d33a69824f42a7a1d3d0e9682bdcbbd25ad30ac98764c3f6629b7369182c642ac27168a7e9c7d7c8b0254fd3d4a9158a8fa71c710f168288c2cba143d3a69824f42a7a1d2d045682bdcb5a6159305c987e4c3b26179304298774c3e660ab30bf98a6dcc1e26d230df9870cc2b6209b10af4823542c521e91348485dc2b5a708011d5b857a413d252d10be98714c281608d50a6a85884499d74d385118728c6caa1fcb0ec98dcdab1a726f32fa985ddcbdc61f5f2c618757a81a714550dfa5fd4e287a441cafa9c74943c5a0a230fff87da4aca65d930bea9394c2cba384b09e986f4c2fa6179304298714c13e6158b0a258502c2c5a14d52f29824f43a7a1d2d0a918543c382a094d04ec8e96abca71d2530169a1029ca71d25301690c42aca71f5f3329c7ffcfb5a390f282985974a8ba384b0fdd86f4c2fa6172b04298714c1276144b0a05858b429aa1c4d0df285e7c3f7a1ce1045a5414e2f3e1fbd392c87bf2ff2734210ac757e4e3a1a354b11ec89f4440e61bfb0bfd87fec2e5608ab0e558701c3a0e1507056d91272fb271cdf2ec9d278c3ff20aaf32c95d64e3d421ca104405964e28021d25049687ffcb1261cc904e485724150e14a70aeb86f5c2e6e1cb70feb87c5c11ae14370f02870142a0a46e30e5a82b5c3eae2d0f3ce18520c287a13e92d098526c798a16ab0403988e2b12743e32df187c7c29ce1f970e9287814380a15050e738531c16be6d1305728751c27ae1d2f040f855dc101e08ef1687850f4f3865a1322b15b44e398e179f2c89854bc2fde09772f718aff2b2271caf0faf8b43cf3866a131e6e821dc2eae0a770a419684c7dd645630e8685d0cb1ba545cad09d084c3c596a138f1697b8c3abe1c3705079084e7c0634031f4787e2c1096144b0ec985e4c10a60a0b0f858542c27aa15b527f1825843fca412305aa9bf8e3e3a1daca7f1c20043c5a0881246087a542e3a2068adf1c7ffc296a1f1f0e5a823bc118e7ee2a1f1c539c3e3e1fff34aa87e5c8bc61f5f3cf185e7a8bc715c721e15e78e29de1caf0a6391b8a93c714e705af87d7c298e6ee30bcf5fb8ef9b26bfcaf71de38c16496ee38e5794b8c3f2e14ef0f8f91b8e10021fff0e5a87a84394279c33fe154b8e386e1f970400878b43ffe68e30b7287b9416de1cb5219182d52f1c7143d04c295af2d1c71fff0f8f872d4fb5a58c3168789bcccec6165d051b8731c155e4762b3b1ddbd43ffd47638e7382c943ffe4563382a858b4145a324b0ec98774c77ce1cef0eaf85ddc2f9e1f052b5e5158e39de0b250eaf8753c2eee16852b5e5458e3ffe4cc336d18e04c2f3d5e63bc1889feadcc708010e38874943ba60ab30a658572c2b6209b127d1825747e6e0b5d05258792cf75217930b29872cc14a663690a3292854168a177138b48540c15a21cd10ba0873a410d21d9921f253e8e3c5a15e909e1877b42972309abdd1c50043f56156b050d8216c11f60911057e964b415824b5cb6d1d448c395e179f2ad1c200438e21d250fff99a8c160217010e88875c42fce16170e8b85c9c16ce149305828edf4559566a38e928288c3ffe68a30b918589c14fe15570a4982c146c9615cb09e585f2c3b2608530b29820cc28961fd313395a28efe461f1ea451c764c10a608330fe58512c561d7f238a639070c386e1f970400874943c5a1fff2e9185b943dca1d1f05aa8524c160a43238a058d12c40955d238faf9348ada471fe51ba75348e5a1e16df0e9287ffc29260b053a1c8edf46816268ab891c86cc3b5951238e578531cbc4541238bf282af43c695e23bb1187e5adc471e030b0197be2ec4743c30a73853bcb445)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x221925fd5ffee125a16230f8d8226c293608ab0e5585aac3af61cfb0403983ea97f717e92b0e8f35cd3f617fb0ffd822ac3956086b0ebd82dac39f667bd3bbd8885429f969fb849699bec175a1f9d3834827ec2bf608ab0e55853ec16f6777b0a7e59bee2802092d0b11823b42ed21e1d050e85484c4721c110b0987dacad7214fca67dc24b42c461fab0ab585c6c2d76157b047d86fec8ef61e63307ddddec29fa0a7d0b09823b43c3a1fc2bbbdc24b4143a0899043e51dee14e20b2504968588c3ffe09cd055185b143d8a1ee30571853f4c4721c2305ce8263411da0af50b7a85ca4ecf61f2b0a55822ac39561c1b0fbd85fac5526097cbb3dc5004288267bd0bf4519ee28020a7105928588c3f76087b0a3d85cac11561cab0ab585c6c3cb608fb0f7d86fec2cd61f7b0bf5870442fd215213ced8e904cf760aa30f6287b8c2fe214fd0bf0825f2cf770a7104e29cdb43ee214fd0eac87f82e7770b250b1182314398a7ebb0fdd851ec7696172b0e5582ca43b72157b047d86fec2c0e087d311c8798c2c2614fcbf5dc24b4d9760b290edc874a411da52bb0e038581c2e561cab0b8d852ac55ad52bb8b118798c3c861fc3116e9396ad9771fff04e692daae97714010592824b42c46441b2c9d8599440e67cb909f586fac2fd6172b0455872ac2e3608fb0f7d86fec3a361f7b0a5585fa43fd222192b0e8ac9c79ae79db0bb4823b4290232f90f0e8b1543cc61613311c564ee14e20b25258d9116cbab6783b0b8d87c6c1136149b0b95822ac395616ab053584fac2ef61c0704758206c3b760b6b056d873ec137608070e08873942892629b384d85fc2f077092d0fff827342fd24cdb0b9582cac14d6151b0e9d872ec2ef61c072b0e8f35c3b6a41db0e08875ac16d61f6b0455872ac13561dbb04fd87fec2df679db0bb4823b46c1a54cabcedc24b42c460bad0fce85174e0d251f30a7e5076e28020a710592824b43ffe09cd0a9087f842ed214490e2487e2428ba1c5d0e7285fd415b61cab0f5d87fece0f14cdb8a00829c4164a16230ab58536c3df61bfb0e08873942892152104ac87f842cd61e6b04b5822ac395616ab0f958281c163608db0a208f35c2ed215250b9482a8ce0d15d5b853882c94125a1d290594823b49cb6172b0ab585c6c29b61c110bf48ab5c39ca144904b4829a4cd654e5b8a0087ffc139a0b2b0f3d8701c564e2ad70a208226c29361cab0b5582dac137608070e088985c3a42729b04c65116e28020a710592824b42c461fff04e687fa44696171b0f8d8226c2936172b0455872ac2d560a6b09f585e6c3cf6177b0e03823ac103609db0edd859ec3af60b6b056d873ec137608070e0887394289217f1314d87f84e13614810a90874844c2e089504c69ca6c11da0883197c85474863a1e62b94dc9f5c3a866238b14dc2c94125a16230fff827343c4a0b590f31853f429c609bd311c8708cca5608ecb84dc5004125a16230fff827343fc214810fa882224169a1ce30b718cbe4c47221110a7e52c6e164a2635248d87fa42e361f1b044d85cac11561cab054d8266c16d60adb054c8caac3821491b8496878a42a5208ed350d82cac2956172b0e5585c6c3d361efb0b4d8581c7402541ab50dcd9a44432171b0f8d8e6042e5608ab054d8701c133609fb2a0dc5864448a7068a20dc5004164a1fbb043d851ec14f63b4b0b95822ac395609ab0ab585c6c29b6166b0bf587aac2fd220730e08873942a4209592ade58fae28020b250a088204481d61fbb043d871ec14f63b4b0b95822ac2d5609ab056087eac2ad60a1b0b8d8216c29b6157b047d85d6c3ef61f9b0f5585fa428821c690b34825a43c7260eb0e72953ac293214fd1a55825f2a9d70a710b709062c3ee21d090594964e42a4a087d1a55583ae3e3267bca075c29c4164a1fff04e69eaacd366536b0e3285c24118a16e10e9492dae3fd253b30b8d54daebad6664b0f148ad2c16555d6b8a00829c4164a092d0fff8273490d60b2b0f95852ac1556172b0455872ac2d56171b0a6d85aec37f60aeb0bad82aec2c0e173b0bf487fa439ca26170eda82b041652098d0b70823b43ee21d4304b4879a414d21c5d0e98997642fe9486b8a00829c4164a2ad70b8d87c6c1136149b0b95822ac395616ab05d584fac1536159b0bcd82d6c380e145b0ebd8541c15b61cfb04dd8201c14321ce52f55851042dc21f710e8487c24ed96157d34e582ca4cfd15eab8a00829c4164a1d290e6082d8447561fb8bd55c500414e20b2504968588c3ffe09cd334592e2ccc96612b0a4082b0416c21fe90b8d8226c2936172b0e5585aac27d61bdb0e9d872ec2ef61c07056d873ec137608070bf8876d439ca2f75052485894124a1e63197c823b48a5614fd0a71988e43846652b8ea1826328a57092d0fff827346bea23b105ce944ae2fea098cb095c500414e20b250b1185104c856172b0fd585c6c29b62c550b7085fa43fd2561d0e72855f42a261f0904b49d30c12fa1e631d0e87deac8570a710592824b42c460bab09f582a6c2b360b5b0bbd8701c14324d4b0fb887c24a9961f1b044d8526c11561cab0b55875ec2a0e0adb0e7d826ec100e1ce53b65855f4d396141d04de988e43c261e62b4e5c24b42c4608ed043e825a4154614e3046c988e416861524bb65c24b42c461fff04e6853f42a262c510f31826342bc61d03047687e742cfa179d0a92854c4114154cb8592824b42c4617e90ff49587412d208ed0f0e82874da961e633da5853f42a2616130e7287f0cb1820adabda5c2c942c461cfb057d872ac2d561ffb0b6d988e43c261ce4b6a5cc9b465f14d4b853882c942c4616e10bf8821ac28d608ab0e5587c6c39b614fb0f0d87fa4ac3a1ce505548249465f21e62b325c500414e20b2504968588c2ec222190470851042e361f1b044d85cac11561cab05d584fac1536177b0e038266c15b61cfb0bf8873945eea09250b128798c2c3217bd197c85a6429fa08ed1b3485e7411414b8b8a0082c94125a0b2b0f9585cac11560a1b0b8d8536c11f6) (ReplayFast.packedGroup 6 0x8010f16822042c52162109f685d529faf27452a2e5df5e164a16850ac282a5a8faf40d7351c9db5c389613c30ec982acc83ad63d7840e8a94a87af1fff0e069bdf2bbaf3f373b6b5b75e3a4a1dc5391e5d75e38e215cb0be58764c2ca61593041987f4c13620ad13d0a85dc283af1e2d0af4827a43bda7f793d4b5db5e3c5a0a231c499eea43b8613c30f018580c3b5a169d0ec18b78c39457cd78f168510caefa15d10ae18774c3c061d930ed687c2c39161f1d0ada8b4a2a1af1d2504ec9ec5a81af1e2d05119a8e427861dc30fc182e0c3b5a0a030e5187f2c28560a2b0ec98214c2ca61dd30fc997df2baaf14b522ab85954e6ce1cef26cb87e5a8aaf09b50f8f5e55e2802092d282b87fa42fd224c93d2b85cac1656151b2b0e8f35c288217690ae08717413a97a57859285bac3e7615bb0a388e9443e920b490bf590d1439560b3b17ac5d15e3ca25057156b82cac2956172b0e5585bac2fd64f96a82bc5c6c2936172b0b5584fac2bd64f979d28851c2ef2f147b119489692cf2f171b044d8526c2e561cab0b5587eec380e1cfb04038b1445bba14fcb6cbd557416494d978f5a87c7c386e3f8f0bcf8b43cc32e74390b2e8d314146e4a96b0cbc78b43ffe2d0f3ce18fa3c2c5a0a2d19258764c2fe6228ebd4bc78b4278642bd0ee152a5ecece16deb94bc25a472115297844f82c34293d4297859287d9473b55c978592820e4892e0b24ba4bc20ecf3cd54978ff48f35c72114497bb8b9e25e3cca1d650fb285394660236b30b038781c395609ab0a5587fac8e8d77179c3b8c4daae2f1e2d0fd48227470357b17b2bc9e3e2b62f1d25051190f94dcc61d930ac98712c7e6e5e6305018728c93521fc511c35945e93ce1622a28bcfe9caf8a59e6ac8bc2c943eca33010e038581c2e561cab0a558cb9abc2f3fa72be29e79c1076172b0e0391b64660216fd0a0082c94125a79e7041d850ec3876163b0b95822ac395609ab059582eac27d6151b05ad872ec17761fbb0f3d85dec380e3c9d0ed58586c11761dbb0ebd82b6c39363485103987c14390a09110f089379c29025de785609701c37d14de78a00824b42882205530ec5179ea3ce16debcf3cb0c483cd59e78a0097694e5cd49e78f3e89e9ae3cf0a830f315479e3ffe1e0d0fcb5079e45b253250a3d8b49c3c214ee7853882c94ed8617050f1c8edac2dc215510f84825d2e5cf7a6526d2851042ec20910be73c2c943fb209853ae05339e2eee1f5f0ac78283c3a9e24150be75639e10763ef5104c5239e3ffe08570e0687b7ac1cf1f11044885ec2fecf24f5059557d9e391a3698b7b3c2c943d0a13e8bbb3d9164a3b957679f9b9ece2cecf76bd0aaf51d9e27923cd70b548cf52d6cf29b11d6652d9e92821d24b9b3c7cc4face3accb1b3c7fa4564e17e8beb3ca6c415be08df26b3c2abcc2cd75678e9287ffc2926546727335e59e14b6165b0b95822ac2e361f2b1e345859e146e5e66a0b3c588c3a1a3f90af33c2d7c2ebe6066a733c74943c5a0a2337e387ffa8ccf08010f169119cd8ce14d5046a8214c2d2a1e950fc98592c73ed6c678e198512c28564902aa33c7494160a7fa6a233c5fcc10161d930429820cc3f96144b24815819e29de40678e739de9aff4f1d250fff8524c57567438bbd3c72bc164a6b270b89879943aca1f650a728264c660236b30e038581c3c0e172b0e55826ac2e3614ab0a3d87fac834e66a704138207c8e8e55a3052f5069e3a4a0b0515759fb0c163e0b273f6c8ab5acd4f26f315d594c9ca54e168709eb91d1c106d52a78f168288c3ffe58c333938e12c6e6e1bd30be987f4c3b2608530e298594c2d96144b0a0585f2c145a08d50b6f8770cef320a9d0df18590ace4f7439058f82c9c8e8e095eb593d831cf84e1c37319354c9e2faa55a2b193c7d7c3a4a7e27229382c14163e0b27220e9348c12bd45278e9287ffc924e149328935249e575674392893c2c7c164e441d36d15f89ed04e76270e9282c142dbd7627aa6389bcc709637370de98764c10a608330fe58512cc7861cc7220e5f09e3a4a1e2d051187ffc2cba68272be385a1c104e5fc705935a09e3a4a1e2d051187ffc27ae081f058f97f1e29266fc7858289bccf1722e2aabe3de71cfd861c370faf9531c4de6384b1b9b86f4c3b260853041987f2c289655c7396398f0aab8f16df2c3c8b4ac38ed79c78e92878b414461fff049c94b1c3d5a1d2d0a9185efc29260b0513798e12c27a61fd30bc98594c399617cb19a35cb1e3d6a64c6a963c70dca2c61eb532638abaca98e1777169585b7aa98f44c70e925931e96527ed8a263c72943a4a1fff0f898224c134a1fa53a695831e2d8672b32fa35fd1e3cd208ecafa3c731c39de67470a1e9ed1aae8f08e1112259d1eea8e7b46a3a3c7ad47bad7b478eef9cd1c3a4a15050fbb5cd1e3a4a1f770b1b9a10413b21fa50b0789bcccca5754785928588c130a441d380598face97615650e329ceece50e3b4b1ae59e11cc88e1e630f6287b8c15c662390ff4829c4125a171b044d85cac395613eb0bbd82dac39f617f10a7e9b81c382164478b1182a8c908d7847840385aac29361fe8a423c24b43fd2171b0f8d8226c2936172b0455872ac2d560a6b054d874ec3976099b04ad827ec16d61cfb04dd876d43822758720c39c1a411d975878a00829c429fa1e7d0b0c87a64138a1f710ff08748412426686a0c3c24b43ffe09cd130885074131a0943311c59a1e2c461fff04e68584c1226512b16285ca1e28024f070e038281c2c0e172b0455872ac3f56156b0b8d8796c2d7608fb0dfd859ac2956147b23bd870442fd222190a9099eea9e0f0a710592824b42c46467b267d85cac165613eb0a0d8546c2ef61dfb380382a8c2d8a1ec50f7182b8c2fe24e07044d8526c395616ab05b5873ec100e1c110a7e988e4dc0f17e112d35381e125a17e92b0e8f35cd80e17fb0ffd822ac3956086b05b5873eccf7a14fd2e03c7e742ed16c078a00824b4c4721c230a2e85da415861521059082bd42c9170078b118798cfff6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81d0541823b4d63a7b690ace8ade4ab7963ef8b1182cac27d6179b0bbd8701c4c1a41b70f318bc443dd60a8304559ac742c3608bb197c95ada83df085b0a2d85cac11560b2b09f587bac4c1966ef859285ffc10721dbead77c2c942ffe083905135cbbe164a17ff041c851fa85df0b250b1195dbc27d61beb0ff585cac115609ab0b758536c37f60aeb0f038739428461c231a268798c177215430b9885ec2aedf0a71059285fc4298a4d6eadb7c2c9410626d6f052d85cac2dd614db0dfd9a9bc2f616d6f8418827e29adf0a710b1185fc428a21fb9042d8516c2e5608ab0e758701c3dd617fb1a2685ec428461c230b9885c0c6629666f8592873142e06635d11ee5a9be39ca0bb90e115c9be14e2144904248784410e234a505b55b1be14e217f109f585cac3f56156b3c37c5b841221586f859a87752d0df0b250e329686428a25804b037c7944fe29406f841e97ebaff5f15950f1057ebe136a7aaeb7d7c26d4416d4faf8a00829c43f76147b053d85cac395609ab0b7585fac3d5608710a388514414a23e88b6d7c55ac16d6172b0e5582cacc57945af8a00829c4164a1f1104488545cad5d51af84da82c9429920839118b8739444ae3ef50a6d55abe13ce14c92f1b85ec2f55f0b25041c91f92d55f5caf2ab252abe164a1f650a72895ac660142af8ac88964af95f158536cb572be2ec26c24b657d7694565230451553552be14e20b2504428bd8af15f08bd13f5562be11da1d4331c7522beac9e772f1d66542be37f6172b0fdd8aa9afe5f27d1110e9059ade5f0b2509ec9a93aee5f29b105578237c164a092d0b1187ffcd85e0b6d0bb685ff43ffa08630a938545c3f5a16a30b3f8264ce25e1d9f0b069ceb4a79e6840b897c20f4136a7e2f2097c52343fbd7e2f8be1978be37f617fb0ffd85cac11561cab059584fac3af60b6b0e7d9c8be3dfa207323a3878441222524f043e5b0be2ebe602ea617c7eec14f6172b04d587aac734d782f8e038581c2e561cab041d851ecab1d602f859297f3c132616deafe7d6f3cef9e083d0b6f5df3e3e3e1fff0b069ceb4a79e6166ade7c5b7c146e1cc70e7398f3aa79f14b53e6c58f3e39de40cf22e79973ceb9e5d5726a75d73e3ffe160d0f8f5973e2d6a5c96a2e7d833cf99e7ba92eab9453c3a4a0b250f168288c141e155f0f228a14c291a476d1fd3954543b5a14850b7e853b499ce17cf328b86f147cfd7ccf8fff87fd4381a09b505928557c3abe668d0a429339c7f4e1efd0b7e9ce3c793960cfa2aa87c7a819f694f26a7859542abe0b250fff85234ce2a17650a429b53cfa9e17cf0bcf9963c381a45170eaf5f53e2f9e6dd73fc95b53e5cda3698a6a7c7ffc3e3e160d39d69c3a43ffe160d3bd35a53e3ffe5d570b069155aa29f1fcb0a15828ac3b2608530b298774c3f266c94ab27c7ffc3c1a49b6a327c588c2b361c0722ce5a93e40e609110f089493e28020a710bb08238463421440b627c5004125a15e50ef284f942ede09b5056a820ec3876172b0e5598acc39f616fcbfc7c26d47f4e16fd25c79ee3c380e172b041d9563af71f16230f318250cc71d4b8f8fdd9ce3e2e56156b3a4b58e3e42ea17c3040385aac1476558ea6c7c2c4c6d9616fcaac7c26d445b1658fa2db9e70c77cd798f85928520c2d0a1c22a4c7c52f411c5718f8f0182ae2a31f15c305768770a831f0801051187ffc7c066c670fc58212c10a61d930bc982d4c2da615f3044582b2c14161fcb04998542c3c5615b531879023c2b864dc133618558c2c9a7223052082504c11f13d50a9a5023e10021e2d051187ffc17061f832fdb8728c3b5a13c30526852f42dda1d3505209c88ac61f1d250f168288c3ffe657726e082e0c3f061ca30ed6829342a8a3fe8b487c71c43a4a1e2d0bff87ffc9bee75f70ae18780c2c066ef7045293fdc3b261d530ee9878cc3f161d4b32bb87374dfd20b1d0f8e850b4b01e17711114850cc282617930e955603e100216d10e7a87ac42d1616410429876842e661bc10ac453fde3c5a1c4b37f1949dacfef1e2d05119bbdc9bee0b830fc18728c3f96142b0ec98214c2b96164b3d1c537de3b8675f78ae58772c379617cb0ec985e4c38a616530f85824cc2ea61fd30ada995dc9b816ef78400878b4144648f70419850cc386616330ec985e4c10a616530ea98774c3c661bf305458222c145665770ada8728cdfd20b833b3b85dd291ef08010e38878b4144649770e5187f2c1056142b0ec985e4c10a61d530ee9878cc37e60a8b0445856d4caee177137f485b44be821f750b8e820843b296577840087a443d6225930be08768292ef08010f1687ffc170608cd2b3b8764c27e652773b3bc2084ff6d56778400871c43ba61e33213b859044b263e0b0f58549de3e1615b51408509de10021c710e9287ffc3aa61dd30e7987e2c2b961da10a168570c2f82164d0f5885dc411722b5cbfdbc7c743b295fb78f168288c17061f832bdbc728c14061daca3dbd035c3896164b0f258764c10a616530ee9956da876f47d71f9b8592c3c9608530b29956de38660a5321eb516de3ba648a30de9566de3c5a55390511526def7525dd6b8dbc6f4c87ad51b7973682b52c36f1ce520dbc2c942c4616790fdc82a0c75d61e38ab5bd4c74295166b78ed5822ec3b761d7b056d8d212956f1d250bff8255c160a1c7ea15bc24b42bba1fdd04765b2de14461fff0b1688924145964b789ee962da896f13dd0fbe962de16fa177d0b6e89faae16f33010e038581c2e561cab0b8d851ec55ad4f378fff8745c3c1a1726b39bc588c14261c130dfa56cde2c461d130f0986fd2e66f2b2916968c114558233e8be9bc72d47bae179eb69bdf3642dee5178ba9bc50042c36099b04cc85a6415821ca8b49bc7944290608230a3c85d0c3c7141378ef5826ac280d5e378b75945749c6f172b0fdd95172ac6f16230e03887d4ecd17a37853882c9438a217f10e128739415b61cab04f58e462b86f13eb0bf587fac2e561cab04d5823ec28f62b9aac1bd40dc11821c291e9785d52a06f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4bfee7c0c71c527020b710ec28711c2c8e14670533876bc14de166f0f9785abd57028c813ef66ae06164a1fff041ca32043d2e4bff303364e062ebe08015cc087c04390e168704538729c13ae1d3704db856dc2fae16374ac0a3204cbd99581859287ffc10728c810b8b92ffca565b981cd0082abd0a02c9810f8f6a606e8ba7b6ce4c0ca6c4164ad081664085685ad020ba10f838551c278e09270a9385b1c290e5f1f29df9e70c2b0a48815b40d38dc2ad5d681ed40827f43c4e1e170f0f82afcf7fe79c329df76a073a02fd015640bca04158e8c8104437ca06a77e15930fc98764c10a61f8b0e19850ac5dee2b0f7000b9005090275ecd640ecc0415cdcc818a73bd2031903d40105927d206398e98810e6f8531ce37e84810fcb712074e021d24c240c2c942b0a14c951808557b31031d2504fe8789c3c3e0abf38dfa9c04f951d081ff80abc0413fa1e270f0b8787dde01ff0185d087c1c2a8e09277780e0c05ae01af01dd808539c39be14c70a77b5c063a4a390f05afa9c0697ca2d0f0fd28bcdcc32dbb018592856853a02fd014980acc050602d40104436cc06164ad4010b9364c06158e0ae7418068c0663ee0a8d780060c071a0253befe80c2c942fbed40139f667406164a0aef0acbac004df298d018ac987e4c3b2608530fc5870cc28562ef7304a6140628020a710592854443e2208910b838559c27ce09170a8b85d9c2dce08395f0094efdac0279c338ff6f8063a4a0b2538df87c9c2b0a0a8d22d798efc3f4a4b66eb00c2c942b4253bf0f939e70c2b0a0a8d244093f5c3f619a018a5a82abc53621cc759008545d6801b2018a00829c43ffe1cc75a0087c44112217670b73872d4adfe08e70f9382a349e824fd716766d007b0021f1eea00c7cc42b0a7cbcf200d9d7415ba545d245487eec45264746ec00c2c943ffe1cb52b7f9effc107267fef800cbe24a8b9b0018546951742b0a2b28f000c4fac2fd61feb0b95872ac135608fb0a3d8781ca8ba5302b3ffc5e7cb35266febdffdcbbcf9515bff8a5a872d4f9b14bff8a5a872d4da6d53ffa3a382ddac7ff14b53e9b50ffe6a8a1d24beffc74942c0a4f68b6ffc58642fe257470f31557fe2e36089b0b95872ac3f763e18b4ffdd154c0f208c6b8ffc7ad411cd51ffbac982002c3ff27693633507fe883a179ebf7fc571c2bce1cbf0e2b90f0c9acd56ff8ad09f362cdff43ed237fdf3643cee6d36ad7fc78b4144616ad0a5187ebc2d3e0af70ad09831ab9ff171b044d8526c2e561cab0b5587eec39f608073c205a3fe81fe0b24a47fc29c413e215f125bf583fe299240ff92d28739455f2777eb7bfc708c826e1470bbbfc226c3ff6390939df87fa2f6ff67971c84901fc3fd14b7f8f938bce4cf2e16eb0ef58e4243fd2172b04d587eec280e73beb2bfc2c942c46627f0a439fd4ce01663eb3a5d8559438ca73bb39438d72cf08e1fe91da58d7d43846089b0571872ac3cc61cfb1308853f2c4ff1401053882c94cf2e39090ff4901fc28c21c610a64870442ad60b6b0b95872ac3f761ffb39df501fe2802779739df86fec280e172b04d582cac27d61deb1d28851c4fe7e0870b9dfdd074125953bfbf7c82002c77f6c6734349199afb7f09eb0438576fe8b5e1f26b6dfc588c10c614630a938545c768945bf856d8526c55ae561d04e28e6c2e37f1fff0b069cd9ac37f1655335f9eafafd7f1d290e3485102dd7f0b250bff820e42fb21ef6b35fc26d4759946bf95949d15af57f60bf0b6f56afe125a2f2313d19b2fc2dfa1fe90bce8726c534615d4b65fc5004125a2f2331b989e8c2dfa0ac105d687e74155217e9172a8586ac17f2425219f8eb32fe7f0b211f8457cfe2802171b041d8885c3fd217e90eea8575414f615c10f908b2a2e67f1fe90bf498cfe16527f46a19fc5004164a092d0b118264cf07e09c90ae48775c3e6e0ab705db851b43eae1fd904c284fa42e361f1b044d8526c2e5608ab0e5585aac380e1d7b0e7d8201c3dfa16fd261f82ef43cc61613221f8508a987f1623043e8538c3846443f8a46878daf07f14010592824b4dabe1d470eb385cbc37de141f0a8f85a042b02086d0b36855dc3fb209853aef56f7e2c460ad5041d870ec1476172b0e5585aac380e1cfb04038865aebbf4045041d850ec38760a3b0b1d85cac11561cab0b55826ac39d613eb0a8d8296c3bf61c0704758586c28b60adb0e7d857ac100e1c9b0b7e8e4243fd20aa9326f85a3474a214710bdc88f72c9bf162327af8798c2c261513110a8508c3f86170d04dc876e43bf22f75059853d7e14e20b250b1182a8c398a1703311c8708c2e1a148d056185be43df259391beb87392dabf0b2504968588cf8be0b3d0b9e8509c282e17ad0b7b823f43fb20985047d853ec39f6172b0455872ac1656161b044d870ec3fd2425f252fc50042baa1dd517cb9376284bf148d09ef5f17e164a092d0b119de7c2ffa1ffd04318518c2a4e15170fd685a8c2bee1fd904c2978bcc4717f9f859285614130a0896a7cfc5a34d13d779f8baf82c94155e08393dcfd327c2eee6b9f859282614672d739f85929bebc1072176504c2823dccd3e1f76a6cfc2c942c46170528cf87394144a14250f31825f415067ba2a8cfc29c4164a16230e62853143cc622470bf8879f45a8d669f8496826d4985e3fa73fc79e0bc3dfa16fd04de962ba853f1d9737d75f27ef31e30692c73942ba993f148d0aaf5d27e164a14c9041c9a1bcccde5b6f21775a27e14e216230422851143c8e16670437946babe3f1401053882c9428c21c612d77853242c217b1f8ba1858c4dec21df4a58fc51f414b1731fa7d78ab02a63f1e51053882c942c4641ef3d5e858c452fa17b10b7585cac27d6141b370f87394384a0a25220f85fc43cc61d4d31f75b87e14e20b250b1187194398a14c50f3185fc42d9a3a590b098ff4414fa13e10f3e97da2b83f2ac505925b07e164a17ff0f5b8264c3f6d641f96cd87eea883f0a7104968588c16560a6b09f585e6c16b61cbb05dd87eec380e6daf0bf8906dc3cc6) (ReplayFast.packedGroup 6 0x9d210b2a820f42ebecc10fe08c2cac3d56172b04d5829ecf6f9ac11b03787d3b9823092d0b11a00442ffa1ffd0a318549c2a2e1fad0b51826d53022412f0be16604637f617fb0ffd85cac11561cab059584fac3af60b6b0e7db0046e5de722ec008f4a8429ceefe0dff0c78b411ea6be50fba7bf86298e0b5f0e57870dd1ac2d7a10fff87cc58fc21c0d0eaf71f863abe1cdf0faf8739c164a9b6145f087f64993efd20c5f0c7495fbc21ff90a828f3742b0e1f770a46826d4f93dfde18bbb8a6c429de54fd04da87ffde5c214cd04668200438e21d250592878b4144617ff0fff8557c291a6faf0a4285a142f9e15d12bbe8774c27a61bd32a5e8764c2f2608530ae68753c2b2615530469820cc38961fcb0499878ac2e16602f0bb88728c156a1ed90f4896f94855e1de10481822043b5a1da93fd77cb8739c214ef0fff953f4285a1f8b0a258764c10a6159304199c6db39c3b4e10ae882c94993e6faf0a4285f3b69c308010f16826c43ba61bd30ec98214c106613f30f858722c3f96144b13b49240d21c21ee504f287dd321c31e2d0ada823d43eea0a9d054a9327cdf5e08010e9282c943ffe17650b428753cc05e08a57db0859343b2a14212bf47ed871542ef21050a946db36c31d2505928791c165e1eaf041c826d4291a476d1fd387fe42eca09852617879dd91421ed904ec8723c47821ff6c6b0c71c43a4a0b250fffbbe84296ad7a165308791c2cce0b2f0ad78703574c21e770a82852842d423e450ac987e4c10721d9304298774c38661eaf0a46a1704af8a17650a4285a143c2215cf052787b842ba21eb10f4885dc4278a2354dd30c2c94130a1fd95150852343d5dca618e638739c3ffe4c9f0eaf8703429de0b25041c8ce5cd73e1ff90bb2852142d0a1d4f0e38874943ffe155f0bbbb81842f9e57c51f22822c43d221e1105c987e4c3dc21793042982ccc386617710a6684f142b11e0618bbb8f9142b261d930ee99cc0c3d61dfa18b8d8fbd4d565efa18a778737def41cfa1859287f64f6fdf7a1e350a9e85af43e7a14bd0fea84132de7a1afd787e5b4f431f317dd071e8610020a4171507ee8703421f5f059287ffd23421ff524738703462721cb105588271ce73e083904da8ce5c7c8a57c50bb2852142d0a159305c987e4c3c221fcf0ba78764c2f2608530f7087ecc2ae61cf3053982ecc2856276948908783c1032342113608763b234379c31f228a6c4136a7b9ec0d0c2c943ffe1e470b3387ebc2b5e1eaf0e06820e4136a148d3ce191db47c8a09850f3b71a86136a0aaf4d507ea86164a158527cf76a86392a1ed4cd50ca6c51542148d659085e7b154316e70b639dc5c3f3dd2a18b8682abd4141e2a184a0858d34543092d2e7f8955dd1421fe90bfd8201c4c6a08ab0b558586c14764a5f048e87753294357c51fd3930bc3c2216fd11e087b8428fa31210e477a286be7e3ef5112b722863a4a0b250a4285a142b9e0a4f4d90922bb41430b25041cbfc8301437caf05927fc86164a6faf0bb2a2c833e4309b51a107bc863ffe165f052f8239c118e17970aa7b1c84d85e1bcd3d4a71c863a4a1ed904ec8263c68421c0ecd90c7294134a48bcd590c6f241231cb21923b8da6316431ce70e6399a7c2abdd3218e388749414461fff0b268f17306432f390f937f486164a098504da8ce5b3a430a71059287ffdf3821ff514d8ae48413e215f10bb3820342c1a1f270ac2916bb72430b257b10856147279e9218f188cf0352431fff789099af4172df1218fff820342c1a1456c890c749413b2a1218e928288c3c8a7dff0de490ffc3d721bc50a0c8728c2ac62f4efb10c29c42c461fff791086fc4108a144504b787abc115e160d04cbba886164a6e810a649907ca8b9f22184968588c3ffe8c210bfe87ff410c615270ecf8208c101a160d049f890343aadcc21f81082c9318431fff65e086f1c153e15df040685834387e0a57481095175b0431fbb053d85cac135616eb0f55b4083e04308c50f28851e3a043c021059264086164a5a754010b00862992afc0c010c5bac3bd6172b04d587eec280e27d0d7e0c500428e208710b28adf0614621440ebe0c2c944b4aebc113e89ddfc100e1cab0b558556c3eb645bef5e0c98d44b4a27d0e5e0c500414e20b250fffbb70428c21c610ba385b1c2c1a14870a64870456d0276bcf6e0f97043e3dadc18e038581c2e561cab0dfd851eca8ba7f2ef2e0c7ffc101a160d342e61706b03a476cfce0fe105028229b1056f8539c155e175f4560850f4a8ba30a512128bc9413ee098704bb859dc15ee15870a7b85d5c3f76147b053d85cac395609ab0ab585fac3d56cac175609fe7c112e0a8d1d288be23d58351ff3ce194ffb958363ff0fff62b06164a1fff0e6f85ddc130adcc10b838559c27ce17677b20a2d03b9830b250fff82615498276bd057782b1c13be16c7044fa43051681a4c18a63a23043ffe16470aa384f1c2e8eb9410e5a852d4d3fd88c185afb83043e3e1fff4860c72d483fde0c18a778531c164af74104c29fe7c2cee0af70ac387a9c2eaedb410ebb7dd0716821677057b8561c3d4e17570ebb87ddced7a08976da0d47fd1a0279c305bb970ddc8018b41f1a087cc4cecef4410b7364d06285661fef1a0c72bd7282f1410e538205c2ece16e70f93947fc2b261f933ce1a34043b26085304739f39c3f161c330a15ac50413cdb9418b438209c2e8e148728ff9e70d1a0269fef8a0f45043e3db14193b49240ba2831f5f60a087e5c386e51fee0a0de70c83fd81418f8f8539c39be14c714d885d7c155ed6410fffbd906296a1cb528bc75906e37e7f9f35b3a490414e20b250b1182114288a1e470b33825bc3d5e1e7704cb82a34287a60fec920e71042bee15870f5387ddc112e0a8d3a2e8b89b3883143d5a20b11042dce1f277a20c2a3491fdb4418fef8755c151a6dbef220c5b1ced7a1486e220c557ced7a1f96fc20c2c943c5a0a230fff87da59f020aad045185f1c104e17e7040b87ebc2e7e13bf0b4f8777c10728c810b2b96bfc2b42))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf271050785af48c4617190a9a85d04282a17910ef98714c3da5f271b0168749364e31fff05c182334285a1f8b0a258764c10a61c4b6e38c4f2c7e6e1dc2f638e0c443a4dac71b65b8770b98e357c53cf3b51c44a4e083aea38d5f14985e3fa73cf39e0bc1076143b0e1d8c1842e5608ab0e5582cac175613eb05ad872ec17761e7b0bbd99adb80e314011c3b891ddbf421dd50aea85fa43c2a2b96e7d8c74943ffe16c35718afcc5eb62fbb105438221c3a928310fdd8c74943ffe0a374188875243b4a17a50b2b8521c3e4e15570acb85c5c3d2e1c570ecb85c9c853e2c7105cba7744112e476d32bf636c67c8a43d6fad8c5004125a1f315d58a1ac48fca1e87055382a041302146d0f36aa44414e216237718aecc51d62e8d10e55851ac16d60b7b0e7d8fd0412221efd043e85b8429c61d0937bf63ac711a2142375988588c39f616070b7e8cd5c3df986b18a00a1cc41259bab18a00b0ac515621d8105c085e05c8818ab1851bb4ac3e56363bf7f68a4d03a563140151588210480a9a2b18e7791db385631d25051ba0c443b4a17a55658aa743d963d3d10ba36b2c63e3e14e70a63872bc386e94b0ea58e77442ee194b18eef85f7c29de9dd105af8b1c3f1630a710fab84fa4a0ae171b044d8526c2e561cab0b5584fac16d615eb0f088244410e21d091e306fcc6146e8e317398bdcc573a215757da8bfd43ee63d7310abaacd43ae63e9d1202aa5743ce631401049691f950e6315e50ef296f7b7663c53179988fd05d6631cab0fed870ec14aa15d4f998ff4c42e561fab0ab585bad466309110a38871442dc1fd318b1186f6c14aa15d50e1d828ec395616ab0e7d8201c2dfa1efd0a118584dd261c531850a97d9cb7be083b052a85cac37b5e9318b11874ec380e0bb50f3182c0c3dc616e30e1185fecc6ba08ab3937822ecd8de1c51053a7b8c70922aed0d718c52d5c4628a30c718c74943ffe83110f24825242a921d490a52876942f4a1f27214f82e5d5242080d7aa88215b14631d250fff828dd06221d490fcb788c63e62bed104da874943ffe0a374188821943b4a17a554e8aa0c42a2217070e538299c2ace13e7040b8279c2ece2c710406870cdfda25a98d418e57443e3e14c7401882b9412ce13d7040f8247d3ba2bc90c018eff44766e17dedfe8c53bc29ce1c71051187ffd57a2dbd10e578b1c43b1a0b8d0e9b87f343f1631cf0ec98564ca77ddbd185118228c29462c70d5e8c70cc10a61f930e1b94efcd131d3d185d087c1c2d0e16470aa384f1c104e09276ee8cb1c53ba308330e198764c10a60ab30bf987e4c2c96cf50cae8c7ffdd3a2b9d146408271c101a1746dce8c227c3ffe080d0f6f7a74713a21ffed4e8e474563a2c1d0c4e8c27bc101a176ed8e8c50042f02b750c8e8c500410824b7f0f53707462eee1cef67d07fb4643d653bedf68c55d566a2fb510f1bbfd435da30b250b11826d429929cd10eeaa2b44392af911446887bf428460bbd059a8250c12221e631118855ab15a30a710f6d8276c3bb6172b045585aac380e1d6b0f7585fec29d6b8d0ce68c29c41076143b0e1d828ec2e5608ab0e5585aac380e08eb05b5857ac100eb8d19a268244566221470f468c576c38761c950eea623463ff608070e5585aac16d61cfb051d82444b0de1efcffa8c74943ffe83110f24875251ea21f96e7a8e5d443ffd8f5184468731daea1b751b13f8561baea316ef53a865d46a77e5bff139769d46bc6e765d518895173f6a314010e9287ffc3f0208414188875243e4e088d22d76cd4628021d250fff87434146e83110f24825242a921d490a52876942f4af5510420976fbeaa314010e38b19442f020ba10f8385a1c2c8e154709e38209c124e14870bb8820cc38661d93042982acc3f26164b53288b794107a545d0ba387eec38f69c91664885cac2d560b8704238216c37f61f9b690869946764ae440e328e1e4564a29a510abb850f509219a51af1bb40843d5628a904d5829eca8b9b2518e3882c94125a1e970e2b8765c2e4e0887044bab7042ee2143d3fa9850cc79a2a4911ec29059c515265350bc987fa42fd2d0910dfd85fec3ff626350b548f35c2e5608ab0e5585a5c14d6151b05ad872ec10d60adb47c887394cf7a17690fce967b429f98f918a00956f4cbb213c10f9082c851a2215830dfa61e4638e29e910b2b8555c2b2e17170f4b8715c3b2e17270443ab7042ee208330e198764c10a60ab30fc98592d9b22475d041e99a7b9b230b254e488bcdd992253bf0a4b82a5c13d215e904628520c279281912a2e87eec38f6172b0b558216c29b61bfb0fcd821e439ca6b9d0f1c60646bf2673330e4b87aa42d2d9e91e148a8a45ed22b69104b3a3203ed23094746406da47f92208330e198764c10a60ab30fc98592d1902da918a00824b42bca13e509eb8207c123ecc914e488793d1c22080ed148c2b951901c291c640ab2442eddfc91b22eaf2463a5e13ef1638672463f2653bf20746b246107a8490e648d4efc84698c918a6d82b6c2e561cab09f5827adba21a4918b8da744429358491da888854482ce1bfb0a0385cac135613eb0ef5b7443e1230b250eeca0243a1230b250aec95873c12317f1047087534e2f180919e0c85fa3fe231401053882c942c460ac50b6285fc43cc617e10e08ba4847fa19711e98887493ce231fbb0a3d829ec2e561cab04d5855ac2fd61eab37976ac467c8a6ebee588d47fce37d8b11859584faca95db3118e8482343a623a1210f2286f244925a3118fdd8c3647a61831185928264c39deb210ee88cacb414e19d118b9585aac380e080720b36344613a61f7317a46d446164a16650ab28e944c6ba1feb18f69059bf2231cfb30bc872ac28627dbef488cea743ffda91185928588c2cca15651d2898d7427d61feb0a118708c2e5609ab047d8781c3dfa26970b7e6b846f38653bf624063846164a14830462879442cea1f3b045d852ec2e5608ab04d585e6c39b617fb0e2d9d67394231e111c748f18410e1b211846fb8843a4230b2504629a4dbc423) (ReplayFast.packedGroup 6 0x8ab0e5582cac27d60a9b0acd872ec3f761dfb0e038206c13d63eed050c8510474e60a310df0887b457c21e7d0bac8a94c3e42228cd894e78a4eecdd129bb8b8a16c55821fbb053d85cac1356156b2694778a63ec24344cf14c2004bb3264590ae58772c27960ae90ec985e4c10a61fc10ac9876cc3ce61fcb0439875cc2de608810b20a5c4314531fff050687d74d56253bf0ac982e4c3b2617930ae58e89c27865d997e848770b58532d2d1c6c9b6bc8e8df4298592be0a43d0a81c8ca14c7ffc141a2d0f3a1cb8f230853350d1e6b7e0a6136ac088dc14c2c943d0a0885053b7a0a63ffe0a0d0f8f720a6164a092d0b1185ffc3ffa08030a01829b428fe15f7049787a142c6292091be28b4b471b216690b759b6bc2e56372373e4c6f6c39761c5509fa61f263ed20adf5de4c5ffd97928ac904cfa8f24113dcbc99d66a07242abdf3c98e9287aa43b8a3387057478f2661c65d98d1e4e07243e3dc3c98a0082c94125a16230442858c456522d2d10a88e36540126daf7384b1c242dd61eeb0b95822ac2f360a5b1766821ac2c721df933de851742986144104768798c2ca21f1560e4c278c583981c9e164826d455821fbb0a3d829edce22172b0e55826ac2b561fab0ab585bac1436083b0f9d85fac3d56dac98488aca2459da1c510b2885b8315931d250fff8524c3eba0a0d7e049ece458e1c2c99eb68c425ed12ce894050a06258292b0c97a64852d5ac91f4c98e92a39243d4a17777b24b19243f1e0b8f0a6b85e1c2b4e13f71dc68b1c4136a304d05309559361931d990592a1d24296a1d4f2ab295f147f4e73370b7e829843c221efd0442851f43dc208bd0be78283c2eee3121133a888830e931c710e9282c9414468e490f5285ddd5a921f850e2785fdc136a3fa7663886f24aaca16fd04428298428fa09cf7a24824635a930b2504da8fe9d98e255650f7e95f142dfa08850530822f43c22147d15a687b8416beb14946c48761d22921bf6d8a4c7e1c289e914996388c4846fd61432e0a4c7494136a782f1fd3930bc60c24579043b85b6428ed8e49ed24ad923ec93c6490a476d926136ad649bc178fe9c985e30610ac771926136a782f1fd3930bc60c1da498eccb96242eee0b250f168288d689209b51fd3b31c43dfa16fd0442822f428faa0490e9e8543c119e1c2f147a8e8f5e893267514276d12638e21d2505928288c3ffe1d8d05c6826fc292609b51fd3b31c4385a57c50b7e822143f161e110a3ea8624105da0498592826d47f4ecc712ab287bf4af8a16fd044282984117a1e110a3e8e534569a1ee10507a36243a4a0a230fff8735cb83e144f0a49877143d5231210e39829cc2ce61d930bc98214c39e609730415823cc87fe1c3905a28f3342ef18d89911087ecc3b261c73189085f3bcb131d25059287ffc2ade16770a49826d47f4ecc711bcc95f142dfa08850e798784428fa09cf50c4c764c3dc23b58c0c4c74953d121c770482877db3d131d250e82858143d9dce89859287d944c89f68984da9aabb6d131dad0e518dbd42825e689c18887efb4d131d2505118fcdc54ee1c4b0b2586f143b2608530b15850ac8c461ca2d944c500414e2092d0518850c4288217f10a8a8594416c21dc1045487874103a2b150b3a7d226b66e673773847522614e20b250b11871943cca0a250e129e8dc3cc617f10ea693af3511316eb04f585cac39561fbb0e03873ec558233011e6070226164a14c9214ba3c237e130b250a64826d4852e8f094584820fb1e13370d51888ab0453b1d70984daa4c232e138311059379c26164a14c9235e71c26164a14c93d5eb408439ca16eb0b6282b142e565636c584caca4608a2ac125578b8e326130b2539f48532464b6990915957f42617261f93052985e4c10a616530f65850ac3c9659b70e217542628020a7105928532428e209110e60874248689d909c188859fb3213e71115607a426136a149ed484c2c942c461e630f128ae1c8c9e1d9b0b95822ac2dd61beb6e887f8263c5a1eb305b98592c3b5a142938c7875e415d1f6098b2584f2c7e6e09c2cb04c2c3442a1e6098e258792c3b26165305298f914eed1da098b25b71c3341314cb0ae599b0b54131e030b01878b414461f8305c18a76b2413163109fc88b3410e1c2098bffbbfc4133dfc098fff8e04d3011dc098e92878b414461fff2cdb8210c2f061dad0e51829342a8a498ed204c78b55fe20a22c204fa0255c22b8098bffbb1c4384d9809e40487c7bd0130a870a53ab843901314c748046202614461fff0ae58c00c279590098a73ab843c0135fb7237268026161a38d96e8860026164a0a8504428253cbb321bcef7f8e0c44173daff1842185e0caf6d8ff1853882c942c4608c56610873943c720a25358e87094dbfdbbf18b2ab2fc43abe155f0a86b31c397e31fff547885934149ad3f18e9287ffdc9e214e70aaf85734106aa5f10ec9bd7c43db2f2711a6b8563b1be31c8d36577d7c7d5e21f970e469b2bd03e20a0ed2f8c71c43c5a0a23041984fcc3e161c8b0fe585dc42b6a1ca3699082e0c4bd62811047a872743ba21d94c0f8c78b4125a0a230fd98532c2b962221336187e0c17061ca30a158214c2c961dad0a768f45c7f4e304504768ec9c2df9eaf18e38bd3c43b261dd321db852847c8a0b930fc98514c2f2608530e2986fcc15161c330a4585dc42b6a16d15ff07d3c62b261c4b1f228fcdc8fade4f19b018fcdc29ce84f19871965947c061dc30fc5881c4bf6da8f1d938b23c63c5a14e70aafa5dc410a6164b09e591b947e6e1dc30fc197edc3b5a1fcb0e1587bb42bda1d930e298242c3c16608ecbb8c71c43a4a0b2505118588c3ffe1c330a9982ecc28e616f30b058742c2f16144b0a15824ac27aa142d0e5187d34299a09630bb885d143c123fe90548ad9c43f2e1e910b488753d42e20a0f73888231469ae158f0f6c90ffc28ca17cf0ae29f2e43cc63cc11205829f411864d8ed0b8c74943c3209d91ba685af4283215350ecc96c5c282a3e451d8a87bcb6ce308010f9887234d95e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15cb0b25b9363a9b3227d1871b9366e872a4d98ee197edc278584d98a00829c43f76147b053d85cac395609ab0b758216c2fd61eab0ed8820c4386217f10a20874a45025bf598e92ad4655c219f59856f8757c10021c71051187ffdbf32e9997fcc9bafc3e3eba59113e8c38cd8ce3e03042987e2c109615f3044585a2c16961d930bc9856d41416150b0f15b95643b8615c3682cb91649fee16710b268788c2ac613d513748d89bcab31e2d051185ffc3ffe0b830fc197edc39461dad09e182934c80a90590e7685bb42cba291d0b22874d414c2ae590f7b87ddc10ee455746f86b9662ffe96590def82c3c399e1c8d48cc659668aae0b250a6490b6488365eb339b96e9663a4a1e2d0fff855243d4a2c710419850cc38660a330ec985e4c10a61c530f798242c3a9615cb0b1582a2c1116164b0f05856d5c8b2d4598fc1a41643b59e4598400878b4144617ff0ee18570da0b21cdd0f8e85dd427aa3a2937f48558c6345d059a8c7878b320b30a2305c197edc394614bd74887fe67fd322c7160cc77e66296ab7991638bfa64dd7e17ff5acc8537b6f3317ff0a6f87ffde7320a4d0b26850d45362b5997e04a36645582155f69f887234955df3998592820e4164ab5990fb4ac9c5f8128d9915608557c391a57c52557b23c429923366c6ccc557c391a2b28dacce566533321776caccc7c7c2eee155f62ccc7234608a2b2915539645c51cd99998e1e87c7bd3331fcb05158764c2ca61f8b0b198b1c47c0591998f1487944a0ae1fe8e0ccd68047e6e84f0ff4cc70cc2c6608530b298592c8dcada09051597edbed331575056fbb263ad331fff0e5aad263cd331631043869a6610661c330b198764c10a616530ae58592c14567439454cc4f0d48121dc2d94cc74943ffe15f77e0482a84134209490aa48f903793317ff0def82c35fe31ec99ff8c82c342abdcc9984968e424c67e1fe8da4ce926458e26197113e9d0e349331e2d0419870cc3b2608530bf987e4c2c96377d3a1c9c48b11330b250bff820e4133dd0998f8694a5b213317d90592782663e3ea0998f86bfc6381331c332ccc95d9bfe3323cd2d2e82c9429927abd20f7baaa54552d518fb8cf1e841101b719913685944f2ad9719846fb5463ce331d25059287efcf032831104c9826d43b4a17a5163887a7c10661c330ec98214c15661f930b2584f7c5bcaa0091d9285bad99229c910b958533c3a1e179b69086d4662f4addd0ea8cc72bc39be0b5f0faf8200438e21d25059287ffc759a08397c148cc054ea2d0690a49aefa50fd2a7e905068557d40122d2d1c6c85bac3dd609eb0b95822ac39560a6b0a0d8546c1536179b05ad872ec3bf61d0704358206c133608bb0edd875ec39f6d3697574a06242c72dc19457485c043a220b110b88bcfa3b83308010e38829c43a4a0b250e8085e843f4208610fa38261c3f0e1f5d7e0487a942f4a80190ae58772c3b2617930e39821cd56421d874ab48511c4d82cda90bc3600663b8613c32ecc8560cdc46144749048764d879216a90559b522415d21bc90ec369fa6168e0b67457461fa6390e08a745746efa628021eb50488b2aa519521f615be0821c3e7d31d255614a80245a5a38d90fb385bac3dd609eb0b95822ac39560a6b0a8d82a6c2f360b5b0e5d877ec3a0e086b040d8266c11761dbb0ebd873eda6d216a70e8287d75f81214a50f52baba4174ed6e90fd3b0f25a91209a70de4872e42ae61d730ec985e4c3b961dc3371184f0badd35d990ae58772c3b2617930bb98712c3f961e2b6e0487de3d5d30b250496b05a42c458ae98e928588c3ffe155f5614a80245a5a38d90b7587bac13d6172b0455872ac14d6151b054d85e6c14b60b5b0e5d877ec3a0e086b04cd822ec3b761d7b0e7d87c7c141ad3697fb487414140a8189053b879454cd28ff119229c79bfed314ef57b4870dc2eeeef69fe0485e7b5ed308010e92878b42f4a2c710419870cc3b26085305598572c2c96cb69056485b242eae1f5d057472da6e8729dd172b49ece438edd3698a008588cfdb27ebd16e2b42443fd217e939deb9c24cf7a767b0bb4859442b82172960e4ae1a32ad3d48961e4795a6164a092d0b11879454cd208c547f8b9c24380616830541b56a4836e09c304768798cab7a15834b34705a63ca2a6690462a3fc5ce1216830541b56a4836e08ed0f31956f43e8696698e89828c481a5a66984968588ca63e0a190f1cb11a43cc6ec690476b91a43b3a159d5484a09a5ce12f4890fdc828c4ab798269853882c9438ca14c5192e89fa3d8d30b25049687ffc139a16830e3c851e4123a3a5cf234c24b570d208ece234c2c94398a0a830a3c6e1a62c462c150f31661a6fdb2b0690ff485fa4289e163142146c1a7f9522ad6e834efea43a2ec0697fa8a01a380d3a9814034c747c2f6edfa8dfd4f86a43a4ddfa98e92b3ea5db521da556d473ea78352092d0b11ab0a540122d2d54c085bac3dd61df70b95822ac73967ed93f5e8b715a1220a6b0a8d82d6c39761dfb0435875ec3fd217e939deb9c24ecf667bd27de7b6a78b52ada9c18885b7b9b53ff11738489fb42c4ae090ead4c2c9438ca6b1d054189fb38b531d250bd28b1c410661c330ec98214c15661e8b0fc98592d43529dd105cfb86a734a28f50d0d4e06a58353ff51041f606a6164a8c815004824342dd69c9129dfb32445e6e172b0f87857a43d9e179b09e4823143ca241b773846eaa615661f930b25b3243d553156b13149b6bb95530b2b1a8685cac146214310ab585badaa11a2a98e038c364756182a9a15b98d9bf9530b2b1a8685cac146214310b758c6c428e18ca98b7596f0413d5b4a98fff87da5de520a0d0faea62a42c1e1c0f39b4b22a4f03998a98e928791413b28a28e454c2c9558520a6504b2822154152cb2922bc682a63a4a8a29355887914a77e1bf72eec8564bde531d2505928503c113e171f0f22827643792ac2939b48299412ca08850de79e0742cbaf3c90f47b2ca7c6521e1104888e3a42fc21be16f1478ca62802156b0eb582dac2e56) (ReplayFast.packedGroup 6 0x1c0705b5873ece16e1e11048887bf42dfa3cc1183087b8414c208bd0a3e8525c392e17193d4b82963bb0b1d250fff87524f38651fee6c2c7ffc3fea0a0d0f06be613ab0b0b257ebc82a142abe1d5f056fa0723f30b0b2504968588c2ffed0850ab6875b4167a173d0f9e8718c14c614270a0b876fc2f5a1e57051f87a7c27befd7905b285d943eca09650f4282a152d0b09b5057e823ec29f61cfb0b7d85cac11561cab04d582cac27d61dab04358586c1176753704f5870ec3ed6dac8c142c78b41446f8857b047721628020b810bc08549c290e36b90b63ad7e4be3dd4858592a39e43d0a0a85047bbd0a43eedf8858f018580d6d11d8859676a62163dd609eb5444822ac3956086b05b59e1bba10b0a37504264216a0ae1c511eb46821639deff04e042db13c6a3a1efcff82c2c942ffedb050a3f8289c142e1c6f0a5f858fc12aefd790ffc82d942eca1e85054287bdd77921cceed82d179c5362140105388588db40a178d0fc682134378e1be70f5f82e8c153e15df0e1fb64142dba2ac10fdd821ec14f6172b0455826ac3e760abb09fd87aac60f214410fca8efabb20b0b254b0285d943eca09b5261785004125a3fa7116c87bf42dfa083b0a1d85cac11560b2b0e5d822ec60f25b6d0a20823b43f2a0b9d04fa65816164ad8210a64826d5fef2afc13fb388b63b40b0b2551fc87a15840ab2050bb3a48142dcdb205f10287c7d240b1c3d5e02788163d5e16c7473c708162b5e36b904f3a39e3780b14010538824b5aff208910e488545d064216eb0f75857ac2e5608ab0b55872ec3f76300d0a4d828ec45b209150e6a8fd642fd1f005849687fa42fd20b2919e678016164adff90a728a39c65ce3ef5188c77fe64b4a22d9041d828ec2e5616ab0595857ad5f81d7f9859285324136aabf97ebc8969412de22d92be2820ec783a3722d5fcc549ce8aa156b05b585cac39561fbb0e1d88b6347f314010538be7e563f214610e308549c2e8e36b90b63826d41422b5f98ab582dac2e561cab0fdd870ec558222d8fcfcc500414e21f1104488545c2ece09e70b73bfde459d9b1f9856f82c95bdf208af0a4f8227dfaf217650542a8f23bdf30aaf47bc67be628021fff04e6a8be427ba2ac10fdd821ec14f6172b0455826ac2ad615bb0ecd8596c157617bb09fd87aac1222174d1c76851042a2a1cc1174e68be628020b25049687ffc139a4c2f3cb295f147f4e22d90f08820ec28761be10b95822ac165608bb0edd875eda0421441389a85d343eca15150e6087bf412ea141d043e643e6164a0885734c683e6164a0a850f28851c3fef316eb0af585cac2d561fbb051d8ab04ab1d8f798592bf5e43ff217650542aede3cef34b8d053969de63a4a1e450de4a9a25e791bb798eafa07243eee87c905a76ade7ce222ac14f9062de628021fbb053d85cac1356171b0f5585fa4fd7e1fe8febcc7cc411be8e78eebcc70f4164a14c904da90a039af31d250e82bfe63eaf31fff0e5ab5a65d332c5793ce1a45e38af31d250f528769458e208330e198764c10a615cb0b158592dbf7274390ee1645e63a4a6c671f01889f461c6d4d9042987e2c1096743905528281538f18e798e9285ffc3ffed6d90ed282a943a0a09050502a7ae42caa1cb50506b5a6444fa79c318719bafce872afb90a3fa7ee5d3326c671f018214c3f16084b4e3cc574c1116168b0ec985e4c1416150b0f1584f55bf721ec30ada8200438e21e2d503c85f0437a21689044085dd4148209410b4a878d43dda1dacd03cc200411ea14f51d1482085ee31dfb9ea2c878b33f7317ff5e4c858fb5f73177771dca2ee59771f7b98f28a9ee4fdb2e3390586b08e34f730a7105928588c3f76147b426c85cac39560a8310d172ee7d9321d5ec5dcc2c94127e1fdf0a6482c359051e3b98aba9b19c68060853044585a2c15be1d4f059287ffc139a14c90be7b8ce4fdb21fbb053d93ebc2e5609ab0b7585aec3d561e8d0f28856d43b6208010a00878b429a21c310a2087104110208210eaa853d42fca2b46cf5cf30e42aea3acd375f85ddc28020b2504968588da17217fd0a0187eb414da16a30ad18767c125e16cf0e1e85324136a2f23625c85c6c3e36089b0a4d85cac11561cab0b5582cac27d6145b0ebd82dac2bd6c0110f08824443aca24a117eb712e6887239090ff482cac3e5614690f1485cac1156736d0fbd825f439f9d0b9853882c942c461fff04e6a04e4129e1bcf719c9fb643f76147b053d85cac395609ab0b758536c2d7617eb0b0387aac74a254af198087a343ca21db1426c820c4150617f10f31853144205e3398a00829c4164a1fff04e68b28d99322dc50b8d87c6c1136149b0b95822ac395616ab059584fac2f361c070a2d82b6c137670b71d28952bc3d1a1e510ed8820c4386217f10a20853143a5261b6c09cc2c94387ae6390a2785324136a2f23214b89d8c51ce2dc5451c9525b2c731c8d235f798e62f9ea6399651b32645b8a171b044d85cac395613eb0e7d8e945147309b510b17c8e6280217e90ff4ab0e42cd21d291400708e69f5eac390b8d8526c2e5616ab0af5a2c435873733f0496730e62ffea8390a3f858fc133e1ef70e67858bc2c621f0d11e6969746a1a42b7484c98d9b50730b255fec824fc3b3e15f70497858c4387a1f0d0fec88f346a1a4438dfecdbafd5bb2d7d90a4f8253da132089f2d2e88eb4e8add7d98e1eacf642e9e1fcf1651b32645b8a171b044d85cac395613eb0e7d8e945d2122162d9ecc7c34479a5a5d1d6585fa530d23a510bf5872ac29562ad71e6b8513b5bb308f7504c875db1bb31fff0ffa85034164a17ff78ec851fc127e1d9f0afb824bc2d9e1fdf11e687f64387a2d2d1e347c767d0526ebf6f6ca8765fe3208f6d0ecc70f4ef2eff190ba79d15c3dbdded98bff858fc37be1ef70e6788f34b4ba2d2d415475b662ffe1fff7b4ca8b643fea0a0d0a0687b7c2c7e093f0a4f82c95d21214c9041c8aca4608a429715608b8e345b31fff4fac872d43abee9996a6c8b1c5d9b308330e198764c10a6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c3b0b95822ac39561c07045d873ec6602c084c68ae6494136aa2a54f32828dda82a94156c8a8557b0a2b0b050fcb7e45640e6262913447645615be175f0bbb8739dd42a14010fdd821ec28f60a7b0b95822ac395609ab0ab5820ec11f617db0bf587aadac2a15af0fca854347861d6158a00824b5942a20730b7e930bc3c22179d0a86a68563a420a54f50ac2abd582aca158a0082c943cca1d650fb285394660242d91b598581c6b961e110e5582b043a4234a8d60ac757c2a1a782f1fd38f304bc2dd4158e1e85ddb282b175f0e73b979415be17770557bdf9428020b250fdd829ec75cee7110b95826ac2eca1f650e42855ac1436171b041d823ec3d561efd0f08824443daa16c126f37df974fca172b041d857542a1a1d5ed3f2c2cac27d6151b0e03881cc6602abe5188c8757b57cb0b250e4287c15ebca8de50a1d870ec2c7608ab0e55826ac2c360b6b0e7d8726cde5e1e1126f387bf31bcb33e90eaf7d796280214810a8aa1b943da9e5e5856f85ddd4aca172b059584fac2a361fbb0e0385004164a092d4fb285d943eca1f050e4282abd25ca1481437287b543a2a16c10ae0823b412220b6b0fb5872ac1356089b0b7d86fa43f3a16fcc372c5004125a1c3b0b1d872ac13560b6b0e7d8726c122230612ef385bf325cb14010a20b93943daa143b0e1d858ec11561cab04d58586c16d61cfb0e4d9bcbc3c224de7236c79396125ad0e504768725412d209db09ed822ac13561d6b0f8d8246cde5e0aa90df474396125a091d0e0e91b64ddb21cfb0f08872ac113661d8cfb2c2abc280220731980bad958eca1ed50b608570412225ab30ff471d963876163b0e55826ac39f61c9b1aa47ad96280214417eb287b543876163b0e55826ac16d61c9b0f08854847211fd658496b3594392a08ed04ed8b954e52dcd658a00824b4383a091d376c9d7642a421e10d2b2c5004125a156b0b8d820ec11f61ed578b287fa42b82091d5f327c59628020b25049685d943eca09110f7e85b04383abe658f6d820edb5419e658e9287da43a0a0a370e7382b7c2ebe85a50aaf82abc164a1d5f0a86a299429ca17651039b31c42fd622c51560629963f2e92650ea7a31942abd9265a4db8f9142b261f9305298764c10a616530ae5850ac3c963f377fe263196164a8fa52be29e5947f4e782f3cf382984b3ce3301041d850ed77e21efd0b95822ac12ca17050bcd821ac2c36145b045d875ec9dce1e393b6185454122a14a90b708554414f18fa58b2e8ab042dba44b70fdd821ec28f6e7116ad285cac11561cab0507b982429b6157b047d8746c2cb60abb0fbd82c1c2fd6160726cf85f3cc8b238471f228564c3f261d9304298572c28568a98ead2c74943db209d90507aade42b1d85a58e9282c943ffe1e490ea48b1c4132e14570e19858cd813208530b298215c152e164b2372b68241456150d520485a5c2e0ab6a51980992dcf05db6a5ea388ab042dba1fbb043d851edce22172b0455872ac29b6157b047d8746c2cb60abb0fbd82c1c2fd6160726cf68a96164a1f310a64b74943ff21f65053287a14150a0885051ba2c9415be1d5f0f8685d7da14a90a51638870cc2c6608530b298592c8dcada09051595d9d4812144ee852c79dda90990a5eac2829c43a4a16230e228291429e216f104d185e8c149e15cf0f57bfde53df21c8f0f6c87aa54ef243e50ffbbac942cba3f3773bca5283d64b64593d3c87ce415d18b258a00829c43e22089104f8857c42a2e1c8104788279c3e1ad884ee92c500414e2c5250fc087c44112209f10af88545c390208f14c42876c38a4b175f051b82abdfaf1b9258fb4870f5f1619925851bb2493d24b0b0d6e886a496161aa0f8e492c2c942c46de2504318518c2a2e1d9f6b4caca65284a1d575f12c7a15faf1de25853887494164a16230fffad0942f1a084d0df382a7c387e1cb55412a509439ee0a570a6487a15944a0a05591272897244a2c71534cac896285eb8250aef6489644fa30e30aef9d0e4161a13c37b628700c285ee3c90fa78794541f23a85053a6d097884a1f1f4a12c7ffc396add856b4c71097bf8a14b50557b6093704b0b0d7b62760963f2e88250e73bf5e3504b1d250e82afd63104b0b250ffc87a14110a1f1f5fac829ddfb8aa69916387ff163b8659b709e177f172d8ab5c57e0487e5dfb8afe450a00829c4125afdc57ebc87c4411221c910e40823c43d4e71390b7587bac13d6172b0455872ac2dce09db1b0c873ec292a1c1d236c7f716164a1fff0ffc87a14150ab8290ebb871dc396a9428dae2c29c43a4a0b250b1187ffc108a1c450b33822bc132e15af0e5aab8442992227d1871879dce8721eaf0f4282c35ed8a15cf0502a50a427860a4f0e018794541f230db0a3c7db1721f22e953f6c8b7132d8b0a710e928588c3ffe1e490a5287a943b4a17a51638820cc28661c330ec985e4c10a61fb30ae5872cc14e61f930b25ac314288a1c450b33822bc132e15af0e5aafd654d3274395c14879dc2b9e7b390ee1858c4149e15830efc87abcf2ce0b0d174a9fb63618b0801059287ffc3e3e1cb56b4cafd654d3274394f229ece427861c0340a287c9c112e1697054b8215c2e0ab7853f6c87b7437ba1fbb0a3d829ec2e561cab04d587eac2ad6171b042d855ec11f617eb0b0387aac3c220911198087b8414c2524f0a4ba651438821d510e94822042cf21de90fe08731428d22247258f8725b328b14010a2085b8427821be1140995c5c392e13c9052c85c6428fa78aec0a2ee0a5fc8bfd7904f382c342dcd9e458a00829c43ffe1cb55faca9a64e8727b390ee184f0c2b061c036122ae0a5faf208910a48872443d021ea704f3a0c8410ce16eb490485cac3cd2e7c8e122c5004164a1fff04e687c9c112e1697054b8215c2e0ab7853f6c86f743f76147b053d85cac395609ab0fd5855ac10b61edb0f9d856ec2fd61eab0f0882444a49eef850b60875443a520b6104ba859e4398a174cf7c2c29c42dc214950f848742412e9b785f91c8eb9c2e36089b0b95872ac1656) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f37055b82edc13021fb70feb87c5cd83e0ad70f6b85a34107a749edc7aceb34164aff756c84b9a2584128311474a82d5c163e0b170adf875bdae1261bec07ac5ffd6da9ff758eeb87cdc156e0bb70fdb87f5c3e2e1f57360f850f42d1a1fd967d879dd63a4a16c30e8282414140a1c37059285ffd92eaad757fda827f4124e09170edb879bc123e16bf0ddf821fc13ee159f0bef8555d52ea0aced6bac2c942ffe0ae50aa38559c37ae0b2f0ef787fbc383e1e1f05b78565c12ee164f0577aa5d63fb28074e4bac2c942ffe1d850b238299c2bae1d2f0ed785ebc28de166f0b3b8713c139e1f2f0f4b87f6540e98e758e92859552cea1d05553a659d62ffeba756fea86f5c383e83110e8f6e9d62ffe1cc90b5ba0c442f6daa758e9282c942ffe16c304828281528eadfd50e6485a1c394e09d709eb82cdc296e16b70adb85c5c2eae16370e6ba41d42dad9475859285ffc15ca15470ab386f5c165e1def0ff78707c3c3e15970577825dc3b9e164f483ac7f646212f7b8d03ac70f54c71c075ed6aa01d6387a9638ffdac50043a4a0b25049685ffdbfaa95b504e485724150e1e870a5382a9c3bae1f370f5b87f5d106a30e3113e9e70c8b6eaa951f0187d5c3f161fd90e1e8764c10661e375eda82c155069bdb5859287c5c3d0a6f670e4685c6c2e5613eb1d28826d5f16195b58bffafad4384e0a270e0b8285c38de0a1f0a5fa20d461c6227d3ce1916dd552a3e03714a87bdc3f168a950ec9bb4d412adbeb58e6387494164a092d0b11ac0d43ed21fd90a73a4ad416da08630a318789c2a2e30e3113e9e70c8b6eaa951f01a2a543f161d570ec982c15da6992b58a00829c43a4a0b256d9a821043e2208910af885c1c282e1e81057885d9c61c6227d3ce1916dd552a3e030e1e87e2c3b2608336f9a87fe4160a0905050287c9c2f4e0867289c85bac2bd6172b0b5587eec2936cc98ef9ac2c95506a16e70f938723459da212d04da853242dd609eb0ecc85cac39560a6b05b589ee3b66b092d0b11ab4d42ada1c63053187f1d152ae0951871889f4f38645b7554a8f80c3cae1f8b0ec9bb4d61066a834d69ac5004125aec350af287794128e172f0df785a0410da176f1871889f4f38645b7554a8f80c387a1f8b0ec9820cc164a16ef651aaa0d43b2e1e850e4682754136a14c9041d850ec38760a3b0b1d85cac11561cab0b55826ac380e161b0af58726c6602a0f90ff48fd041551ca358e9282c14120a1d970f278723413aa083b051d85cac2d5613eb0af58e94541f1ec358baf82abde86a14c768aa7d0d63a4a88091b01b20d50a2a14c73ce1916dc7c061f8b0ec9820cc3f2ea835a0c790f5b906b14c7454a620d79af2aa94f81aff0243aedb0358a63a80d429cecd790bbb680d629ced154e01ac210dfc11803585928532541f281c8efeac5954298e1d257b6ab875523aa1d050fae872bc10021d250f168288c3ffef1d50afe86ff42e4616170596852b46c96269b0ae58772c27961bcb0be58764c2f2608530e298594c2b260ad30459875cc2896140b0fe994efc2c5a384b0a6a823542c9a1fe50440876442c425ac10f7485a9413b22cf6f8eae60242bce8d55177b64757ddaa81d4f0eac575c2e6e1db77404607562ffe087f0e0b851bc117e8408f76aea55512aa83110ab7bf023edabfad56b4a6db562bae146f4188855bbcdab14010bff82e052e120a26fd6ac5b0c29ceb2d4ed6ac2c95ef72e3390a72859942aca2b7d3f6c6cb5785aa15d70b9b876dd89aaaa94e16ac5ffde9aa087f05138285c28de1c6f050f822fc297ec294fa6ae135439be0b5f0e57b1353c9ab16650ab28adf389ab94257abc6135639be88d4fc6aefd545a5a23cd0bf487fa4e8aed09123b362356125a16234faa855b438c60a630a138505c2f5e0b3f644a6fd56161ad4553f5e67d56dd7ecf550e77add539eab15270b3782afd3129b755d5aaaaa542b1a13c709f382ebc287e7eff0a7b87cc5e2aa0b0d04ef6ad5638e20b710ec28591c14ce1daf0b3b826bddaaa1e9728919019bfaab5da5784885c6c5dea55fef6aac7cc5e2aa0b0d0b57635563f161d930ac98712ca77e3702f2aac7ffd552a140d66bcbf024296ae71115609aabc2abda955c188826fb92ab149356d46255706220a7ef8aac2c943d0aff18e8aac74943ffe1493554a685563a4a1fff0f98bfc643fea1f0d05cfbf024396a1da55fac63956164a17ff774aac9543bae1f37055b87adc176e15370fdb9b07c3eae1f170a1e87f64ff3e088d67d86c9562ffecc550a3f8289c38de0a1f0a5f876fc38fe163f04ab9fe7c111aff18e62afd65528aaada8fa2ad0df4107ed45595949fb6328ab0a7105928588c3c926ebf402a82114288a1e470b97821bc12de1d6f04cb856bc3cee7f9f04c9850f4111a68fec02ac2c951f2a141f0a8f82c7c13de7f9f04c9a36531f2b0b250496bae5412da1427051f8795c2dee1fbf0f4282234481a41ef738c7ae562dbe0b253fcf8264d272a15f746ca823db272b092d0b11850f59b2a17fd0ffe8549c127e1d570fe1822344819cd958eafa365766a2ff50facac29c4164a16230fc6821342cc61bc70df787cfc3d7e1cf10f7887a8c174615bf0e1f8295c39ee09854188850f41326088d0fec87924f63efc116be08577bdd2b1d250fffb3a563a92d694c74ac2c9506221fd90efb75a56146eada91d6679a57e00a171b044d85cac39560b2b0e03873ece16e3060d54ac5b0d9b0ad294c54aef8941649f2958b038c544e16dd2958e63a62547599e2958ffcbf5e4956dc295859285ffc3ffe099f0e5aaa095284a1ef75f128255b192b1401041d870ec2c76172b0e55826ac165613eb05b58726c40e62562cc4ac2c94107208df7f8a72256164a1e9f7e04a50942deebe250f2b782563a4a1ff90582bf5e43cadff158e77a34537e2b0b250586b5c542cba74391f9b85dbc2aee1e85155675c563b8613c3758a8560d48121f3b09e785cac2c621cbb09fa7ac563b8613c32cdb8700c3c9e1e510b3a74c562caa1ed50a86820ec2876) (ReplayFast.packedGroup 6 0xfaad1d6661ab6adfe918cfd56e6ab4146eada8ed56c723599599aad8b61870dd8959aaad8e1eb28d3955b1ce11e35824b43f7ac2ad057e82c54133a2a52e156c73841222156b0eb585cac11561e3b0a9da4433995b0b250542a83e49f5eb5f518229e893c95b085f5256ffde50069c4adf216873bc146e98ad0f5abe0b3315bd0ad6456afcb4a2f1c8ad8fff85f55ff6a1cb5781a742b7815a17d55c46ac4b42eedc0addf96857dd421a0b76df96c74943a0ab12d7496a3cb415bea10cc796c2b7c2ffece4d4c2685975e65a8b4d459682ad41616170b0ec98214c38961fcb7004b6823165b53bf237f7ccb6164ac52d237f94efc2b261f9305298764c10a616530ae5850ac3c961dc309e1966dc2abe1f970ea78757c29928ca95492714b62ffe0b970a4f82ad5249a2d1d0b857a4b6146e0adf6726a8434adfe1f1ed896c2c95fc5a14c90fcb85e7da2aa812dff4ca28b3fc5b1d25059287ffc2f3e0a37056fb4555ff6a1cb57f4ca28b43f2eb79972aa82214150a0a0f0be78753c13b21e450de4a9a2562518a2dc1168fcdc38961e4b0ec98594c3ba60a5346d8608b7169a3e4523db6f0b6391a16d50a1d870ec147608ab0e5585aac10d60b6b0af5a8cc3c85b1f694da6be0b439ded82cfc16c52d5ff6a390eec16c50042f3e155f051b82b7d711a8d15454abfed42aeac4d50fcb8904d3332b74d1d73a3255faaa0a0f69e6b8f3411f614fb0e7d85bec2e5608ab0e55826ac16561bdb0b0d8226c3ed62c370ff4824443c220ac14fa682aa3a79b0b250a72be453c79b1401053887494164a092d0b11a8b343a9eb70d34d9ba1342b1e28e713449ab642dfa16d9415485cac28fa1f1b044d82d6c37b61c070455872ac28b61d7b05b582b6ced8609110f0887b853e9a08ed7234874742f3a0a7d04b187b8c3daa1ce5112685714289214410b708549427821ff10f3c9bfa5159a0b8312f58764d34118acd85118728c105617930e5987ea5fa99a2cd8e9287915199ad88d198085f3d4f1a14430ac79a43cc5718ccd8e9282c942c462689356c85bf42e563c9d0ded8701c2b1e16d97ba687c6c113608ab0e55875ec16d60adb0f08a7d35c8d209630f7199fdc39ca15c52a8a67d362802092d05d682455342a1ed4fba6c9c241259b74d8592872143e0a1d4f0be78510cd21e47b71c499eea4f9ad9b4d851b873bd9699ab4d8e1eb4c53969b0adf418662d362b261f9305298764c10a616530ae5850ac3c96a4d8fea6c5ffc14e608cb2a6067537509ac50cf6a6c2c94161a1e854842877a3ea9b1c710e92878b414461fff0ac982e4c3f260a530ec985e4c10a616530e7987e2c299615cb05c5850ac3c963f372b7c84f0c3b861dad2fdb966dc3b066bd10a816b936a77e6ab0e726e8935489a1d250592824b5421a1f1f0bbba7435631af2b129df9aac43f2e09d90f6c926c597720a0f0ac7825959219924d8f98a0025c131a24d8e778500414e2d44d0a30871843be213f10f83a16343d6a7455262c8f8dba89b1ce7055785d7df099a44d8fb4bc633889b16b5173697d9bf09b0b5f0a77a8c35309bbd0d05927a137e52a3300d426c500414e20b250fff82734387a7ed90fdd851ec14f6172b0e55826ac2dd6171b0a6d85aec2fd616070f558e944a95e33017bdcb6e334f1b16076a46872ac28f67ed8ddc6cd24c3f65db8d8f46858c4ff520a510a28851042fe216690e12877a42b721ce4d1c6c7494120a238cc1c6c7ffc3c1a140d1d268e6742caea7f4d6c6c7ffc141a140d05b78727c168e1f2f0b4f85f5da2aa171ec2c6c2e842d0e16470aa384f1c104e898d0463726363fb2830cc4c6e2835ff69f18d8bafb8633631b1d250582a46362caadd0cf0c6c53bdd91a1ff50fafb3a35dd1aada90b619330bdd1b0b250f42ba4339d1b1fff0e1ea1a3574ea16c30a068c534126e9f0d0b1b61a363a4a1fff56d485b0c29261e0d0a06ba0a48bce0b250f429de5db91afc8d473c87e7d3e1a085efe46c78fdf1aa17deee46c5ad4955ec070f646c74943ffed70d0e6fb25557e1aada8ea46c701c2c0e172b0e5585c6c2956147b68486e2363ff2ee0cec46c5004125a3301650a90b64380e35cb162087b542e56091d05608286c2e36f23905546fc362d861c37578667c36164a1e8540866bc363ebef70d0beaafad3ee1b830d0bcf6dc3716f2e694eb86c74943c5a0a230fff85955061a8b0d0ad682c8d12aa165f0b618524d65a98b0d8e9287ffc3ebec95556d485b0d461b1c377fda85e7b061b0b253963af436f12e441cee86f2c453a1b15930fc98294c3b2608530b2987e2c2b96142b0f259d0e57219c50d9651b01d4161a7456dc86eb1c42785d90d8ee1aa8242785e90df414a0c45e8a9c90d8fde8738462e676590b3e98f5b221b1fbd0e708b5ab421b5c97225bb44a3021b1c3d10b68aca5c00a23cd5b8c7b8363a4a8e0d0582b5a531c1ba5f50ffa828dc2ffef20d560687614148e1c6704eb82cbc175e1c6f0f37a283506221d6ec506e70343ffdf20d8bff87ffc17421f070b438591c2a8e13c705138249d2e129c0d8b61850359b09ac0d9d66874943ffe9bf50b6187414120a0a050a06828355aeaa7f55ffaaa0342b1a13ef47fa6a037c01a8ff50ee38779c166e1daf0b5fb4553c01b094704b384f5c3a5e091f68aa6ffd62a2217070e538299c27ce091768aa63fd71bb21fc70ff3852dc2f5e0b3f5f7a69fd65c9a314d18ce93cdc3d2e155768aa66fd6164a1fff54aaae9d501eab8096c84b9a2512aa83110e8b82d5c3a3e0b1f058b856fd9bea080d041ca37d39bebf5f5472a637d77e120b9efafae85542a7db5f585929cc7c558244b7726a697d629ce0b5f0fffaabd4396a8ef50b618731c146e0aaf0baf872bc386ee1f56f7a87e5bc3eb092d0ab687f1c282e1fef5f7ac6efdc129def58e738737c39de14ef0a63a39e31deb3acd56d482c943bae1f37055b82edc3f6e1fd70f8b9b07c2d1a083d041cb3ec355eb14010e92824b51ceae775736aae3d42c0a14051d66ab6a4139215c90ee482a9c3bae))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4faf5154a3245d552b9dcc1eec7494164a1fff56f68524d1eba16f70f42a67743d3e0a0d766c828fc161aa5ddc648a5825d5525a5d5ceed07bc479a9718cceee3d75baf1e9dd856fab7b525bac9ed1f9bbcb74146e1d25059287ffd5bda16c30a49a3d75a33a8899436e87fd4281aad8d09e68527d8dba08851f35b9074379dc6ddc7aeab0a30dbb1d250fffab7b429268f5d7f4ca0024a52eff190a4f7cb771eba1f177f4e82e5b25bb6ebf0fcb850043a4a0b25049687ffd5bda14937c6e827242b921f5776a687a142a6e140d766c87f5c391a09b55c927e3771ebaac1d57ae874943ffeaded0b618524d1ebaad8d606e82ddc3aeef5796212703763a4a1fff56f685b0c29268f5d454abdc335ebb17d54cd6a3d7628021d250592824b42ffe1fff56f68524c15ca15e50ef284f943eda09470ea38259c3ace13d70e9785cbc27de1bef040f8507c143e091f0a8f85a0410da16ef68ae875243b4abc910ecb820cc38661633041c8764c10a616530ae58592c1456b15d0bb782835d9b2bf1504f76c576391aef9ce8aec2c9410721d250fffab7b429269e5d0bb782835e3599e5d8e9287ffd5bda1493732ea59743b2e1e0d4b5665976391afa5cf32ec74955bda1d055556855dbf4bb1d25059287ffd5bda149304da85325cd5a16d50a06820ec28761c3b051d827bc2e5608ab0e5585aada62aab4d09f58586c13360b6b0af5859742aee1e11507cba49521f21e4f0e5482594279ef05d18b9b417413b2080ef82eeb7b5c01a08eee82ec29c43a4a31731c748203c2fe21bc90f2285f85e792168ef7cec7494164a1e490a5287a943b4a17a55e48820cc28661c330b19826d43b26179304298594c2daa0ab30ae587dcc3a56164b0515820ec38760a3b0b95872ac2d5613eb0e03857ac6602a0f90f27b16742aee1c3d0f428fd05a35abc2ce2cec74943ffeaded0a49b02647e6e140d09e6827bd21f2e41d09e76c676395ed19d8f16bfa743d5a17c70bf38a6c55839fe9df74e8531c29ce29b1660e7ba76164a1c870453820e50239f69d8f98872345362e69ccb4eff5e416ede69d8f16aea743d5a17c70bf3ab073753b1d250fffa8c743c9209490aa4852943d4a1da50bd282d7c298e08010e38878b5893a0ac90f648229c2c02177104da820cd995a1d930e6b8734c2ae61d910e5c7127610021c710592ab0742e021d11058885c442c2e09b5508690a5d995a1f6705d3a7c742d4e1c3d0f429de5dfaaa5abecf8ec7da59e3aa4ad0f7373c763ffeaded0a06bac747f4e7965355787bf414c209a7045ea88744442bb8d1f9b7ac763a4a0b250fffab7b42926165d710eb5ba4110a1fa6d18ec2d7c29ce08010e9287ffd5bda1493488e87da50a3acc1d0f80826dc136ae6ad508685035495a0936c28ec20043a4a1fff56f68524c3a02162704dab9ab5421a140d525687b1b223b811d04c3870f4136aceacc08ec70dd9839fe1d8e9282c943ffeaded0b618524d543a089f05a38527d5b1a88990f5a85324852e441d56148f9ad6952aded0b61b2ab3543b09b5690e8a6c5183aa10d0fa374876164ae9ad0fcf7887656522ac0d10ec74943ffeaded0a49b643437921dcb13aea8e33583b1f5f660ec53bd183b0b5f7a0ec737d683ba41d0b5a82abd4219e41de01aa0a13483b09b55ff6aa0743a4a1fff56f68524c155e96acd40ec74943ffeaded0b618524c3fea140d4506a0e34295e085f4f86b92b37fdb1d250fffab7b42d8614930f24875243b4a2c716df687fd4281a8a0d41c6852bc10beccad7a1476fb63a4a1fff56f68524d47dafe99604caaa542f2e14af6d568553b47db1f970bbb870f4155eceacdef6c74943ffeaded0a49a7ab35bdb1d250fffb3a542ffea9ed05d085c1c150e0a470ee387f1c384e1e2705638221ded221d26d4f6ec7b47599c9ed8fffb3d442f9afc6cd8f6fd1b42caa16df05928264c2ebe0a370e9282c94125a16230fffa0c443c9209490aa4876942f4af2ed547682db42ffa1ffd0a318549c2a2e1d570fef85614151a3cb904117cbb6164a092d0ab6878f43fce14170a5b85ebc3fde0b3f0ddf84f7c3cae7819163885614296a08330e198764c10a61f33055985fcc3f26164b7e3685bdc287a76bcd476c29c4164a16235fb682114288a16670b9787abc132e08390ac2ba8837edb876d53b6addb5b6da0827040f8777d19021656dbb6c591c3a5e16af464087a5b4edb0a67040bb6db30edb15110f838259d5901db6d8592b35b415ca1d670b778765d79220a8d0ac2820e410661c3367d88764c10a6143d055987e4c2c96da910abb735b6164a9a6d5f368561522da0b25041cb3ec4a8ba1fbb0b9585bad62dac96d7658a320542d9c96d8fff820351b2a95d0d8b6c5004c1ce0a70c8b6c7fd4151aa16d8577858dc13be17df6cd66f9b6164a1fff042b8555c2b2e17170e2b820e5b35a2c710406aa48410661c3359a88764c10a6baa93beb669b6ff3e6ebf0fcba89b45e4a545d1852850f4151a15871594689b79f620a8d0b7399d9bf8db08010f1694efd39222f376648827a4b06e15e8fa36c2c942c46f3ad68368598c37de1f3f0f5f8577c14ae0a9f0adf872341326083d0ac2ab044136a668ce836c5b7c164a099356d6a76b53f5a8fad0a4682a34172d9fad8fef85bbc10ae406f044f63eb6164a092d43d682db42a2e1d9f0eab820f443ed87adcdd6820f5175a1d9773d066eb6172e17470bb785d9d19018badfad682c93e75b0b250eeb87cdc156e0bb70fdb878dcd83e1fd70f8b872351b599dad8b97825bd4b59adadbc0c826d43d3d8dad841ebd6b62b0a29b167d8756b62a8e09274f56796b62faab88cd2d6c2c943ade08af04c9820f52f41d9adea58871c3335bf70d0bbb7a6b61072a10cd4d6c2c95931a0986c4d6c265d3d59f1ad8b97ac6b629de9eace8d6c29c42daa1c3b051d872ac2d560b6b0af5b2843bd5b1ce7418667ab62ebeeead8e63a5ab35d5bf54d572673ab6164a1e8562cc7dab6395e96acdb56c7ffc396adfd4cb56c237dcd5b1ce75356c531d8d5b) (ReplayFast.packedGroup 5 0xa37d59bebadf4132e1d57042b87c9c3cae08870b93bcb75547afebcf5bec2abdbafa1e270f0baa8f5f979b37d8538877c42a4edd7d0a4368df63a4a1fff56f687524160aa17ceebec7494164a1fff56f68524d92fa1da50e82b96b50afa1f070ac387f65ab59857dc7ae828dd52fa17070fe3aa6b43e8da97d8a73bf2f392fba17d0e638539c298eaa3ce8beeb7b42d868f5d6556685f629ce14c77f3e605f71ebad19cff3ee1af4146e3acd0b1185d7decfa0a6314d8b8af3ecfb1d250fffab7b42926a27d0fb4b29f548faf6bd459e82b64398e89ad0557af2f394fb1cc7593ebc9f7cb7a08aed93eff2f530fa08570f93bcb7344fb0b256a3ea31f43fb21cc747aeb8af42cce1eaf5a0e822bb18fb8f5d0ebb8561d20f9d47dc0de82c943fb2d87cd23ec74943ffeaded0a4985f556d59d87d8557b8af330fba9bd0bffa3d7540fa1ef70e7b8561c2dee907d8f53b46743eeda07d8e9285ffc3ffeaded0a49a04b53b7a0a27050b871bc297e1dbf61de87494164a17ff0fffab7b42926d3bd056c84f64161ecbbd7aa6aac43977b1d250fffab7b4292650d6e9dec74943ffeaded0a49a9ab3877b1d250fffab7b42d86149376de676f62ebeadbcf6dec5f55a529adbdecdeb96f453621d250fffab7b42926b1acf2dec2c951eba1667043787abc1072f41cecdec29c43be25aef5ef66a6f63a4a1fff56f685b0c2926c8ad0bffafaf43dee1d7740dec79ddfd7b29b17c9e6faf63a4a1fff56f68524ded7a08af444cac6b3ed7b1d250fffab7b4292686ad0ad0852d4eacd86bd8e928588c2ffe1fff56f68524c3f4608630a318549c2a2e147f14d8a9ab3c57b1d250fffab7b42926eeacfe5ec28dd797ba93d056f8237c3a4a0b250fffab7b42d86149347aebecf5fe7af8bd05b287f652d39f8bd8e9287ffd5bda16c30a49a3d75217acf3d454a87e7d633a171ec85ec74943ffeaded0a49828358d59ff3d8fffab7b43ed2cf3d0b2a82835ded1cf3d8e9287ffd5bda16c30a49b1cf55b1ac8ad0b8f71cf71ebab19d0aaf7ecf71eba17d5559eac6742d6ad21cd59ec2c941072e33cc59ec74943ffeaded0a49828355d59e33d8e9287ffd5bda1493529e87da43a0aad3d0506a7ab35a7b1d250fffab7b429268f5d58d687fd4281afe1cd29ee3d75f27adead0ebb7e4f63a4a1fff56f68524c141ab1acd49ec500414e21f1104488505c2a2e16e70e9282c943ffeaded0a49820e42992ce3d0bb382835dd59ce3d8e9287ffd5bda149347ae826d4391af6ad1676850342dd68b250b95b11343f762ac0d51ec74943ffe1e490ea4852943d4a1da50bd28b1c4106614330e19858cc3b26179304298594c3e660ab30bf98572c3ee61d2b0fc98592c14561ce70aaf82c94125a16230fffab7b51ebae9dd04b6875b4167a173d0f9e85eb43cae66ef41ee87da593da1e9f0e46826d5f7ba140d051fa1f743eca0965054282bf4e4b29684c3eee3d754bb9fbdd8e9282c943ffeaded0a49a3d75fd32c099051f8533c150a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1fff56f685b0d97fa1ff50f06826d5b90989038fffab7b597fa0a0d0bafaf80c148e1dd705d7825bde4f9be038fffab7b51ebacbfd050685d7d8c061707054387f1c3c4e0ac758ce82d1b8c07175f550182a9c2e6e0ab705dbaa8f54005aa038fffab7b597fa1e0d0bafa080db8060abf0eabaa8f5797982038baf84f9d547aa802ee01c5d7d5806aa3d62016b00e3ffeaded47aeb2ff4141a175f059f8277d633a1c9ee201c7ffd5bdacbfd0f0685d7d797a1e5750016a00e2ffe1fff56f6b2ff43c1a13e7050baa4f43e4da0038fffab7b597fa0a0d0f06bf2f5e5ba0856f7fec5ffc3ffeaded0b61a3d7597fa0a0d0e6485a1c394e09d7059b852dc2d6e15b70b1b8c535ed3a17d6e5fec70dc29de1caf49fe6cff71ebab19d0f9764ff6759a175f0faf874943c5a0a230fffab7b42926cf7d04fe857f42e46162704938585c122e1db70f3786efc165a14ad04918748c2fbe817d0acfbebf42aae1d490582a91f46c9615cb0ee584f2c2f961d930bc98214c2ca615930ec585b2c2b16144b0fe9947fcd47266793aeb850b445d60accfd7ec7494164a1fff56f68524da1fa364b134d8572c3b961bcb0ec985e4c38a615930419827cc28162c71523e8597c10721d250592ab7b51ebaf0fd0fb487d74a77e14c90f5a90a5d165a441d0a6ab45f4382a170f04ec8b93be1fb8f5d4186827dba1fb1d250592ab7b42d868f5d0ffc87414140a090504fb878bd1efa0acee7bec2d7deef98f7d8feca7533eefb) (ReplayFast.packedGroup 3 0x2ffe1fff56f6b2ff4141a175f41418591c14ce15d70bd7851bc2cdeb3fd0b5760a0fdffa3acd7181bd20d19061f070aa38249d6a058c83dc41a520be9071c670597879bd6a059483f441bc20c150e14a70deb876dd8c05b88384fe8785c3c3e8902f441c7f1c3fce1fef0ddfb180be1071fff56f685b0d1ebacbfd050685d7d7606cf0344818559c15de3a4d7b4e82dbb9e071fff56f6a3d7597fa0a0d0f0685d7c122e17df0aabbda742b3dbb038fffab7b42d868f5d65fe828342ebe1511057393cdded3a0b66f181c7ffd5bda8f5d65fe828342ebe1e3d04138205c396e13bf0eefac6742d3db5038fffab7b597fa0a0d44818509c2e8e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 20 1 [21, 22, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 9 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 33 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 3 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 4 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 11 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩⟩, ⟨(sz.holeEC 17 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 20 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scStep1C 11 (by decide)), ⟨(sz.scIncC 12 1 (by decide)), (sz.scIncC 13 2 (by decide))⟩⟩, ⟨(sz.scIncC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 17 4 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scCapC 18 (by decide))⟩⟩, ⟨⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 20 (by decide))⟩, ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 103)) (b8 : f 8 = false) (b39 : f 39 = false) (b42 : f 42 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 78, 84, 136, 145, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 78 ||| 2 ^ 84 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h78, h84, h136, h145, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b39 b42 b68 b72 b103
