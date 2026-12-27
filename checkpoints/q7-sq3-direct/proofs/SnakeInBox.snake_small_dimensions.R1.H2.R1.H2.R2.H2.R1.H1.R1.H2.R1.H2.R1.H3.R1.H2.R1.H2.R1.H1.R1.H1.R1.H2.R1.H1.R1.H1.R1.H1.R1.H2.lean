import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40134925950983))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40134925950981)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 79791760605869319544422404) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))))) (.fork (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 118482109704489460334379140)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709))) (.fork (leaf 42334217707533) (.fork (leaf 42333143932933) (leaf 42334217805837)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 95118293049477)))))) (.fork (.fork (.fork (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 25839664226311) (.fork (leaf 25840603766799) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 87420906365063) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726))) (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177464438922) (leaf 1187857)))) (.fork (.fork (leaf 9346855575561) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))) (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117108525670533)))))) (.fork (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))) (.fork (leaf 1237015) (.fork (leaf 30238650327047) (leaf 47832447049751)))) (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 118209782210711) (.fork (leaf 122713866717090412655427718) (leaf 84122774184073)))) (.fork (.fork (leaf 101715094462613) (.fork (leaf 119307280507029) (leaf 88520954929289))) (.fork (.fork (leaf 119307280507017) (leaf 88520954912905)) (.fork (leaf 101715094446217) (leaf 119307280490633))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 2080595987) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515)))))) (.fork (.fork (.fork (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (leaf 34636696870935))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293649)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785))) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 125736550106432867944038544)))))) (.fork (.fork (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126943852662114104741478532))) (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))))) (.fork (.fork (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439))) (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833174565))) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 57727112224777))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056))) (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))) (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739125925) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 130303739125901) (.fork (leaf 103915460010125) (leaf 130304812884133))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))) (.fork (.fork (leaf 34637770743823) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351))) (.fork (leaf 131403384971431) (.fork (leaf 131403384971407) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622121) (leaf 35737416622097))))) (.fork (.fork (.fork (leaf 35737416605737) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 132504104607919)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661720085) (leaf 64325524299813)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 103915996995749) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 65425170161715))) (.fork (leaf 65424633258023) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 135802505322675) (.fork (leaf 135801968418967) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 66524816023607))) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 66524816023593)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 106115288703129) (leaf 136902151184565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (leaf 4362543153)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125908377182341) (leaf 136617030286623793684693124))) (.fork (.fork (leaf 1630279) (leaf 56630687899719)) (.fork (leaf 47833655336967) (leaf 56629748359175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98531217821735768226848834) (.fork (leaf 98530627489893313900199942) (leaf 98531217821735768159698950))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566992417901034094726) (leaf 1646665))) (.fork (leaf 57729259987013) (.fork (leaf 57730333745221) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 114912455614601) (leaf 128106595147913))) (.fork (.fork (leaf 114912455598217) (leaf 128106595131529)) (.fork (leaf 128107132035209) (leaf 137826103698209809360273604)))))) (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403999518663131274)))) (.fork (.fork (leaf 1679437) (.fork (leaf 51132458639373) (leaf 59928551661581))) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130306155323589) (leaf 130306960662733)))) (.fork (.fork (leaf 130306155323533) (.fork (leaf 139034586759936223286427788) (leaf 139035177109789777520525452))) (.fork (.fork (leaf 1712209) (leaf 53331750395977)) (.fork (leaf 53331750395921) (leaf 53331750363153))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 132505178546321))) (.fork (leaf 140243660158007591654981776) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (leaf 64327135158341) (.fork (leaf 64327135158293) (leaf 64327403610133))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)))) (.fork (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 134704470319301))) (.fork (leaf 117112149942421) (.fork (leaf 134704470319253) (leaf 134705007206597)))))) (.fork (.fork (.fork (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232641470535))) (.fork (leaf 65427317907527) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 122609976631495) (.fork (leaf 122609976631447) (leaf 118211661586583)))) (.fork (.fork (leaf 135804116164759) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287348821))) (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 66526963769417) (leaf 103972048106303450790821912))) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 142662397308512430458568904) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 143871470702081848601379020) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579551)) (.fork (leaf 144476007398866557538517150) (leaf 1843297)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690051161) (.fork (leaf 53332690051153) (leaf 70925010329693))) (.fork (leaf 70925010280529) (.fork (leaf 106390194929471084095537232) (leaf 106389051217826615441096736)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024035)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))) (.fork (.fork (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 128108474425509))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 134705544192197))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365639))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500754985) (leaf 57731273269289)))))) (.fork (.fork (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (leaf 136904835915977) (.fork (leaf 128108608430249) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (leaf 138004750229731))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (leaf 69826438291503) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (leaf 149311710744885116767158446) (.fork (leaf 141303419363565) (leaf 132507192107217)))))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 132507057856721))) (.fork (leaf 132507057660081) (.fork (leaf 141303419314385) (leaf 132506789224625)))) (.fork (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))))) (.fork (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 66528440393785))) (.fork (.fork (leaf 66528440295481) (leaf 66528306077753)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332459)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))) (.fork (leaf 8255266875) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (leaf 17114816755) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019261))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768245) (leaf 141304224768221)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))) (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985951))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))) (.fork (.fork (leaf 141304358904001) (leaf 141304224751809)) (.fork (leaf 141304224686273) (leaf 141303956250817)))))) (.fork (.fork (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4227337) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))) (.fork (.fork (leaf 4276501) (leaf 4210967)) (.fork (leaf 4260119) (leaf 4276503))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389))))) (.fork (.fork (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (leaf 4260169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4276567) (.fork (leaf 4276569) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4260199) (leaf 4227433)))) (.fork (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4211067) (leaf 4243835))) (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (leaf 4227453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221))) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4505993) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695)))))) (.fork (.fork (.fork (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4489617))) (.fork (leaf 4538769) (.fork (leaf 4440469) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (.fork (leaf 4489633) (leaf 4424101)) (.fork (leaf 4440485) (leaf 4506021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4489649) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (.fork (leaf 4440501) (leaf 4555189)) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4555191) (.fork (leaf 4424125) (leaf 4440509))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4440517))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4424145) (leaf 4489681))) (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (leaf 4424149)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 4522453) (leaf 4538837))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4522457) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927))))) (.fork (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4424173) (leaf 4440557)))))) (.fork (.fork (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4555249)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))) (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (leaf 10200743947))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555))))) (.fork (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 10200743955)) (.fork (leaf 10201751576) (leaf 286739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13825064979)))))) (.fork (.fork (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (leaf 94568200896536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 113259898847256))) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 10201292824))))) (.fork (.fork (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (.fork (leaf 11543085091) (leaf 11677319203)) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (leaf 1990691))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335411) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))))) (.fork (.fork (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736)))) (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))))) (.fork (.fork (.fork (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 109962706092076)))) (.fork (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 117659287601196))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 113261375242286) (leaf 116559910174766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659421818926) (.fork (leaf 11677687854) (leaf 14698266670))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 116560312827956))) (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019))) (.fork (.fork (leaf 13825957966) (leaf 14227767355)) (.fork (leaf 14228611156) (leaf 14362001467)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 876611) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))) (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (leaf 116562057658446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117661569302606) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686)))) (.fork (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326))) (.fork (leaf 117661971955796) (.fork (leaf 14227824724) (leaf 14698578004))))) (.fork (.fork (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516)))) (.fork (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 14362173526))) (.fork (.fork (leaf 15772336214) (leaf 131955757547606)) (.fork (leaf 14362239062) (leaf 16309207126)))))) (.fork (.fork (.fork (.fork (leaf 136353804124246) (.fork (leaf 876635) (leaf 1925211))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))))) (.fork (.fork (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (.fork (leaf 136355548954736) (leaf 16643981427)) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ef60b8e6db322e681cde0756b6c70e9f073101ddadb141f881f2e0fc203f2015d012ae5b5a2cc42336adac5662119b56d5615fc0c7702ba5b53863b82d1ac60c2009171e8fff2d2f16ca112cc09670721839180e800e83077301df01dfa8eeb6d3b8e2486f8c59825158b56081db68d5a46ada27f00bf80ce2033901a000d0806a206a516a1c0ef08ebd4290021f877728b561e28223781dbe8a36ab9d0fff2d8e039cc0e740eb2075983e2c1f5407f42d3b83c69b1861daa1004dae64411022081c7c0e72073d01cc1b4ee22601c490df18b304a2b16ac1125dd0e488d5a46ada339c13f805fc0671019c80d4c06aa034001a100d440d4a036016a09145e0a7f053b829ec146c0a332ba301c810e508e53443f16adcb5120b06073322d5811bc1f9142390166147748ae6ae970b8f4647369fd135409fc074f96b65175406540655039dc0eb858c31daf08026d58a10481c7a0758074f2e2486f8c59825158b56080bf80d5a46ada33880ce40680034201a881a945a824517829fc14ee0a360519839f91d1c8748443f16adc296a8b562d448ea3836a21b590d8406c603840371ea95c2009171eda8a455102a8c1cb60f7707d183e59712437c62cc128ac5ab0405fc06ad2356d19c40672034001a100d440d4a2d4383e6dab9c8a3603b223d3d10fc0b560571237bd1be686c20363036bc0dac10a1b0210fc3b5110b67ad150f7cb5070b672acfa29fc14ef5a2ab5003b2eab9c8b67ab3f0e62b1875a766d31969dd11860e9303a601d501d5d69c6af3f660a1d0c078c078b03c2c1e1c5a632d3236995145e0a7f053b829ec146e0a3605198937d0e855ce21d3f57661d3f6626080084844441811089d2a391e15960e62024221919b42eda232d12228dc0be45a4f45230291c0f8c043404f9acb2820022e390c8cda27461901868186c075a05c902e584a66ae4012d901ae91aec8d77435e233880ce40ce70675019c019f60686034a01ab81a84463802e322b590ad485b605550205911ac084e171f2136914f804f85a054ede4753966596b5d686ed1041dc81dee07809d990fff07fd03ac81f140fe79db759912cc5139641f25630ab3108c77074f9683d0ee40ef703c015e7acc143ffcb4140ffa07c503f9ea8d568190fc80fc207bdd79e8323367650c30064c064d01cf01d6e0f8f07d701fd81fec0fde478db664113f808b7076b21480169e37b1181c1678110be222846c1a1b110d840d8a06fd0388c1c6c100e1d5d227bc13e407a44799aded881a5667836641ade04dda26f178b24e6575ad0b8f46473673d174e0cab032b039c80eb00f8607f1d8c8824221919116e59992cce166250a440a4602920395c0e940f8207c70243c192c0f0a47bfa27f0b346260c05c5a3df50ec4852005a78dec4607059a60791a27c8089459a7442f918e535bc09bc4338212d019c4068e138f20bd4c1d599e5114351646c1c356919c406700358118e51e3c2d3cb306dea25ad6b870638f8d5a874d81ee81f4565f61ab48ce2033801ac08c708f1e9cb23fbe171c86464619018681f78ae400fd54e591ffb0cdab3050fff2cc2b3c0077ec6af912af3c3e6f62c0e218ee58c12c6e23bb80ea059744549827f0b1ba54f0078b03c2c1e1c57a81d7d080245c7b6469145e0a37051b028cc15fc551a2caaa2a8815460e5e07bb83e8c1f3c876447cb23c391ec4887e05a9023cc0bf80ae246f7a37cd0d8406c606d781b58b9f4398c1004890a4647364dd16c40b6307f303fb81f6e8fda43b423c593a140f5747b5221f816a408f3126195a452ab20dc34fc8a1b0811b80d83038102099158c2cf61d968802448523239af508a4b029301f100f900f7a43e023c2d1ebe87a645a9021f80bf808f3126195a452ab20dc34fc8a1b0811b80d8306ef02099099c289e12ae5908057f15468a9e0590d47bb83e8c1f3c876447cb23c39aa2b61ea1f860f7c03c42398cb1863b2e09088b8e45b39631415fc54f01be30898049a8535c42e3235691ab68d5f4671019c80cec068003510352c0d300d4a06a781ad80d3812da2a778f07c9c328b9e45e38190115cc0c3e06219370832269d5f42250224c0a58091a53c88a86aa78072487ff83fec0e740eb3077e83e2c1f5407f407f983f75b19a0afe2a8d153c0b1963c6a145e57a87fab0fff03b521482a8bd63080f18d8c31da70afd2bd1552f829057a884d54eff85a102d280b480afe05c7a32391ffe587d45d302e9c0ba80bfe05ff8180019560656073901d601fe685d00769a3f711f748fd26bd435e98145e0a9302a502a58151c0520051f028eca636878c47ad21ed917b8589104ab95e8d13e6177f4f7e219c113160532a68d0b03030b2388d0e248e264713a1b081b0e0d8a06c78360c1b5e0d920367036f80e003d8c06d5837c80da54cca12ae0eee03e65877843f014800bf86e961ffe5869039d03acc1f1607f403b535ea1145e0520051f03c69116e09f3a7ab0ecb6c2ca217ca68e887e2c2e96180b0bed7a31e2d57a30e4957a30743585cabd18f0babd4228bca89c1e22b08a84f60549827f013f609f72c26161381d3c0f7a07dbd7a887e196126c2341c911c9cd7a71c97075c2699a550e9e7c3df2bb243f0cb03a85202c1cb60f91d3cd83c2e65583b47d9217f2c1b43df81ccd5d920f8014ce07535764840122429171ed81f4465823380eb84d33436a236a90dac86c206c381b180e0407080b972371c1be6148742ad02b5c28c226ee1cc60f7caf510750073183f28b0220f7a0787b5ea1146e255e445b9513913e74e3e1ef9603a147c08de120f57a8451781528151c0a3e051d95ec4116e50416c0003c4d0f5489ee29c7d44eabdf85b90afaa8fbf698da40b90e108e13470b21b081b140d8f036a036c81b1c544e4bbfa19c119c68ce6433a233880ce40ce70675034cc1a7406a406ad035ac19fc0d0a069101a581ade0d03068d035f01a4c532529bc027fc2a663d2e080084844783a1e110f048532029401128150cb72e045fa34cd0d3488bd4eaf8644d19c406720457020a80d000d0778eb07884401227b81f7ed31b6868240b910860817047901c210d8450d5449ed10784ed15eb89ee43c4eaf584f722e7953450f7e25b911385406e1f8d5d92146eefca10be087e03c6228dea274898071243043ae8b0a37ab470afd2a97b5608aeea57981c49578c853e8150022c886804681a338819ce06ba06bf8358cae8c3043190538d05158a898049a855f14673835691ab6b043053d828cc19fe06a60355033880ce40b060351035280d800ae62ba315d6463f4100116ce0aa7236295d944562a2601c49035691ab6b0430671019c8159e86a206a5573982a05578aafa229fc0a800a77053d828dc146c0a332b9c22bf41695546a0800848445c735d2d108c0474425002059165c8414041582af40af08bb3173d040042cc22cc924be0847a96155d5171d04004553898318d8a0acf46ad2211c19c4081646a5820a825b51abe108f52c6080084846b1095a0516545728442f82bf87fc83c075be308ac525ce08bf46ad21121bcfc100109089abe6b87227f02a7889fb04fb82bf87fc83bf8422503c196f8c22b1445ea757c115c0d5a46ada205919c40672041501a001a0f5c36ae161e22123485b6126556f547dea1ee11eba85fc2b8215a787eb42d5811bc3c5018202480113788d834ba22133812f806c204770c1f10da8095b2ac1090a464722dfcad6807a847b1b5b55607087084709a38590d840d8a06c781b501bce070406d9038d81b1c10a12045a403816b488de0240357b111dc0c560495232b914b68b921004890a45bf8930caa56955906e1a1b891b8c8dc743610361c1b1406c606c1836bc1bae0e3306ee037a81c143fc908509022d16b488de0240223b808f0092a44132296c12f8ff6e0bf856a107a5b5abcad3c3d4e16ac126e0a97855642ac08a9a04af0428570d286d844cf013381b0e0dee2b7b569e07dfa2d5a2ff42d9c15fc37c61c4908ac51ab48d5b4671019c80d00068403510352ab4542009137689bc6b45a133812f8400a8bf62e3e08008484670ca2b989b8408164eafa224c208b34c21ffe56312b3883fec1fba8fbb478d23d6d1edc88f305a906b78a87a17441fea11801c72d59991fbe8fbd43c721ee111e605fc05a9027f035bc17446081563203c4359000fb487a86b2ea935c6f8c3892acb3551507d9b50f43c2ef16608008b6702e3235691ab68ce2033901a000d0806a206a5833ec1a940d4f096d1386515cc4dc2040b2757d11264d306a9608efd187c2c4e0bf807e045a906b78a87a254144ddb4da121428db246c501b1057fc2bed1e9709fca9cd085f2a2802bf89c3237c61307158a52a79589a1ffe0fbb443f0f1a8c9303c3d781424bb0f0bbc1585a102d180b480fff2a28958411ff68fdf47dea1e390f708f5d47eb26b7813f805fc0d9912a6a9a3b57e4ac02d6080789a6b78a87a174ca88705fc1e201580d3dfa1adea88707aa5e2c94e987ff83f751fa68f1a47ada6b78a87a1b32a6b70a970d5f227f0a79ece5b1e27553209a2154b6aed4898049a8304306412ff8c641c2009121487084709a38590d840d8a06c781b501bb60db206c70120111dc047804952209912f8935a0fc0d5a1057f15608ab47573a0c600b9e4323231787fc60c9f4601a0be84ab8898049a838d05158a339c1ab48d5b435301aa81ad40ce2033902c180d0006a206a502b98171c86466ad80190119068c5e03180327d173c8b6b06018176057741211171c864647ff8ff8c19048baf05f3affa50bc8065805972b404822d54e822c954f216ce0afe024222e390c8c8fff2ac1155e044c024d41c6828ac5a6b88ce706ad2356d0d540ce2033901a001b040d4a035b156157fc60baf061f1556c5cf4190118bc0630aaf70d7a46bf233880cec0d5a034104591158c1919193ed56d44ab029f422c886804681a338819ce0d5a035d035fc1ac7554208008b8e51300935071a0a2b169ae22e7919ce0d5b45d70176019f806a8033902c591a9406c078f30c9f45e3017900b7810586aa3819910b0c060413c8841382bd42d9caa9abc04170d0b8e43232190119068bc7062f4603824221711165c8d5a46ada2c3819c4067212bda341c4f23393e5c402c939d3b0d0343412339c0cec0d63185033c0d1afcff8e1654545707e5552e857ed528aa8ba2bf6a8d51c7020042e3d2400c5f91379552408b20f0ad44c0c10e171c86804681a338819ce0d3e06730358c45223043712f09571ff2118e5256d54518c01539a16a4f02a171c8b8f6a7122d48a9cc887e0d6f05d30a87a3fd412a0a255c15fc2260126a153c916ce535c42e3235691ab68ce203390352c1a9e12da1e0f82e790bc40bc705d5a190112fa0c431ea51abe6a190fbf84abcf0285c722d9ca6b8bc1f05cf22f1c178c0640461f54a084ab82bf87fc84ea30f110fff07ddb5375135409579dff0f0f445b81001171c8957057f0ff9044c037c6126a1524978148b4f05b394d710b8c8bdc06ad2356d19c4067203510352c1a940d4f035b04b68783e0b9e42f102f1c178c0640461e030f8188607a86a4d152809c32d4af0793a11283abe0ae626e1081682002270809780a5a26e0026f1102c8dc344218757d0d84260326ac237288efc13821ffe053c04f9095ed0c082e34477f22285bd4823fc1b068f274361012f014b49456a8c8548d442f821bc3ae4f05608009ade2a1e8c0e02400a5415e0ab51a81e4e844a0eaf822f5102c882b2a3d14d890f5090a14864abef8294151ac1f669b3227328afb41e7a8f634457014c84f320a86561622e2d61b234ce16cf35ba6f5015dd025e03ecd1ec6d3530f5109f204f783c9d1e7ad45d2a1e8c0e0dfe488a110de0d834eb901b0844a6c26216840b4a02d21512510be544e0c93534787dea21f83c7427cc12ae0afe1f89a140a09f46b782e9808b72a17950f4357cd43f44fe01e38a79e3c3e1f94543ba68f0e1349364e5baa1c22a2ca6d23efe9cb64f1d481703efd0f10d4303d611eb05f70a2375e3a426a81f94095729e7213d8152e0a8f272d94d7815fc0484448521919191c8fff29ea03f4d9d4a948206d5236ad1b0e0d8a06ee01c001bac53d54281023787e268432021805dfd0ce08ce34673233880ce40ce7033d01a381a5e0d33069d01a901ab40d6b0679834880d580d6f068d035181af853e604ff23cc913b4044a04df022f52f2008af44a18327d127a0b8a465f824a916cc0cae5c3aa31599ad412110c8c8fff04e1013e8137a0f4769eb2242c0a6808ae05432277509e0852c44c725288b88102187ffd39184fd827dca79e0f275df90f3d8817145ea9cd1396ca6bc0fbf47ff8520815fc53ac07dda27cca722890a464723ffc0a0408de1fdfafc4d14b4052e052d810c02efe8f324657224a90ce08ce34225032fc127a0ce203390b0b4997c403813e60fb2481714c6d0a0408de1f89afefd2efe8a5a0338349540f288ce2079f2112827bc5dde15340a8b02a402bf81ffe537b07e9a27cca6f20f5b609f25dfd0ce08ce34673233880ce40ce70699834e80d480d5a06b5833f81a140d22034b035bc1a060d1a06be537887dfb4da47d942379f6b419190a044e834f7e214d0115c0a8663cb0294c137a0c9f42782f28016f6060a9e1d4f21a44d303829af826f113768f4b4479d3488787a1ea16070535a57df0e334a40113d85b3bc1c9fea38e586c1a5d110d8408f2047781b502286241e0b480c4305b38b66049a8064042e3235691ab68ce203394f358ba22bed85a50fb28671532da98ca2c0c205c87084709a38599cc806c206c50363c0d900d9b06d101b501b7a0def06ff836c81b1c08c2679807e4511b608dd08a90d12069981ae813648a8645298281c9e6631fe1004890a423907e4511b608dd049522099127a084311d50acb07e307c0ca44c5227292210500a5fa16e4057f0255ca61a08b729738f3e83f101f901f84530807bdd2f88200212111106044204430393d1c948e47445ea14a012d44edaa5f40f07451b0f1e851b814687af43e5c0f288776074f81e210894132707a930645257205280bbfa4f782c90939e0989134e9f3642e3d13b41f39292aa28bc0a880a8e051d9499ca12a148769442209c156c08dd0571215881756d28d43610367c0dc00dca06e90269c137e1f8444f3afff9183e08aa0459a32bc0c54093d047787e451b548d87038602f0d09680957020021211a3d252b14441824581cde0e760727a39492e44392a1ef6040043ca34a880f0c0f1b0783a1d081e2e0eda03c2214a02cf2044a0ad937aba94f83e5c40634a6e0800881203ab06b843a342e390c8cd29445cd02fe80f58a2301ed70b8e6948a1738bdd54a391dbc97210ee14f721f9706c8036a036d81bfe0e0b3ee7080245c7a20991b068d86436221b081b0e0d8a06de8385c0da00dc206e9838181b960e3604c1826fca4e00ae242ad02ead18347dfa171e8c8e42b102b5c17569f76460f8306c37b02f0e100488170563023c815c4d24343842384970ee86c206c383068183606d40703038ac0c74178e3f23080245c7a49b87dc2cea54fb4a1b51102e0ac6047901b0815c4d24342ad02a1c17568c1a4a070a962a6d090a45c7b05003e720ae242ad02ead183409a22918215103f24b8811302a22c80d84092a436a0236cfc8d3a953e988dab4361036283f44a50645b90236dc3ac270a90b42e3d1534054a04af0428524dc152f1f70a36bd28fc9f69436102b1811e40ae242ad414ea90a22c0e0f74200915fc515c286833d91145e0a9602a202a3814860a3b284a87ce4290ed1cc04132360d1b0c86c443610361c1b1406d406db037e81bfe0e17071181c700da00dbb06e10374c1c0c0e3c06d90372c1c6c095728f49474d0e5451be1e1504844323216b816bc0e6a075381de81f3e0fe207f503fbd0f14a07407ab21ed119b40b8a46ad21ab919c40ce703384f078731146f80f0c0f1b03a103c5ca37e552a12148b8f455b02374a08c8ae24361015889f1c8bab448d823bc0c0d402219b5406e13e60f7b074f946e519b53c3e1f2e090a45c7b464111de047c0f56824a911660ae24553015681756cf5c060d024f113d6c15545b30262825ba8b7705c5235691ab686ae4671019c819ce06700358035280d140d560bbb01dd82efe3fc244db22d2d0fc8b24e08008b8e45c7a32393f2288cf046d93cdd2c50893d0f532158817569f764def218180bc009e6060d812d012a48cae45bb832f916cc0b8a46ad2356d0d5c8d5e4671019c819ce0cea0338033f41a560d7a034a01a280cf8176704750959512c604b2077d03bf81dbc87704781267d050542009171e8c8e44218205c158c08f227f593f78a2848a8e054902a1c14be50894a97842a09d4a8cae457121b5116fa055a036102ead1c764b76a2608a3b07e103dec12ae513a03f101f9288b41001090888830221022180e4c8e524723a40bd13de5df6171e952f2736042a09d4a9536278d22a6d82560ae2436a236a90ab406c206c382ead1b9406f203810386c1b7c0dcf02700c0f0a0d485ec0b410a2f0521828ec40620f97288783a2a820c3a7c0eec078844f713c3da20e893d287f8f52820023d490f64853228800205908913a7ea1ac59e612148b8f45bf87a2015c48ae342ad02eada1aa86c203650367c1b5e07020707022d81254885e446d817b03f228b3f42d0236a9162e0b7e46c3832fc1b6e093c422301dd80f1089ee20b6a1919264e177f43d92327d0a640a532c91090a436a07e4511b62ff02c51503e2865943310a40dea2a12942f6191c8a8e05438297ca11290a82752a32b911de06d445be81b081b3e0dba74f7090a45c7a3239a12a5099448d823bca1408ab6046e941193f2286c206d5a1b591b3e0dba0388038cc1b1406c6022d040381c4c0df3087f02b89195c85622b93080244132360d0d8886c206c50952cb14420099e6e509028318826a401d043851d823cc9e2e412b9e350d834d9921b0814860a3b036a14214fc8c2429151c0a5e0a41092a840122429a086506304132c1f11b068d8643622c2610d840d8706c5036f41b9c0def06ff837080e1c0dcb071b0134809c015a8449d141a90ab44352171e8c8e45d5a261c0ac409d64607d047848522e3d191c8ab6282321b081b5e06e006e50386c1c66092a426901380201c089f0dfda1300175685620a7a02b89205686f846c38373c7b18952d060f9d8285c7a37bc37c105660e1096eca0310edd07a533dc87834200912148bf602fc040b90e108e13470b3396d0d840d8a06c782a380da80dce06f7837fc0e280db206e58363809c00826455b023743f2288ef04952227c13ae952d0611818b00ae08b37164d09da27c7b3fd67c1c20090e10870a470b21b080d8c0d8f036401b501b6c0dff070581c501bfc0d8e0fc78826846e813003f22c15946d521b081b0e0d9f06dd01b801b940dd206e784bd5134e1f8444eb2166813cc254a100488170563023c89f7e4fc127f5a3bfc9e20cf720f1d4fdc27ef13f992e988a433e730b8f4571a2b890ab44fbc45d5a14e011647e4a9cb68a8e3cfb090a4647217e0205c870847092384d9cb686c206c383628151c0d9b036a036f41b9c0dbb06d9038d83f228987046d81148125484ec4459043f8e0643bec9ee61e320a40099a02fe24ae848522e3d191ccfa043610366c0da80dbd06e707e459d4a8987046d82a38125484520f3e81b610db484ec45d5a361c1b1e0c1f0607826880e1c0e373b05090a45c7a36bc1ba40702070701c201c360e33049522ead201c0a5e060d026889e96bf163da90fff9ef1080244852360c1b5e07080719838ec104c892a455b0227e7b0c3ffc9ef48eff07fdb3c419ee4078e4290017f0d47c3ffc9ee00efc27bab3dca7b143ffc9ccc3ff29ece89f30c874f0183bb03f189ecc4f6443c42290c13e60fcb4f7e4f01a72c87fc8290017f0dc8c49b8205c6f423ab877ba205c100e0dfda6f410a886fc210048b8f444f820991b0c8d8e46c38363c1c0c0e16081702ead290e9ead060d07df909d030aa12148b8f4647236bc1ba40702070701c201c360e33049522ead201c0cae452f02688181e1ed44615215108394236c11bac1f21af406c09dcf0646462f93c2864fc200912148b8f4479023bc104c892a455b0237408980842426121780177615ee164d102e5fe7089e10a91396e9cb64f1a4817417b8ba61396c205c52622a6c900e4401238d944ce8d8a041b9287a72c8ffea72c8fcb82002c1fd128c842611d70d7c4673833982efe068a06b18b24d53d4358e74bc2bf87fc93a8e9d083c0e9dd08cd6066d13be51dd68afd9d990400424223ffc9dae4eea457e9395908c4046403a601d501d5c0eb2475d31abe46543ffc9d423eee49af3b7a171c86465fee8318818be0b9e464fa2dac14a6ffaa9db20fb2676793b309daf395a1ffe4ed51d650fff274a0e7387d933b309d9e4e59274a03aea72b428dc0be422a59d950e4303a04e568200212119d8a888302214e938200212119cac88c6023213a81171ca2cd2758218c0173c85540567a165817168d5a43572338819ce0d7a1ff1b0a08323232090d748d7746710339c1aa40d7a035701661457a171a169e14829caf09f30bbfbbd5a72c8fbe821a248a84f985dfcbf4c93506136a2b1464123569229eff8e1aee2c9319050a379d274e591cf709f3045ea19e919ee867c46710339c19d406b006bd035dc61408d5e16498ff44641431de737412110c8c977f42190338d19cc8672067381ab01a060d4606be0246915cc0a521680a224c2e2096484603895d4bd443bb812af39661bce8dea4361036281b5e0dab9caf4e59357d09f665bd07084709a38590d840d8a06c7836881b640d8e800707084a401123866f81f3272a46dec4854e2488c71206a1f8c4d28456582fd81f87393a6f26246a1f944d5b074f839881f840f7b03bb1371c0fc44e1e22fc138a01ef84e3c439e03b591e3685ac9b874e31427b138d81d9685ac234b0788839021c910b583c3e043f4db28731938949b024e2a03b323af941a736269b86413a1e250e7e4743221fa6c5d38810b584dc30789a1e1a70d43b1c77913866135408b704f983df270a42d0c15fc40141e03adf182573186e9c1c4d8103a80398c1f7ec13a1d97040045c722c2c9bc08a970549827ec13ee4d3f42d6135349bec8afc03f2137849bca854e054f02a7c0aa007ce4a7383c992384455e171c864666f3230c8186c0eb705c902e581e66accf07ae25de80a340afe022510440bcdc3e5c9b960f2b478fa2d0d855c3a6a69ac398c0ea007e407cb937651684414477934dcc457e016008c6646c51be31373519ae066c053d029f81504857272deee0a8bfb372a138517da15fc3fe42362bba7842f82bf81f2e07e49b7709fc8d2d0400420a4d59820022e390c8c8fff020a4db7a6d6227cc13e445ff9ad9082a0415815e9162c8bb323e708024485319950888088a0445cd32a6cc25dfd9b40469804853367909240eaf073f252d57124bbcc0da90b4202d63bfba6cd21f880fc08b4371250ecb58ef8fbfa6c7a1ce01d5e0f87078ba290813f80ed242d64665a2fc136009b024d894743227f26b45360d152e09fc078583af92be23c4a1ef80e639ac905ac83630400458582d9c9ac637c626b6211283abe19134415935b925728d7a46bea338819d406a406a3ac5a82e3289a88abc54f09ad00f7c0731cd658743239f90b591a0e57fe46840f110b421de4a52381686148a1de383c4d13f919960b500f7c9aa3082b15df044602240644d1086101704de24bbc275534ed152e0a931e884d47839101cb80e6c0738039e117d0725c398c1004890a66a022328119609031d97415f1d970ec7075e03b581da533a68d3134de0908864642db20d9873181d4269a517d83a24f0c8765c52d473f427bc13e51a3208008484422e0224c0890091a4c89a21184a34200912148c8e64011272116844b7825fc933cd119408cb046701248124c075c040d02078091c0e9e4751a16881d4c8e7e45218f440998214b54481a22dc0a903d12022022fdc6f16b1de14fb21c591c5c8e2f43610361c1b1407020380038e81bf637b659df032b9229c0c2a457b02bdc591d3371145e0a3c052183b581d8e0e3f266f22ca899d117e290363afe1d948ecf076903af00ec43cd04761a27cc15fe043499b30eca42d10ece87be03f281f87334a79e23caf1bc8ab23d0d608ce2033d3ca3a6668398c0f108bf7234b0ecb84d51331111040e57039c01cf00e608aff021a373aa65983b5899743eca1c668e364361036280e2c0e131b94400582d1038fc1d9e0ed203b102bfc0868d92a171c86466636a2e6c0b9c0c320619830d80c980c9a073b03ef10fd485a2045b9202198a60fde421a0f4406e0809f3057f81e91991e0f335deb8de1d19ec8672034a132401eb8c3a94543b750828d4112a63b05498293c378b438b238b91c5e86c206c3836281bae0dde0719837701bd4332220a60d4e41eb88f6f42990262c143e8d2b65ff069684852323917de37284384238491c26870a66208e1687d92168898a608b7021a130a17a204c575b82131342dc80f7b05c72191998b285cc05cd0326c1cde0aff77810aff07313d13839901fa01efa0aff8c030a8b02a4089e06e5037741bc187e68485232399848b70405f78dca10e108e124709a1c291c2c926e43610361c1b1406c606c7836f41b9c0ddb06f3837fc0e2c0e0606d90372c1c6c0dda06ff03638877204e01a952297c14bc0cae5ac7092a87bf8399c1fb60aff7a270b8e43232c95d15f80e6207bd8dce90b980b9a05fd82ff41fb689f31e880dc10800a952603d121c591c5c8e2f4a4f01b081b0e0d8a06eb837781c660ddc06f50cc88829807ac5a9c83dad5b8e86904691233880ce4067a06890338e549c100109088b7f04090204c118609130245038f81d26075403ab01d681d6c074e4751216880ea48e7d45218dc5c7a20074265d1022dc6e08043404f983a299740cbc0093d9001563bc2f031929a54980e2c8e2e4717a52780d840d8706c50375c1bbc0e3306db837701c740dea06fd8cc8882980e8f5b9aa293da1342fbc6e5087084709a1c291c2c926e4361036280d8c0d8f06de837381bb60de706ff81c581b640dcb071b037681bfc0d8e241410ee409c035390747ad4a9149edcd6151605486e814b895b9421c211c26870a470b249b90d840d8a03630363c1bb60de706ff81c581b640e3606ed037f81b1c482821dc8d4e4bc6d00155e061526038b238b91c5e949e03610361c1b140dd706ee037a86644178d5b51a23cdb82c1001090884f6054b82a28151e0a9304fd827f013ee09fd25a822048102608c302310231c1c7c0e9303aa01d580eb40eb603a723a890e848e8742d1010d00ea48e7d5e8810ea40e8c8528028d025a81414b01057c28d2785c721919965c8b9b02e70186018640c360326032681cec073c075b83e3c0fec0fbc43f523c6d1e6687a442d1010d015fe0fde476b2b7847a20378761d4833d91eb88672028d01a5208952a1896128b5b073501cd81d54077a07c183e7c1fc40feb07db23f390f14879647a12168808680aff03f623b3d800abd10038b30ea40d840f5646eb8146814042fc961b50339c0f688cf704c58cc69bc3d2bf00f940f7a07de83a780e600fb707d9a3ba80fb807bc072f92040787c1001090885a223c683dec95164a35257022208110604420443039580e648e47471fa399d1c9484341e88022e987520cf64727a19c80a50096a068f09c7a56001e181e2e0f0b039203b681e248782478323c4d1d7c8aff0ab3b00157a20085f038b30ea46fa43568436103c1d0cf88dd70294033a814040d3721b501e110a640518150d0434251f12a3c1d968f972556a1c881dde8ef26002af4400e2cc3a9036103b791bae0dde028d0280a4ec517d81e548e4b078fa3cad15fe40055e8801c590d840dd706ef10ea414040790654930da80a342c8f479121ac113160ce2198d019e81a243759117d0a0203c82146a4e943b8c1eec0ec662fa0792871e83a081d340eaf253d0e8685ee017d017de4a79471e83a080e940e9a075503abc2ac68e9e63c18744a53601f281ef4129147de81cc01f6e0fb3477501f700f780fb6072fc8108242219190b44478d2524232781cd4073603bd03e0c1f3e0fe207f5812200c940fce43c523b3d0fd88f42421a0dca115fe3d10038421c290d8406c603660376c0e2c0dda1ea78f5040f68b5396d494a3525209290994860434947f0e579481072494810882057fca2ea51d22e390b980b9a057fbbc3857f928b90e44072e22fb0e4b873b83bfc1f1c07d603fd01e398f061e6a0908b7284384238490e1486c206c381b180d9806d406de8376c0e2c0ddf06ed1283d122c0e56073781cc91c8e8e3f4733a39290e4cc9cc1ea08f53c1c9eb5390add0e52a504214881dc60f7607c383c2d8f061e4a0908864664e603b2d93f08a46029203b881ee607c207bea3c291efeaca35ea78f505a9cd27c81e248f9a077781fa08be83caa2452b8ab22280280893ba0786078b83b680f048f064789a3c1d6fa435685b9b814a00cf887844675014c80a3059266bae300724ec1274980b03d3a1de48edd476f23b716e6e15ba0ee145f4078fa3cad0f20b6181b9b8f22842f810d01e24926e1d7d48df24b9a217c93748a970549827f00f1c0f16078581c901d0c0f1264030ebe8647326cd0ca80fd643c722fdc148524e2935488c3074981d501d44874245fb829086f4839f61ef80fc324cda2fdc6e5095664ab181c901c268d8a06d9117e01d7c8b5708509229a4cc03f087131264e0e780eb703f523c6d1485256a1f2e498b4441038f40e648e4745210df3071fd17e0930c0e8607892de90765c3b2d92ec49801bd20399892fe3ece91c03a8e757637cc1d6881fa00fccc63946732339c1af91c2a1cae074a1be60f7da4b3a1cb81d340f7603e801f581f34878645fb8290813f837cc1d8f0fb2474f925650c30073c075b83e3c0fec07ea478da2fdc148409fc1be60ed68731125310a440e5703a503e081f1c0f7d478522fdc148409fc1be60762845b82bfc729245f8247b924fc0ecc8f124751839981efc0fd60ab33ad783c422fdc9270492a439b03aa81f072386171e8c8e461b8187019540e7a03ae03b5d190c8b57038b252f90d840d834451075007319249092448f871be60ed287718eaec75e524610ae8491945bf83b1916ae2228592ba88546c1cdf30765d243116ae0ec602ba02dfc6f96b7c6247601d8120168dc6510cc75a992bb240c8cfc8d8a071b03df02bfc10ef4b5bb7cb8384238590d840d8f06e1836380ae848fa19441097a3440e24842caf06e191c8e6e075583fb8194c0fcf478b21da117ee3b3145abc8eb84f7b0a885bf9239544508d834361037e996fc2dfc65be8dfa58950dfb9be60ecf85abc68384d501f881ef60fc3020022e399194896204b1839081cfe077a077f03ba908680aff04f991e415cc28bdc054138f79c4c03df0902c0fb24242321e109ec0a97054782a4c13f609f7021a122a512240e3e075b03a895e708e7d45ee02fbc6e508b570384248a50d840dbd06ed8e2ac88a00746428d482ea453a396a436c1919911886180326039d80e7807ea43d223ccd77ae2f385bc3a2f7017de37286412a1c210a340ed6436103d7116ae122946de8376c18a608de8775040042423204511060442044301c991c9488bb433d233d919c40672034803478654a8a77053d827751356271e116e09f3021a1207c90de486b430c039dc1d6d20461cb40e9707cf83eade02c12111214c8274489012280eb40ea2579c2b8cc17b805f405f78dca11cfa870847092384d0e148e16452182d5c0d840d8706c501b181b1e126e436a036d81b7a0dce06ed8379c1bfe0716038e037081ba60ddf071e036c81b960e3606ed037f81b1c10a11a9090ee409c024f40745228080e8c851a2416320b96a548a87052f10e2049543a1d0a50c0421d1e978d57c5a293da954d875b51d20811cecb93a0cf48cf746710339c0ce0e53e1cc5204611040e3e039701cf2408c13e22fb4c1e55b3005421647bc2b8461838f41d340eb7074f210d2308c13d8152609fb0793b17d910be0eca45ab8c77d24dcdca216ae15f14914b7288521926e87e5012110c8cc7bb45ee02fdc8fca848c039503a481dc40f7303e101f18121e0c92064b01ef11e148b47021a027cc15fe0aa7164722b59150406a048a2260c85c7219198fb08c32030d03ef11e368b47021a02bfc154e2deb48a30ad6874f810010908c7ce44418221c122e0e6f072fa2d1e3d141f88416e47c203c301e281db40f0f45a382bfc8c6646c5231cb8c3a1fa83f081f64c7bd03bb47bc821a3c05821a438ba3c1213d813f609fc04fb83ec909088b4707bd91eb512240742457f810d17b251ea51cec0f1b457fc78f8200212118f42888304438245c1cde0aff8e35479e47f102bfe39942e398f2e85cc05cd03c5d15fe043477810aff8f2b051a5f8f4633236291e408f1c920c8d8f0eda421a2eb8a31cb92585ad839ac0ea80ef607c101f400fe407f6079723c59086917da8d828b4207e191d547d94402d8eb4900b46e1a1b891b8c86c206c3836281b5e0df60719836dc1b9e0deb037e037a81bf6476a0850c764864722dfc14be0cae460d859082c142429191c8b7f054da29c80a700cae44952303c695a160a1b868dc64361036280e104bde15fe0f7c03a80398c0c8cc725073111d210c9c0756078ba10d013e6bae28e644740474b83dcc1f5607866362810d2363c12118e7a89138d394738477103b69086820495d71473403c4210d01ef718460c8c8c9a8d610ea703bd03e7c1fd42d6b43c5235690d5c8ce20673819c00d6006a08d810a420765a3f080fc80e9f03f1471d8671019c231cc3dee38dc20a82354398a38842d9c154e0aef43522352919c4067206bd0356c257298328c6646c5236ca2d9c154e2d988e1312b971a10f97020021211171c86465d6821dd88dc48ce2034001a881aa40d7a057304ae45b36b8d05138a356d19ce067203540352815de8414040b22af8108c0acf45d702e79178e0b3342de02de8193e891a432c0125858b410011a0c0d5a1c6a22e1d0cd80a7e233d31a017fec2e398d8e0aa716cc015a115ac85e403bb0f069173c92b945d7035e91afa8ce2067501a901a8ede720800c6c3171d0d3e4b74117482a702a782b443f0a35f4b3cc8c70e2f2713006466354a32681cec073c075b83e3c0fec0fbc45a383b5914864696234d8f1b85b382a9c5e008b12495ca453c6a7412118d3288c304890244c1c7c0e9303aa039f50e9c8a4305a391a580e8489f3021a2f38a34ba290c765d1a56324cdd9a332d1a3d0ea00fc3073183df06ecc3b2e8d060fc30731c68987272392d36b46d7a1ef91a1213e409ef03c92402c79dd1994765c2429092409268cc537a30423881686e3038bc2400c64a13790b8e47ff819b025728d7a46bea338819d40d3e0352035681ad60d470567a2e1d6f388ae617fea2eb80c08889715df3c3e09003195c4de439f9296abc3e036a236b9240089bc43610363c0e100e328c9508025e20119290e2c8e3243610363c1b060daf06d704284120ec5fc120d32cd171f4629442f918c48c8810508c850e5f421a0e47a31fa1ef108683c2a8c6ec63c421a0f17a319918e508683b6a6f5a100260f010021e1e8eea03ee05dfd19ccad96718b0b4705a18dedd1ef40e9e039803edc6f681f6a8c408b471bdba3de81d3c0fb703ee01ef01cbf172e8c2007e2073103dec8c2a3eca117e8b670973811200b8caffe7fe74612476d281257b241e2113e6c2f208008b8e42a702a7c0aa00e5a07b981f481726078643e5247fd0a84bd92193eb7a2173d0f7e8b9709fc357d0a420f11126e78b30a8286fd085a241b09bc44dda25f5c56c290c14843afa13540ecb6169055341ddc0b8f464723ffc1f96c5ce45d5030dc0c3806540655039e80eb80ffb47aea337c8bbe85ac05fb434387deac2f116840b4702d110f09190e8fd647efa28c80e2c8e32446f01ee10d840d8f0479ac298d5f2337c0895172616843d131f65455b457e116bd15960bf602d610e2914640f7c03e602429191c88bf5be3316d116c40b6307aba3da986ee440f29190e6307e301d408274433029cb090a4647315908b4e45964525014980f8913b212148c8e42d802d8c1fcc0f5747dbab705168e0b4207e7a237818a6437742c92dca12e0437fe116e37d2045fa33dd19ce458d45a102d5c16a6eeaa1f8c457c474723a798a00adc161c58bf250b4437284751a28c81d4c8708462981d2118dcde321f64adc161c58bf250b443d13451902a5c151e0c2722b5a1ca11ccc87344729b0d2811bcf2fa1ea4c34a21fa2237818a62e8b1ee70f67872f03a6c1eee0fa307a7a3e595b828b4205a3c446a266022dc89d6455647bbc44e8485232398a9485b005b183f981eae8fb7585e30e2c88228b4287830c8e629e219581ce4075807a323ee913ee30bc457f90e2c168405a21ef30fdc8401313c08a1085f405f78dca10e108e124709a1c290d840d8706c501b180d9806d406de8376c1b840dd306ef836c81b960dda2239114811034081e88e945050850826fc8a2cb0bc457f90e2c88c685a204fbb64a848530e291e7a87a84519027dc85c28f635be0011010a6c08dc113c2c11c481d11c88a0044fc472721cc113ee30bc457fb73a874723a79876e8548874944f4079ba1ea113ee30bc457f90e2c0b44d2aa1f64b0bc457f843c620242429191c8a4a0293113283d342b2c17ec05ac21c5229ec89ac0fc307be113851ce507ae0ea044d943942393913ee2ba8460102bf913d4f021599e09f71e6f080245c7a2a8815460e5e074d83ddc1f460fa722178f4f84ed03df225fc3de96178c38b05a103df911bc0c530aa3a14296e5097021bb70b8f46473127d174e0bff0655839c8896c8bf684f30fba585e22bfc168405a2045fb0f090cf48cf6467ba29dc14f60a320671019c819ce394c585aa1a880d600d4a034502f721e3c2429171e8c8e622022fd80be80bef222702ead0e108e124709a1c290d840d8706c501b180d9806d406de8376c1bfe0dc206ef836c81bb4447a42d802d8c1eae8fb7585e30e2c16840fcf446f0314c2c942009116e4473440d02078887a0440296b447145a144058401311950818072843982261861788aff21c58dce91ccc8a8f88a110a107d92c2f115fe438b21e1216886c948a32054502a3c88ae0f4b5ebb07aaa170ae2ac49e8445007b321f9918dc545611bc0c53142f0e5e074d83e8c1e9e8f96585e30e2c168405a207cdb0ec11f3c8548054bbdb7a20a01d401cc710ea168405ac185e0e9e840122e3d88248aa2055183e8c1e9ec42f45a1016b061783e5a191cc41e21d830e2c87148f96451902b7d1ec48def46f9a1b080d8c0e33038c03229870e322e15160548054b812b012b610a161d1036bd1f2c86c287050a821e78c38087e1c40c985e22d0a1d3c31b811e62ec0167d43dd045d233dd19ce0f5256679101061783eca1684434a21fba2a2c0a900a9702560256c44f0377a15d430e8886b487be87c443f445a38fb2840123ecd15fe2fc942d10dce9146407e6454503d9918dc08f31c73285145c28890359840214d2fcc200924f631df446f10d6ddf6c22b81ea4accf024222bf84c1cb0ab59898541d267e867a467b30e290b800ce20339029ec6f140680068383ecd6f46246a08940b8e45730ccc5712ccc7677e6bf266e508fcf43842314c11bc06c206ff85929c558a179a98a2a1dae9c2009121488230209023281196434a1207080245c7a2a880aa4081b05d18bf807cdc314c11bcf73a86ee30bc45a38fcf986090e2c751c2429171e8c8e44952dde8870c2278036d232291916bfec06c7831481c6e178306572319c87180bab47cf23e6d1686c2f20ef08b47617943284777438384770a27862795e882970313c6ef487c20f990e061bde2b7e86f43f2e14f40a7e86e90cd70336029e814fcef1614860cdf07e1c376846f30bb873183df21b4c4ae52b42164806bd235ed4fbe8ce2033901a381a450da218dd09da86a03eca08008b8e61afa2638098c09ae12c7a2059175caff60800bc03426c211589bcc1070fd9438cd1c6c86c206c501c581c263fec1bb883ecd16861f6a17ec05ac07e310d2d0eb90d0e0ea10cce0da88dae43610363c0e100e3307192ab7840122429171e8c8e461b83d7543e08716471921b081b1e0d8306d7836b825f810a185ad413a219510cb87a94f0c9152f057e85da2ccf60af85395e4750c48599e3d4a1ffe0ffb039d03acc1dfa0f8b07d501fd01fe60f5b47fe23eed147e05ac218890c0d25728d7c467389f2117b82ccf457e37d2840122429153430194719a38d91c6e86c206c50363c0da806c4036d04bf216b50bb485f8c2e4470b30b851b1e0d8e25f90fff1667b057c15f80fdd617703f4d168638c51c6a2ef041ab48ce20340396b94e71587854581520152e10a1513c0dde80db4c2e40fcc2ab785c7a17d817e62eae1004890a43842384d1c2c86c206c50363c0da80db206c702419120e88da046e121a85c7a19191ffe0502028d014a012d4428745ee09f21136e8ce70689a56851a340d1f06be019c814f4069406b910a5c1ff6073a075983bf41f160faa03fa03fcc1ff88a43214c03eed0b5805f605f982ead0e108e13470b21b081b140d8f036a036c81b1c10a1097e049b8120ec08b07e9a233c1edc8a0f45338311864fd0a5a13ad09321484c1e5168e426f0603830180c4857e2851a8f0345fb0eeb87d922fd80fb007f8073e03e4e08243f0c1ef81abe45c7b09e1174c0ba702ea039c80ff8c24c210903ee982da05ac83d707cc07774272a000b73796f5240d9618c26fa84c48afc07e5426c8323256e814cf07c21214c2664491909308424416d1d3d424c2109107fd1cc705aa171e8c8e6127230dc0c380e7a03ae03ff919be0a431727a1c590d840d8306d78428484a0424c1f7b05ac097e2aca83a80398e125c2bfe109d080115fe3be82109109101f64c1f11f9709f707d923f2d0b5841ec6110b08c91a248d134671019c81a4606942119814002bf08b0f1415050c77bb04846110a34491a26868a4ad0a33880ce40ce7034001a101af40d0703570bf0412348892827f0400426c293bc136ea58f46239085d19ce0d2a155230f9868d0347c1a6c3c92150d41fe79f90a7a095ca56841af48d7c46bea93bc136e8ce20673833a84b1e868e069381a481a3620d155508500a0f9907d9e7e4bf25591e8ce70359233dc1a0606760675b96b87d922f7c44790646159637d283db0cdf781109be1c4a0c9fa088b09e845bc1e2a09d0fbf85c7a323917fc0bff03ac01ff119be0a4320cc8614820021211171c8646600a106686f8c38f609420898045043bb41dddaf01d615608bf530704b9c19ce044806970eee8102c98be4455821280848096f048d226d94b1e868046812e2a5178e0ce20339035680d5822b102e32c1b916ce0cc70511906bd836285ac05a907f083b6216a83b350684834a0e7e03b623afd1d9c876643b023b0d13f7010a0ea0417b20c1227eddd3c2e3d191c8bff0769a1ff119be0a43616b0b4282f10e23471321b081b140d8306d784bf02142957e0c8cc017092a814a012d4260e4bd6211282e3cb72e44ee014d02624139e0a2294cf832322d9c16d60c9f600b83cd982743caa152c0a9a12b2100e83a8104f81f8c0ecb47e5b04f414860cdf1e04227ec13ef057a15f807500765b05290a980a9304fd827dc1f8c3c8e45a10f239827a413e82bd213e71cd0fbf47e5aef7516862c270fc106c8036a037fc1c166f5e191c8d83436221b081b140e23071b1c0d85d5a3068fa64323911e704be1f8c3c8e45a1104f4827c0fbf45a181f811f968cdf0521bc328469400082d241398585904e41f968cdf54db0b4620998b24c321cb0a84af2bc978358233880cf416eb321d15340481a32b914bef432191c952f0a9b049b828fc1560485401b511b548dab43610361c1b140dca06eb837780e200dea0713013802a680cae452f8303c2a1af6320a504a3e1134c25a1ffe0ffd45f32337c781086b444fd819c81e66977a034a014a0505c2f700bf00bea05fb103ed1f96bc980765a2d587dfc2e3d191cc0be430c030dc0c380c3a061d81d700ca40ffe476baf2601facc0d0207121528214286d846c38377c1c0c0e0f206cb035a0695034914761560436a21b081bbc07020707103581fbe8b46057f405d85bf823cc1454b8aa167d07b8457f3cce897e22b7415b60d8346c321b081b0e0dff06e10377c1c0c0b26447b823f8167e24dc07efb01643dc4200912148c8e605522328119608ce03ac039f91d76902e5e4c01c211d4686c2036a037fc0e281f91456e9be387e302e390c8c902e43842384d1c2c86c206c50363c0da80db206c71023518640c33076b23ff518fe90a1097e1022c0d7486bc47b7a338819d40670068b2a7aa03e102247e5c24291476931679300766485084bf015fc405d5e7e02d18321287e65e5d85ce914763d9a16160ecb497e049b914760afe1e7e101b51654406f602ea643979761eca1ee4bcaf6f2304004242301841ee4b791468921a2919c40ce7033801a0019ef002680ba8b4607b3af2ecc874eed071ec22601e49a0c085a33ba883e522d280b440b4707d7a3e691486372842fa038490e14926e46c381b181bb40aff1b93a2a2813f609f71ae5214a079342429171e8a3c0637014d8804c87164717238bd0d840d8706c5036bc1bae0dde0384038cc49e4870006f502808603204d0051522ead08f4062802ad333385c7b00150c88b019431401c691c6c8d8706c50377c0dd80e13050102ead09a014520a5017ac5fffa60e8200212111af48d7c46bf2338819ce0676033d033980d0408be4973822fd3f82246a21f89fb571c309fa097fbffb91208c8a85292f7f8535372e8647237481c66d3ee49f408c24230220091214889a022704110413410010908a3ba048d22e29115615f01ab50c53051f8c8b8601865a85c721ac071320d4b05831058857f389285c72191918bc0630064fa30f45cf42e3960a0191a15368c8e450ba284918ac257314070fff0ed50b8f45f7017e85d5c19190b8c9233171705f806130184018440bea4b05100e4719a38d90d840d8a06e18384d5f7c27cc0fc407e4791d0fff1fb10fe791b0686c44d9921b081b14085f043f01b501c6c09035fb1a23cc19ac100e180c83db91ff40e73075903bf01f1407d407f383fc81ff88f1a45198255c13e60afe7e27080244852323925f8126e0a410241d215006d446d521b081b0e0dd706ef01c081b6e0ddc03800fd8d0a8c3f731fbc832b919960cca1fbb22cf111e408ef04798209912548a030509214291078058c6f710c8e465b032dc2ca4323919960cca0b41080245c7a32390ab40ab605d5a209911e43f6405018142918ac0b1b06572332c59ec31cd7ffcfd38d5f415887eb812fc09370241d4f18fc76171e8d8346c726cc90d840d8f02b601b501bfe0e160481a2ead166e0c57164d3f3d1f6e8fb8525f88438021e0360d4bf0928a03610b2d061300def070f0e1c815be855a4f6f08025f83849b8366409074a97842a0205c06d446d5236ad15c486c206c383628156c0dd70381038381bb80dea041322a6d11e4090a464722dfc7e2c0cae462b0bf102294168210048b8f42b102b1817568826462b950b86472334c199e1682080097e942250224c0890187c040b262f4420a1a6b1dddab959de8c2e3d191c92fc421c021f815bc0ada06c1a36190d888d8b46c721b081b0e0d8a03630363c0da80ddb06f3837080e1c0db2071b037681c2c09034ff1a23cc1406050a462b0315c195c8bab453903348199e515624dc1b320a97840b896b421f84a9437b102fe06cc82a5e24bf52dd09530545825780958095b0850a89e01b5e86d846d9236cd0db486c206c3836280d8c0d8f036a0376c1bde0dff07058388c0da00dc206e9838180e1c0e3c036201bb00dcc0e371f358120910be12fc11140e2600908bea344890244c0eac075a075d21d390e848cda05a5027cd7a74fa610a84207404f98391c1e140f17078d83c791e1e8b4a47dd3e8a420021211101e04080441811081cde0e76073da397d1c8e8a3705a532a59f3b2fa1c7d0c3eca1ee6f86e171c86465f3f22e681936064e07fba2d29ca5c3dec1f968cda05a5028dc5e90b88b1dda3bb883c503c281e2e0f1b078f21e181db40f0f466d02d29e0c451145c5423c811e608fb183e2280c55f80a124285212d01304097f04be031582dc80fc605c7a32391ffe0bab44df832b918de3e505f290f7a478d410d07beaf7f2171c86465f040f8450c1812dd45bb82cd816741f7e0591a134816cc0bdb45ee040b87c708b9b02e70325c19340e7603ad0f7fc78dc1e21080084845f098f89c7c4488120409812280eac0eba43a723a291d1e8cda051b82d29e5ec100109088883073da28dcbcdcf86c7c2c877a077d03ba91e048b4a5cb30f9f03e901f291f5e8b4a764b06465efda326dde043e49146e80f21ffe0ffa073983ac81df80f8a03ea03fc87bf63c6a1ffe0afc057f8f7d42476be0007dda15882b8498607d943ffc7bf6bde91ff5057424773ded07d923ffc0ac40ae248170fc785c7a3ffc166c0b37096e819a91f768bd215c50fff185e22d281ff892dd42ba02cd891dc2e3d191c8bfe05ff818000ba007fc47e92f6187a4c3dae446f0314c7b6e3dce436a236a91b5c86c206c38363c1bae0ddc07193d4184012240d120e88f21ee2a1b080d980ddb1800044084012360c1bae0826441d0dd591bb88ddd46c38363c1c5c0e030643a167059342a2c2142b77a06d7a36c90d840d8a06ed81bb1ea0c3d690a343cfc1e7881e617b188d8706d50377c1bcc06f40703038b87b3c07b65e57b60c8479831b8190ebd954545842856e6e8db25c398a02854da558112068a6e029b0236c11ba0b1e1a67b07c8401236f81b9e09d744eb220f04c3c293c0a900a871eb083d690a343cf11eb781ed911e60c6e1ebaa1b510d840dd706ef02809b9bc240d11b62fab436101b300e2cf53e6e6a3caf07a32de4517b82c8f461521ac11c468ce20361019e81ba43c99117d08de0629829687a788daf46d9252090d840d8a036601b501b7a0ddb038b01bb07a9e38ab05018a168401223cc18dc15604481a321d11ba0b1e0220210a810a60b3f428b2c284703c237818a60c874285231b8501c2429149e0a5a052d81e611254b7d204778240d1b568dae46c50363c1c4c0e3206152321d17b80c6e03db228c879e49f0e17b82c8f461521ac11ac686b243892338819ce067606c3819e81a060ceb06e7822fd72d6044604eb87988521b73a83662f439defc1b516eda86c20384372884012242911b608dd0495229b815368de746f521b081b140d830d62a36ac104c885325f70484429409f2112d40ce704dba5e6d19ee0d031afb95a19b0715a1820022e3914f40a7e095ca56842c900d7a46be235f519c40ce706750342c1a7c0d6317e48c330591e09b744db2bfad0b843cd64419812e05c062b4a08008b8e440b225dd109c0bba15a50a3f05218ec29e4c05fa50894044804498f3156f22bba845a33caf8200261f0102c898f04db2c099168c62f611e6240e13163026136d3791468921a2919c40ce7034001a300d200d2b06bd034d8137af28208008484468921a296c1c0ce20673856850ce00680067b82948fe244b9c117e8448420b04844299040bd13160a864529094e0cfa422a84f5416913da42e39136e89b644b7b0029e1109b685c722ec8580eb79b09b10afc1cb7815d0712437c6126a0b958785c8eee03bb01f307776928418540339c1e7c89f71e24aeee80f1085fc769b2077096d815e9082c11aa49d6246a10048b8f5e28026f1137692461e3221b081b0606e0196f0afb4104c84d4421002f6857141b501bfe0e0b0483a428512b604ac06d92c1f11b140dfd28c108de1e280afbd1b0686c44361036280da80db278950dc346e3a1b080d8c0daf036b04284483cf11113f809f704fd8eff83c44e2481ddc3c3145fb0fcb8709a49b0ab54370d1b8c8dc74361036280d8c07080719838980e30109b10f78c2a909f37b489420ee0919be3f2e1f6487761c493c1b85c72b66071242daf02e322e2d47c08ce2069f2da885c72320d6f28320a171c8aaf05d785889269263d89423ace88ba0e38dc5e4e5bc25082282765924ad16cc0e24849a82e5607750eeed25083bb506738eee8787c3ecd169e1f6a1486ed2615fc37c6117d0aff721b0c3e5ffb04d844eea13881386372e117530ab057f0df1c78fc5dfd1da40ed671250f17078d81d0815fc37c70f0510f04c1d044a09ef022f52fd297ad0cf50a3f06298c95d19168a8f71370670433a2592119c40cea06890349c4ae88d2641af06cc5de80d9a83c421f881e7c879447a9256e83d943ccd5bc21e9272de38f61dda0eeed19ceeeea0d8406c6038401c6087e41b08778e87082499076645a18ece875322d0c751caa6c5800afae13ee09fb77813bb209090b8e432322fe817f60bfd72db0d0324ff0a376f35052009b90f1b47fea28dd299c26a9da3c1ae9250435de0cf4867c4671033a80d000d5e02e32949c5c5cecac6f7e1f9a604cde4608008802424223f0c1cc607501da681e216f8c30ab045f222fd25ce12eb079f211200f288816584c0210c11560826448d21a0171528ce206ad0171916ce0fbf496ba2ad80b4c0ecb565b2c2b025f87ce60800848447e18ed340f10b0ab172b093506f8c12e7097583cf9117c88bf43ca21120102c88430455824690d008d024681ae2a519c406720673835680d5805c651588c1b916cc0b6707dfa4b5d0aec0cbf02d303b2d76aa1bd045178290c6f343f2e25f8a1ec109f0e2281f968f52451b8b24d82ec1f90769485201d970f7c75e930ac42d62b5083f10ec94766c8a9602900eb4d76723b3c1d9d23e3c75743ef21dc63aba1dd53b2c1d950ef603fb0ecb07dbcecbc764c8ef603fb0eb387dbc3f3d16aec95e1dc60f8f1d670f7a9d2cba67833d219f119c40cea06af25359d8cbb2487d5bb0785c72191975e88c32030d03ef175740ffd476b2b9006f981faa08008cdf0807238cd1c6c86c206c50370c0d880e131d862102873e63baa171cbb0845cd8e7cc7de4ec19721a1f2a73e60fbe4765288a0240089bc49768cb7857de2bed0793a3cf50f508f635bc3a14a0146c05322c9b077602002121175b08ecb443f0df1825d612e70b75822f9117e8448040b2210c1156091a4340233881ab405c6515881e511e7c8b6703f023efd16a46f42759c3eca6f983efe09682bed04c5168a8521014803b642d4dbdac3f2d6f401f82080084845d642df18117c92e77443040045c72205908900aaa045fa15a115ac867a5bdf8179019c40d3c158737cc1ddf0cda130504a1072de3ab4477f24ad820022e390c8cba591d1d8e99d18640c33030d02e4819263a680799ae9a917b83a94045f222fd72d6888f034023409102c8ce203390212c08480d5a06a981ab01664306e17170400433d233d919ee867c4671019c819ce0cea034001a301a78068606bb835784a6685c645c5a29ec14660a36076b23dbd74ea3a7a102d045a12a504844555016d80ad0a539123504004401825d85c80171e42db01fa9137cb869422b0262983bc9865745e31fa1384e95a60863974530ca2b5959b08cf7433e2338819ce0cea06b9835dc1abc3a4217170b8e45cb01721cea42e390c8cba3b1d1722f704c328ad6433d233dd0cf88ce20673833a81ae60d7706af02e2d74848c3206198c7e85c721919173cb8df05db831f9730c320e171c8a2f0290028e8147a0ec3476123b5860860b9e581b2986521e035de0800848445c721919455e8b9206498e870117c88bf422404b9c102c884b0455815a1123498b25d910400433d233d919ee867c4671019c819ce0cea034001a300d200d6e067d81a181aee0d5e04de894cd0b8c8a770519828d81dac8f6f425d0e7f4102c966942db0983046bc12111ffe05b61306024690fd488ab1c34a30580998bd9619ac0a96066f840394c1412840719a38d90d840d8a03660370c0d880e13181c0e5bc73c2b18f25db0b8e5ce022e58172e05c81cea01db1445032de04de2afbc2400abed730b0b8e432322f744c32856a5c61833d919ee867c42f3019c819ce0cea06b9035dc1abc0c7e46412171919648f2210048b8e45c7ae6994450076c476b03af0173cb97458218175810862619456b22ead10fe8cf745db8107019ce04dc46bb8267819068a331d87040045c72191965bc09bc55f7848010968098a15f685a28730ab97c420302e7960862619456b2b36171be0cf7433e22edc19c40ce70675035cc1aee0d5e063f2320d17168cc225d30f7247af23c081e6c8f4a4299014a00a30164d6f0f3974476e23b750ee08ede4299028cc0a50e58e08008b8e440b22e796086b5e20d60a2801ac70f2f5cab87a28242222fd250a8400445f222fd1156088f102d0a865616234cd1a6e869c4671033a80cec0680033e0357c257e2e2e5bc23787433d233d919c4067212c0a34789bc410015ab02dd8102d2de159850ff7466d2dec820022e390c8c8fff027b01530725a85cc05cd02fe817f60bfd064d819381fe489fc04fb827ec1e2e87a24797ab7845bce3787440b219e908ac0ce25ff30fff1c92a12c00ee40774077ea27f05c043b6e71e689fc04fb827ec72388646464f01de81f3ee38a090886465c8722918148e0524077103dcc121e0c9607852b34d5c1e8a8271693909420022e390a9c0a9e5d61389f1c7fa29e814fc0a821b970ad905c6407825ab40f06820022e3971e8896204b183b695d568bdc04d9a344925041a2a5c041e221ffe0efc07c501f501fce2e02078d227d809f80f4747992b7846f8cde1e16a6de961378a829137738c7171d2e020f150c8e45a7109a820022e39719c38d0456b215a919ce0abd055f033981ac6b5de0b8c8b8b42da02da97fec340c0d5cb86e1a7c86a046710339c0d000d7a03572e1a96cc02a9dc5643399201eb8a20800b8bc456b21ac10aac0ce2166c0816820022e3915ac856a42ab02aac102c8abf173d06704671ab08c19c4067206ad01ab1720c26785d5ce2882b44c178401429b85bf41a010d048ce2033b035681afc12b9171705e405cf22eb9138c3b9c1f4c0f0e44f9ae0287172511850bc17905cf42bfc7d9493dc5cf41550180c15e2180e0a5609c9067046732338819ce0d5a0681835f16cdc3e7dc38432391b0686c44361036280e380e360657214b8a0fc20090db08db246d9a361c1b1406c606e981b100dcc93fe1c26af902c6f0d9e036e137a86c506ec862b8315860943a9c0ef40fe207f503fbd5ad6a4e31f6d38664719ac13071b42429191cb824443f088a110de087706c1a36190d888d8b43610361c1b1406c606cd836d81b7a0dc306f3837e81bfe0e23038e0377c1c440db206ed037f809b890a11c1b22a1c0a6c0a6f0537032b912548b72046d824f1707208a658278543426242dfc613088a20b050a9b5c180e0b5202e89d3052fa55384852296c2086c1b2171e8a0202622289d0bc00bc2047e023cc11ee56fe10048b8f44dda370d0dc48dc646e3a1b081b0e0d8a03630360c1b5e0dfc0384036481b6e070006f5037ec1c4c06d608508558116ac0b4f05850e0041536b7ed5bef02ead12fa097e0a6f1ac5840122429191c8b7f0543829bc14dc0cae449522dc811b62f91449e211e0104c8450041e82c9d0cb80582606b0b8f454dadf781756b7e718379ac584012242911dc0478047d024a9104c849c055d08428485232396fae1ac55279223b80c7093b6191c852e052d832b90c70982619ae066c053d029f81504372e573f0b576f550ed2076b03afd1c7e12eb433d219f119c40cea0340035e9851414d9120419e90cf88ce2067501a001af40d5e5c35047012790b471d950b7f0b0537661bb68dd790a90ddd21c2c926e46c7836391144219810c4205a3abe205a6ecc57fa10be4bae24dc1ade0d9912ed9bb6b75e85ab95fe844b171586018188832d42d4d96bc205919c408ab2cf50b67445f09db137d0b8e56498830161408c8244db21771800c225c0a5424ca171c89b744db2a9e912ded82241ea321e2a4c43f214640eca57458f638200222fd117c888f592922781bbd043bd1c668e3743610363c1bce06da44e507164717a1b081b140daf06f5227285458428544f0527a171e8c8b46452314883dc1b511b5c86c206c781c201c660e32227f222846c1a1b111b1c86c206c50363c1c46868a270e090644790448c227a44fe0800898b022b20408401220dc083809034509223cc501c237814b637455b9421c211c2686c206c501b501bce0db23fc7090a4a9304930293c1161120722781b94043f1293c0e2f48509f9a85a3816881cc6dc9e18dc08f31455053217c5a262c2b4212b944db2be606be419e90cf88ce20675035e81a6e566e25182e3e090886465b25216b816bc077a07cf812200c90064a0767a3f390fd8b71703c5227cdb89c2fdc2a4c127b0a4f32aa84d5022dc6e0836cf428d028c81eac87b44629831b811e636a34643a2a2c14dcd9c6171eb6e645f7817d01756870847092384d0e148e16493721b081b0e0d8a03630363c0da80db606f3837fc0e380dc206e9838f01b640dcb071b037f81b1c10a16a431526087e2b74c293c07164717238bd214206c206c3836281b3e0dca06e9037d81c660e3b06df01bf00e180e3a06f5037ed9bb410011e84b6a745ee02f8c591e9526087e21ac10d64924c0a4f01c591c5c8e2f4671019d8214206c206c3836280cf40d2706ad01ae019d60dd706ee037a8117e88be45c52189066440456053f03d59102c896e020b0a0f9b400da8c0f6885326cd10c6e04798da310e2c8e2e4717a38c92e6086c206c3836281b1e0d8306d78375c1bbc0dfc0380037a81b5c10a105152d74c50142e3d190e8c8a4314017d017568e1249372361c1b840ddf127a051685c7a298c1516366803da229b818dc08f31b388d875190e8c8a471b218a00be8941e12148716471921b081b1e0daf06d7024a911b6240e131609b6598d034490d148d1746710339c0cec0cfd034601a401a560d73067b8350c08008b8e445fa22f908ac081644750223c105e0a2344de82b490c648bcb4fff0b8f59800d2a917b80bef02fa02ead0e108e124709a1c291c2c86c206c3836280d8c0d8f036a036d81b7a0dce06ed8379c1bf40dff070f0388c0e280716038e036ec1b840dd306ef837981c0c0e3c06d90372c1c6c0dda06ff0363869f4b5f41d970c8e4537831b8195c8c4e190f048442990262c6c18b58846892294819c4068013069538853382999b0242e3954f489b650f8833ad0990067603590b9e8242234490d148ce2067381a001aae0cf7035702469117e892f05be0b8a8449022f91284246a12148c8e4850849b9654c35210270093d06b048a4f05438d74c140435df4b722297c14bc0cae44952d63813e63c4e0f10b5d71aea23bc91dbaab645a71014c83b8414686a72b4e20f55359e6b9508024629823783fc60903458502148164c883a104d0a021ae123c991e7887ce47a72d3882b741ec26b7407aa479ba1e4169c427d347a5a14c8ad0c19196b4e177c03d023c7d136e979b5a7109f7c64528d124ad0a223c1124079c467105d8d14ce0602193f3588453d014c80a6835a00795ad388791425a85f78be9612148c8e452d0297c14bc0a020657224a96b1c07ce03d021ea96b10853207b3a23b97c7418d016fa08ef0643a240d163c2cfa080096480ad0826dd136c896e58030a9b45318d4c41404352a0b720d4d56acc0eda078321e091e0e85281ab4219e90cf88ce20675035e81a6e12b90543214600f088c6e04798a2b845f222b89644d57c6ab28f264bbc83d390a50051a5a1b040045c72258c1db88ede428d15a484852323916fe354a04952236c1206b4af447982dc80b70053a4609033480b04185a1004890a4647229cc11de04a8053702538195c8903462702374104c842a0881230086a6e8a32028d0f4b87a92c8a43ca43c4d1de407ce1a9707a08629823785f88321e0f54851a1a950be10795c20096456082644c38214813ac890343040236cb1442429191cb517054da29c80a700cae449522dc811b6d2be1004890a464722a1c3f5e0826441b820e81206b504058502c9916468642065d05b40195c892a460da4f384852323966d608ef0479826fc125489a7029809ee865743e681e248eef03b321f990b0810a10b9d227cc69c28a4f05438cff414040f53428d0d39566c20f2a44b501128bcdc3cfd69c42f821ecd08f35f1d0802464722a6d14c634c91a6782099106e041c0481a23bc11e6053a4501819400c680a12062d0c878401223c808540b3d459fa31b981e42429191c8a72029c014d8195c892a450183d99146433770401224291ea6b4ac079529450696409035a57a2148127424e4104d090a4236024d8b88c20093f6624f216e6be5a0a5015a14f870b7f1a4221c211c268e1655daa1b081b140d8f036a037e80e2c0db2071b036381916b49403b321f992142173a511332df8a930425d2d980c530789a3bc81d9c87ce060101ea9654c051a04f98c8a41e568608443d33081a1281f991e268ef2076721f3864ae924c0a53057f9444c09f31a38a428511fa08fb06d7a899c9274d115149e34690877a38bd1b140dfb05bfb2df8719a1c691c6c8e374aed81b081b0e0d8a06c783d9d1bfe0e0b038b0374c1c560dfd036d028c819168c8a48718570816140c530615231d90f548c0202f10c8a444780f2b495c818205f1622390f410b7f1a19a38cd2bb606c207b3a37e80e2c0a320645a438c18a60c2a43d52300864520f2b4304058285bf843bd0e2c8e2e4717a1b081b0e0d8a06d7836dc1c740dea06fd8cf242c14527866e290a116e98ce446740113f438b238b91c5e8e3249c3a1b081b0e0d8a06c7888981b940dd706fb01c080e200e3b0367036dc1b7c0dcf06ee0378c0df807000386038e81bd40dfb06d70138015ce33f459910fbf848523239150e0a5b02970cd6112548cae4477914e848522e3d191c8b7f07dfac95d0b04b3bc19e4a2a1c67ac0c2a4b6d0cf602b700cae430722dbc0a600c6b02f5088fc125488a3047782bed167e858e12070802420e098385c7a323961848cbc057b8302c15ec08db065722ead12068b23459b12dd8485232391536b3be06572334814e60c2a449522bdc0af8c1c216de0c4e4f170b8f4647218201854b3b1054da275964560cd204c3a2e7c30742429171e8c8e452f82978195c892a431a019a00c1815b8447782ead13a40bc2059f27e90481c38cd0e3486c206c381b500e2c0e220b9d2322d1914a22615a9a31ac0c6810822907338c4719a1b080e2c10fc1f7f113f438b238b91c5e938743610361c1b14222606cf837281ba40df6071d836f80df8070c071d037a81bf633761f7f08da609d0b7f192bacdac0b0489bf66a30766592ba43f11c5e8d8a06fdb35384852323966c28a870539014e0195c892a46270303c9bdc2429191c8a9b452f0297c1254a0f0195d17860471059484852323915368a5b029724e885bf822dd96fc2009171e8c8e59a02307c2db43332460d0306c17568cae455b814b816de0bc34fd8220f04c1c2e3d191c8c2a46058303817568cae4635829c80cd4a4fd4b1182df4459c5b5449547e5c5c7c11284c1ca20d4993819e919ecb31316f0833880ce40690035101ac01a940ae666150c530ff1a23785d160a872efd0b9e44e3026384d9c19c119d68ce2033b034480d642c8f136d30a8433d233d919c40672034001a881a940ae665e30af24a0f32fe86c1a1b1124f606c206c501f990e2c0e36227f0bf7197532c4820022e390c8c8578457922aa80aa80b6b040b22e79193e8993030509e282422541d115c0aaa0224024690b6c2bbe16fe32d703b32c95d24f61526087e238bd1b140dfb196c015d02c142009171e89bb44de2266c13344aee6550ca5a171eb2ca59602257810f613870d6f026ed1378956a0645a32290bd84bc6576a149e16e984284185c9186655f07e64767249ec445057fa656e8e13470b236281b1e0db206c704284445055aa293c2dd308508cabd1b069186036104208615488a02e749387036a244256e6c88a0214257ee1604303060d5222624dd0b8e44f9822f50cf48cf75608a338819ce0554035801a280d400b9e56478bb142b5492e465100802484b852982ba68c2a438b2c4fd0d840e330b8ca25f82d74209a10048b8f46472c9bc64b486c203840574d1c5c871846c381b181b7c0700070f8371c1378abef05df0304909888c4e065d820f808401652191c8b7f0b5b8303c191495d343842384d0d840d8a06e18379c1bf40db2071b026f1195c89d3066782a6d49f4160a0e2c319546270c8b986c022dc637e89aa04ab827cc63b831e147e183a7c12148c8e58f1a2bfc64388522052501498149c0e56077183dd81f060f8707c78247828a02f644765a16882a8e944b03e02c778185e8c2e4601058106452079243040c8ac2c5696022c510802441b24f597e4a14a012d40ce7067b834681a3e0d3606be022f941d492b90a1009be820021211582c2bb513ff030bd185c8c0206098438d631c07164361038cc20780f9703bb0c7f1110604420443039290e4c88bc433d233d919c4067203480347809e08a764fc70f7b18fc81f918fb42e390c8c8bfc5bdb07944225098390cf48cf6467ba33880ce40ce70348034785f928a77053d889e909cc896b04d58541c4f143b2d25f83eca1f860ecb47be15fe8711ac3407134200910be043418e423edd0ed0aa0406172a9590d8406d406f781c580ae48ae34645a2ad80b200826442d9f9198e28abac2bfc3b2a12148c8e45258149812440ca76221090a46472c6450b6005b2048f83288194c0f1658da2c649875cc68d632408025896030bd185c8c0b189fa1c210d840dc306fb81c58137896c3441e0157057d420096324312c0617a30b90ed0b195436101c201c54313f4b310209911ba5842171e8dc3070f165a9114076898c421e2144503b2e0908864642d702d7c0f2c844a4c1f3175160b0aed44ffc0c2f461725b310e2c8e2e438c252f80d840d870363038cc1b7c0dc7075f2afbd862c100112148c8e42910292c0a4c0e56074983b8c1eec0f8307c383e3c12440ca70785ac44112ae30f7457f8c3ac0f24852804f90c4b0185e8c2e46010304c627088660431020590ce08ce646710339c0d1c0d1a18a3a370d1b8e86c2036301c200e30438e137689bc44c5012d009cc84e44449096304df42e3d21c68bab438c22f580d8c0dc71377044a113d298395bc2067a467b233880ce40cef035803478624c3b1a1c468e264361036280e100e2a61c70400440122e3944f484e6425a025c812e609bc440b2541c173c8dc744218264c157e084f43630209908e406d6046e9f91840122e3d1ef4b0ed14ada30b90e108e1243610361c1bde071606ef838ac0ae48ae3464522ad80bd408264563010b810b6c3460d240d2a2be530f203d32314c57de97161917070855daa1b080f4c87162a7b27fe54c48f7a8b5b8322d1914b0db438421b081c4616b8185d0b8f46e3038bc13768c8a487e053b00bd831da56a692de25db0ce247c10d8346c721b081b1e0e23038b03858a6ec289c63b41b081b140708071790fc820022e39591e21f104dba9b584db4225d7d2c2e3d2e3292392c711218191d08024485211981cfc944b1d1d0aff5c05090a4647216c016c60f574629ae1385c7a323917fc0fdc43db2185118dc0e26571a8c8a8521acb7857f0578c614e5bae15fc5bae0cf4867c4671033a80d000d5e5b370d8f0de10d6306bbb09984af02d586108230a49a8226016498c8383622875125bc200916ac3084046121181089c308b42160215808b01e8815c7080244852209960f8a4b744a502a58ba2436891b4686c206c50360d4c2c3ffc13bab07a13bf08024865890a85350c16857eadf28431a55b824223ffc0d00069006b702469182c960e11b624f211bcbe460908894316f904dc42840a2795fa892e460c486c206d10388c57f89e8c25850daf07198aff14ab24b0a0838261a171c864643402340d0d048ce20673819d80d740d6306bf0320919068c3f608d0c0e5fd9052e0627850a8361036281b8606c4111409bb852d904386210327d0c5c2e7a171c85f005ee8b9e8519828d80f7092a61ebb090a46472334c095014ea171e8beb606305f060310b8f430b230bd17a40bf2175707084709a38590d840d8a06c7836881b640d8e125cabfc8323234491a2c8ce20675035e80d780c8346412317c18c40c9f461ea5b297e30c8e85c72191919068c824621030fc18be0c624f3d0400424221188118e0e8743a3225a8136e959a14150b8e432322fe817fa2ff41e5f098e173d0bce173d041c142f09a30a2d18b21ab504844323216f016f4496608008670034802059098c277e0f5896e216f5298684dbc1381125486e643630db38297254285c729f205fc62fe505cf2bdcc4bbc10014cf62e3a0800a23c44b7259f846f0337c18a60b570593237fd0e008e024701a1b081b0e06c606c78375c1b540e2e06df8377412068c8744c302859144c280e1ac62c8f4f910528150d0cdd066d8cae854da14290a24280e0908893f04a1012885ed617120908864653e429f4d5ef88ce706892344d2bf08d1f0671019c80cb004e6469181a50092c938212148daf06eb8377812548a024aa9048457cf8b23c4f90a7d34673af7e824221ac11ac68ce20673834cc1a06435a19ce0d63591f08a212b327ec109d8846c5bd310a109010d8a06e589bf86e10377c49e8289e0a64098b054325684136c8d335270ac8f93e9a14a0ad0c14c8131615a1136d0b6a12650d03086a95a18242219194f90a7df06738327d1a060d3605352792820022e391a2c0d4204db226dd179e083315a70484432322e0816d405b40b73091a827807a485c7219195e708cd6066f8bd55173605ce06190325c0eb40b9205cb03ff5146eb936171c864657a72173017340c9b03ab2dec97a4228dc1fde0faf075d03c096ddc1001171caf3f42a702a781f3e0faf42b4217c9152cbcf11d4e077a5be52f3a473fae5996dda92b475d410010908aeb844090204c1186046204630231c08c8048a071f03a4c0ea80756075701d681d6c080b0243024381cfaae3305c7219195e000ea257818bbf10b900be316542bafd0aa80ad646710339c58220d43468781ac01af40d32069b01ab80cec05c6468b82dac136e89b6530709c8c64fc28bc146e2ebc1d75260c45b382a9c20a6356e495a0eba45218bbb517be2c8f435823589459a0ce20339034f81a7a0ac31764056885c72bb751a7c86a046a1a338819ce0676067901ac019ee0d1705cf226d9131c08af117d0b8e456b215a915782ec84671034ac0d600b9e455e82f3c0bcc075244db228880d148e8f46738bb110d5c0b771717067a06ad094b445fc2f3c4db42d4c18dc08f302d0283d864542e390d1406a0594b0a32028d03a3d5d161d1a08008b8e5755a1538153c0f9f03e903eac0ad08d3e4671035e825724a1208008b8e572721c881d040ee303bd03bd81df40efb077f03bfc100e05ca172ca31dc5cc28a2f0541028c80a340770475e23b795d160eef53062b9bd1ab686721138a35c9731c200912148b5706298237824f60c8b438b238b91c6486c206c38363c1b5e0dfc06ee01c001b5c10a10481a23b811e60478049522c28104c8a5b0bc30b26930622d9c154e0d5b46af219c819d40cfb06a7819f0162c92e708d50646432c0c4a905d234490d148ce2067381a001af406ae5a770f02451b882e91a24868a46710339c0d000d7a03572d9b85218c8683f22d75971f010010be40c8352d901ae90d788ce20675019c01a842dcc102d0b7c1717260c48a4adeb8200217c81906a5b204db21af1109c0cea06a1056a86c50e2f85732d018541029e814fc12b94ad0835e91af88ce20673834f81ac6b8220ce08ce646710339c1ab40d7c02e32b6545c5c1ac11ac68ce20673835681af805c645c5a12110c8c85bc05bd128e8935251c8645a16491c5c8d870e0106704675a33880cec0d12069f01ac8171cac8f1654026d90ad48bcf173d040056a28b7cd59e62d6b46ad21ab91abc8ce20673833a80ce006a0033e0b35440b4b6fc2004b6ed59e62d6b46ad293856d7cb7183d1498296b3c2a9d612425a907542e3d17842aee13f60f2f44b58223c117e93b51395048443382339919c40ce7033d0340c117e9286117d0400434501a80136c884e0ad50e23471321b081b140e33071782d4c89fc1001146e05f2056b220cc4dbc14c93ffc5bad275c9507445702aa9072410015a8a2d0a040b233995b2c982a5b302c8f16d78b6d50d00adb25b112d9b56d2a35e915540ce2069f0ad685c7235690d5c8ce20673819c00d4024f7056b215505cf410015b368d7a46be2338819ce0d12069f033985b26205a09088646495ca25786b1a898119ce5c6a090891680c8d040045c722b590ad48abf0427026d913668a8205dd089805cf41001171c86804681a338819ce0d12069f033981ac60816564782b590ad48abf04272cda85570ad685cf22ab840b4b5690ce08ce646710339c1ab40d7c16b5898290fc44ae60908864642d702d785c3c10010c8c8c9b07fba3368146e05f2130ca4a105ab00cf742b52986c40b4b4315a96b5160800ad50045fa5e6d19ee8833067381a8056b41001105c082f04dba937856b4839519ec867206a501120155495025a72acf31647a1ac11ac68ce20673835681a060d7c095c894dc2e341001090886465695216b816bc0b8743572357919ce0cea0350019f015ac882f117f040045c72b461150426194942019e919eeac1142b52338819ce0aae041981ac00d140b9e45e789b382002b44d5822882f0419979b8200222fd4c32882e053d029f82b4226de0800ad05102d2cff166c233880d600d7a59cd2cec567981f8967fc14184bbc224c0b6c2bca0908ac8f43582358d420a8ce20673819e81ab40d7c045fa4ae528b412110c8c85ae05af03f88170ea590591f2cd8467101ac01af40fc203f101001171c92b9130ca4a1019eeac1142b52339c109c0abf034502e79177426ce0800867a069f022f9109615aa13ee09fb079d2b308791c16b0598692fc46c1a1b111b1c86c206c50363c0e2c0e36070b2ab79564aac582002b2ec102cac03444783479209622fe098c0456045f25b6c4eec16b161542d5825f815ca1b1c901357eb0cda0543234cd1a6c8ce2067381ac00d140d77164920c085c7234481a7c09b745dd0ad68200227dc13f60f3a4791a9f214fa68ce70689233dc1a3e0ce2045f2b00c0ce00456102d151b171d0b8e52cf21770641cb0245c74100116ce0aa7162cab08c58f28ce2069f035381ab406b802b422b59170e8abe05f182cac102c8b1242c42234c62542e390d4406b0163482e7917c60ad6469fa350d0ce4067606a50345c136e8ae605db0aee820022f7c49ee8abd069fa350d58308672033b026481a940d17040b226dd105c0ae615df0b8e561c233880ce00d4b035804b6858860b9e45ef893dd1a7e8d434339019d81a9e0d72068b82c490b1089b742820c4a85c722f8c15ac8d3f46a1a19c80cec0d4f068b816210bb826de171c8d3e06ad015a115ac8b8742f202f8c173c8d62433901ab05be42a194068171a25f8abae1b5e0dae44c30c6e0645284f8b9842d9c2c442e390ce08ceb4671019d81a7c06b2160c82e7917c6949617be8b3a136ca4de0ad52bb513ff030b9205696ed2d990b8e433d233dd19c40ce7035801a8015ac8be305ef8b9e85c7212d8136e8bae09c9096b044789c78263081687e5a16b0765c4a855f7c223c273420091214a4fa095f0230908c0a61d12550d83436221b081b140e23071b12c289002a0a44de420092a9e2e3e579eabe615f223ae9148639f61cf68a431c7f2be2553e0f9295efa3c091484ad9257b60ed203b6228f15ab4290c14760fd747fe83fdc1ee492b94ad9035e91afc8ce2033b2bc295e003f5d1f240e7b075d03ff41fee12b946bd235f919c40676033d035680d04ae725688ab5015a90398c576a2b994461838f40e940eaf075babb495748c8e895ca35e91afc8ce2033b019e81ab4068215d50ae703b344bf157383a8e185e8e234713246340d840d8a1291838cc1c5eaade117e888f044920cd85b382bf847742e1e25f812a115be21c591c5e86c206c5038cc1c4c0c2e4617a40ac20780c02057f03dec56c82b81074f81f900fc412b94980a578c3b041001090888870399298487254322d19148c3c062d8ad4d1c4686c207198aadc55502b6115b721ca81dc4ad62080084844761aad9056b088830221039bc1cec15b211750efa077f0568505d410010908846204630231c1d1e87464288259f028341d881da40ec3476b056c94bfcac845c7c1cb01d2ca2a2171e8d8346c7297e10d840d8f071181c581c2c0c2e4645aac7c64542429171e8c8e5575a148814940a4b0293039580e580e93074b03b8c1f0e0f8f06518329c2572964806bda35f10ce40ce7034b01a481d8cab1e156c02e3d19168c8a5566a37c91b140e260617230bd17a684fe10048b8f4384238491c2c86c206c38363c1b860ddb06f781c500e2c0ddf0715836380ae48ae34645a3229177e0bd7062d831690a0409ff157803c2d55f20f5f557e02099085c085b144f0802421002370509410011004850c050fa31d9131e0ac6040b2209c41342009240089bc44be010b84134323955ba87084709a1b081b140e23038b038d8185c8c2f4645a32290cb841a6171eaab34361038cc55a48e2f438c236280d8c0e2606f991ea8645a322921362acd4b120c2e85c7a15c955582b8e557c200a100487084709a47c88edc2009556686c206d7838cc21422ab7438c238c9233a86c606c7837cc1b5c463e171e8c8e4645aaaa864542e3d1bde071602b922b8d19168c8a45df82f5c5d5c3148189e43a6171e8c8e4635018d887a4283d131e08d3102d0b8e44b5056e84ae889be05d720ea858586af91f2e048443232a9ed0a440524072b81d281f040f9242d50a9f854f827fe0617230bd2d988c02038b21b080e100e33081583c8d0894260e49da89cb842f8a77114861d8a0fc4a9d6080089b644dba263c12dc205a54d688c3071f03a4c0ea80eba42d5039f5148629ce2bfd2a02442f83f2d191c85aa1528a39ac1cdc0eab077b01fd819442a040b24030b9185eaa52152b21b085456177f1e2d0d8303840438d2608a5ba14861da20800848455202220808840886071e839581cec2a04095ca35e91af68ce2033901a381a44a65a12148c8e550f21cb01d2c0ee307c7824881946164815020a8cd14863b1a5462177f1e170c2e4617aa8ad0d840d830384295b840122e3d1b860def070f026f1137693420571a2ef817ac042e080b8c1284012a8584ffc0c2e4b662a695081c081e53b90a430521028fc1dac040045c724ae52c900d7a46710349c0d702a0544b1012c80b9416cd1dbd177f1d7d0e234fda298984012242953c888ca046701248124c048e075da16a853ec8a431cfd0c8e45bf89ff8185c8c2f4b6621c591c5c86c206c381c201c660700038304b082db40592465d8b7694e6a1cf01f1e07f607fea16a853a029d1094909ff8185c96cc438b21c610d8406c6037b01c201be6a41e14863b5a1dac8a43094912fc848524ae52b420d7a46bda35f11afa8d7e4671019c819ce0cea033b019e80d1c0d3a0352034881aa606a6068d8351c0d040b0614cda249c09280e7c42d50a6984ffc0c2e4b6621c590d8407080719840ac4c1c392e14861c82171e8716438c21b080d8c06f60384037cc15c6948751b3040042422a60d1106044211750c8e4617230bd18260c02027809f8c0e4c8e4a460d8303c0c0c21dc195d0e23471321b081b14070806f9296e94bda3f2d148420ba14bea2bf8973c2bf841ca8336520a893d148b8a5bd0e1086c2071181c58185c8fcb42d503df0b664a5b47e5c4b30401416a852ce0c2e54ada438d41ea360e1c4ca7fe46c5038bc191494ec087e0316c1ebe87c0447382de82cc42429171e8c8e4617230bd21c687164717238bd0e3086c206c3836280d8c0daf06eb837780de406f606fe01c081c1c07100719836981b7c0ddc03800387c1b780dea06f98a41d50ea12a1097f84bf0253c16da0815840f01254a92c43280334818248bbd2dab080245c7a323916fe0cae45bf0183919760c0a05e982f580bd4223f04132261810a424d602d00280816140a2b506d0c8e465301fe10b5428d406172a41821c68716438c21b080d8c0d83037b037cc518828dc171f28f8100508024242232391234892b1461a3bd8194c07f842d50a350185ca8e74384238590d840d8f036a037bc0e2c0d8e0645a1da125f805724571a2ad80b200826442d848285c7a438d0e2c8718436101b181b0606f606f98497451b00ae3491884b580bd42b2a254212fc078b22bf90b342e3d1c468e264361036281b0607080715037c81c5e10fc0a760322918ec8bd70571a4bf03b442429171e8c8e541703f2d0b5428724525814981dc60ca31453a388d1c4c86c206c50360c0e100e2a06f9038bc21f814ec0645231d917ae0ae3497e0ec68617230bd18260c02144aa1c211c2c86c206c7837bc1b1c0ec6497e015c9154c0afe0449849742bd4438d0e2c8e2e438c21b081b0e06c606c1837781c3e0dc706f98a1d424ba28820785a959c254212f94fc90b8f541a81e49137a0606081a02ead1e768bd305eb027790a28098b1ebf0b8f45590302d2b4c2429171e8c8e494909ff8185c8c2f4b6621c591c5c8e2f438c21b081b0e0d8a0363036bc1bae06f206fe01c080e1007100719836981b7c0ddc0380037a81be6092a4815840f02db40cae43072543419780cbb05e982f580bd416de056fa2b8d156c20d3097e02618507a0a9b528e0129141d4242914dc04a805018168014260b0a0b37859285c729f21112e0ae6027322bcd17644e22191c8ca703280a055504a3f2e10048b8f44be025f495442e3d0b5427fe1069830b9185e860c0b6621c590e3086c2036301c201be60bab45de8572905d09fed4c1c09bd07e5a24290b5427fe06172304c183616cc438b21b081b5e07080719824a9205627f6078fa3c891316277a211614a648c6a523878f216a825240ebe52bb95fe8635032290e2c8e2e4717a1b081b0e0d8a0370037780e040708071d8387c1c4c27d10961030bd29b8304a080084844441822184e5c2e391af48d7c46710339c1a240d6313e4226d9136e872644c7138f84dba12d93e7c2df408f454c608008b8e44dba26d912d6098e026327bb867301a281ac609b7425b27b9820022e39136e89b644b5812d80990098f12d28b9e860d84f485c7296985cf436f41bb60986142f064653aba96a84ec0279f505d234490d148d1646710339c19d40d7a035701af019048c83461f0327d19840b670b890e9f4f350b9e464fa358d19ce35f21f2e9e2a09088d5a46afa33880cec0680034e04f2048d412110c8c84a20535857042e2454686ee4303865f4100109088b8e53bfa98bc136ca62a45e70220c0884272519050400424222e390c8ca5b205cf226dd136c86b046b12358d12d40ce203390339c0d7406880691035f019048c83461f0327d19860660062f897c5088408860405013c04cbc2e39173605ce073b01d68172c25b204dba25a92f8c2e390c8ca6d2139ea2e6c1864061a073b01d6817240b961299a96c80d748d7646bba26dd19c40672067381a000d0c0d4f069b01ab816ce99de0800848453962118808c80806138da35d90d788672067501a181a9e0d1604dba9c7016ce2c4e08008484538ca220c08840402138da35dd19ce9636171c8b9e44b7814b0150c8a6a05338997831021528641a188134f42e394d7c27104671034480d7409b6464122f39336419190ce0068006a581ac01af426ee13830320d4da8931a08008d7646bba1af10ce40ce706750353c0d5c0d1602e2226dd136ca6f6040b2264932c410010c8c8418041982c49162c8b07461f1054820021211171c864645b5016d012348c9f453589b511aec8d77435e219c819ce0cea034c034d81a2c0a8644dba26d90a58896f04b70967c5cf432090c5c99b20c8c8efe105d234491a26868a468b233880ce40ce70675035e80d300d36035701af019048c83461f0310d340c100109088b8e4323215380aa00fab020202e4c4d3c86ba46bb235dd0d788ce203390339c19d4068006bd01a181a9e0d36068b026dd12ee8c4302c521621125c0a0602da265a83232320919068c3e062189a3012ee09b746892344d0d148ce203390339c1af40698069b01ab9340c19191a1686864687233880ce40ce706bd01a681ab60d32064fa330c19840a8642e222da829642ee809700ad3442708168200212110b888b1342c4220c812ee88d205030246909442a1a09088b8e43232320d4c7a8620061f0310c16d40b9e43582358d19c40ce70697834cc1a060d7c41d3091a50730c9f824222e3916ce263d435d235d90d788ce20339033a80d4406b0067d835281a9e0d16057302e79136e896f031002ee8176c04b8058b22bcd092c11aa171c864646412320d0c400c3e05cf21ac11ac68ce20673835681af812320b890d165313233a8187c06bc19070b8e44db29699179c8a7e0c8c8d12468b2338819d40d7a035e0327d0c5c320a11360458104d084e2f3313b41a270aff4aaf0db2436d236281b1e0e13071ba60685b38112815fc21c9057f12eb8457091a85b382bf42e342bfd141424291b5e10434a39102e25850dca06e91f74840122a48201c8e33471b21b081b140ddb03620285d11b8209a1b068d8e43610363c1c460e1608170c2f820021211171c864652d9026dd136c896b12e5a33881a660d5a035d094cc19048c8345cf230f81ac48d634359219c819ce067606850340c1af80ceb064fa205919860cc2021302128150c85c444a30126048d41001171c86464338035481aae06b0040b22e79109c04260619030cc0c340c931299a2cc81aee8ce703570121116ce05c452b92242c5be42e391a248d164671033a80d6006bc12998b9e8310012d81906a55a136f25a2080106b2440b219d8675c26dd136c896b04c9081685c721f080f8c13934699a34d919c40ce7035801a281aee0b9e44db22f38641493846ad42e391ffe83ba19ee22ea09088ce34673219c819ce0d22068182469115c053413c52524171f0484434001a4012348534045704f08323235e81b040664193f0edb0743130185350c9f87ffa0f485378cae835d235d919c4067206a5833ec1a9e253c02350b1385d5a17a856fc4a84976c228849e45dfcb80c38d91b1406c4097e046488e8446488f242d281d948a3e0f510867102d114b1a2d0e2746c786d28942015a94a582b5a11dc28aa191c8d83436221b081b140e23071b040906154372c2704388d1c4c86c206c50360c1b5e0dab111412fa85b7941f8d6f09bc85c72191917f40bfc0af10b8e432321868583c2de8561c24f848d433dc0d5c49f20b8ca52f17170b8e4323230c81866190216d405b4477f0aea0b8d04005141022f94a4c22fe191e305a16d441161096945e0aa82b5a175687084709a1b081b140e23071b0403830b4375c1bbc0516451721470501420bc40b424bc2e34376c50bc2e3d191c8606060782ead0e108e134361036281bce0e3608070428c6574552c5d5c24291b5e1f4d04012360c1b940dd20413226fcb11c37281ba409bf13d5090a44ad012b84954100115fa8a56083813aa49b0200a094c19aa1bae0dde05010514827c025a8b94c24a90a6032ba14a405b6044b09328495232b90c680b7d0cd5041c09d90d5a51e3a338835841400505428dc75f4345d0cec350e10048a2a4515a14d810a6269a15fa3eca14b60470142f06ba51f28d77832322d9c0b8c8d5a43572338819ce0d7a06bb832091906862e061f0c9f848325388821c1c211c2c86c206c7953a85c7a323917fc0bff1857087b043e8eca8401210e8aa44360d0d888d8e4361036281b1e0e23071b03858815c6b784ddc100109088b8e432328ed51654248a44078102011060442045da19e919ec8cf7433e233880ce40ce7067501ac01af40d720350035dc1abc229102e322e2d173c8b6705b582f74193e8cc248550400424222e3947dc881204098202c121c246505c5a35690d5c8d5e46710339c19d40cf2034601a400d6006a006bb819f0452212eb05cf226f417ba056a45e78179817960c82453f829dc117c89de115f0b8e4323291280b8c8d5a46ada1ab919c4067206738355c0d600d720350035dc45220b9e45ee815a915ac85e605538320918fc8b7c451b0323c625c2e3916ce0b6b120ea155015d4243b45ee82e790d608d624671019c80cf40cf346a10b8e5211015a948660b9e46b1219c81a7a2b0e171c85e61214a33d919ee86720673835c81aee23c9190508bf445da29fc13de0c824457a854c35d41a81454a8ce7053f833dc45fc2e390c8ca3f8056b28a951a7c8d3f43502350914fe0a770519828dc146c0ce203390339c19d40cf2068781a300d200d7a06b9033dc0d780c9f4975822f91984066204de822bd18fc89de4625a17204cb42e3917ba05f005cf21ac11ac48ce20339034f81a7a8eee08008b8e513008f790a9c0a9e02b4234f90d408ce2067381ab80b8c8b8b42db02dad1dfc2e390eec23c702e322e2d16ce05b605b588efd19c40d3e035c01ae845220b9e45ee82b590ad48aaa02f308a9118fc8a361897040045c7235690d5c8ce20673819c00d408a62090886464340035e88b342b0c2b441211117e88be44498250c48d48ec845b0a3a51d79040045c722038101e04080733a8b18459a229105cf28a3d17ba0aa715ad0400424222e390c8c8fff116c210280960096204b1812c80e440e7f074103b8c1dce0ef6077d83bf11dfe0807020301728172e0ef2516308ac51ab48d5b43572357919c406720673833a819e40cfd034001a881a960d5206b7035e81b040cfb034a035281a9e06b6036001a281aee067c097583b7113f6231645ee017c81db4852011aa08d6516ce05b605b582c1812348c9f4535831780cc88598449f0305d13de22fa464c233f455381598160c8d3609088b7a048d2224c117e88bb44f788af824221919165c8b2f4631831780c780474449f0327d117c88bb453e02bac32d419191ffe0ae6057722bbd180406044223019601966064045058318c1dbc8770452d012f009d88dce46e7a1b081b0e0d830371088a09534121114fe0a36063e031f4117e88be4449811a812348b7a049f02ccd0b308566058b0b0682422191915ac8aa70777a2c1845c62301453f829ec117e88be444982bac12348b7a049f0166118bc0c7b032d0c9f83232323919048c83426d0318c18bc0c3c076d21dc1193e85200657830fc1dbc88de052d012f0142e8ddb46ee21b081b0e0daf071981bd02142100e0657229bc54dc12110c8c85b605b582ba824be091a464fa22ed127c0c5e0b31040045c728af110260752516308a44459a0b9e45ee82af42b5419190d608d6346710339c1ab40d7c457f0646469f21a8119c40ce706bd01ab80b8c8b8b45b59054913008abd08008b8e42a702a780f9c856843502339c0d5c05c6492f8b8b85c728a7114fe227b05cf22f74454a056a456b22aa91524893832341001171c8abf02f30205919048670467106ba820022e3945041284114882e7917ba056a456b22afc1554205a0aa805f015ad0b8e45cf22f74157a063002b5234f90d408ce20673857210d5c0b6b0b8d067046732338819ce067a06ad0340c93ec155112944bad0894884e0e108e134361036281bce0db208508a9b820022e3916ce0aa708a9a1719153e0ae646ad23388351438cd1c6e86c206c781b500db410a112070484432321ac11ac68ce20673835681a060d7c02e322e2d0b6c0b6b22cd0b7f44290646466d017c015ac8d3e43502350919c40ce70675035e80d5c06bc02e322e2d19048b6b246520f51bbd1fa610050802441b820e82ca42e391af4a2231af908024485288b8104c8837041d0240d2476891b2bd9044a2c390ae615dd08024485221482e288903429c10738401221dcfd1c200910d60873104d0ce20673834481ac621f1173d0b7f0845830b944308e2f46c521ed85bf887bd0e1086c206fd0582833d233d919c406720346034789d9c1001171c92eb4225019e919ec8cf74671019c819ce0670034601a880d600d1e06a501a28137c0ae604e52272d2fa0057844b5829ec173c8ace0bdf081685f1a0da85218c8b86472290c831c37ec2c144bf11b0686c446c721b081b140d8f0711838d81c2c100e081e030b915fc0adc108521d385c7a38cd1c6c86c206c50388c1c261030185d16c4201d0400424223f08438e888302210221c0e6488bb45b3833d9209a2bca4278218742a1029f013e609f210d7064981d7c92a146c1a1b111b1c86c206c50363c1c460716071b038582078218607cb83efd0eec8676433e1384475f24a8514840d83436223639211606c206c50363c0e2c0e36070b2186843f08544b9e42d9c0b8c8d5a46ada33880ce406b006bd01b000ec40ed6076902e390c8c8c8e43b623afd181e1ad0465721788197e508e3afe861614844a5a1f7ea181074f82d9d0bf416901d96a1511f97077607cb81f880908a16950a883dec0fc8078847e5a33680b8c8d5a46af24e7919c40cea034005bd50cf808ab29f907e407bd81e2142b28cd70336029e814fc0a82095ca35e919c4067a045fa1120112683360b8c8d5a508a24e7919c408ab2deb0ce219e50c4312ef12fc45218360d0d888d8e484581b081b140d8f038b038d81c2c81d60e108e134361036280e2c0e362f070bbc175712fc4521917d84012242916fe0cd6066f8151815240a9a066f04039183c0e33438d238d91c6e86c206c3836281b1e0db607058374c0d8806da02dd05c5025f812a1041324e10106e0836049e024a9127a0e9f105b884500b8c8b671f7f048446ad2357919c40cea0340019f0117e889303b1091a907ba388d0d840d83097e0ecb8200212110d608d6343592338819ce0676033d0340c19d608be448d222ac40b482d8765c1c090d841c5a1a240d670b9482f984dbc2df418364c16173c8be64358233886b3c14a027242469193e852c05358a86822408bf8242219e919ec8ce2033901a001a94091a42bc224bc577425bc4dbc2dac2dca246a12de20d1426c228682804290825244a86171c896f0505a2ebc4dbc100109088646464fa59201af48d7e440b233880cec067a03410698445f42e392f7626de16d6196a0cf48ce206ab8b7c820022e3912c67fc613e61e22171e8c8e45bf821f8087012fc443e0360d1b0c86c446c5a36390d840d8706c501b181b1e06d406f10379c1bfe0e0b070f01c500e2c06d006e10374c1c0c070e071e036c81b960e3606ff038582142100e081e030b915f80ada103982c2840ea207a0657229c840fe8b76446d85b41164c8a3e05de062c85c7a2c8916468bbc046f062c8647232ec0cb82c8a187e0a530cb50a43252d09f30f150b8f4647280ac195c8cbf053907f8c3f7e8a2f051d823f814861f7642f102e7c25ba862c05bb8165116cc204845418150814f80b8a46ad2356d19c406720358035e80d80204904f982e390c8c8f0a03c301e281e3c8f17078d942384f98eda9020a3b880ef40efa07812336812ae807e1f8480fa102c896e09b109571019212110c8c8a46052383e4919b40b8a45432357d0cec1a7240608cda1f970b8e500fa17301cde07563fbb090a45c7a323918140cbb032e0303c1756859444df8236c3e9a7dfa0800848445c722e3d191c8cae453907f8c3f7e8a2f051d823f814861f7642f102e7c25ba8c6f031602ddc17b6859444c502d9817148d5a46ada1ab91abc8ce203390339c19d40d0f035801a501a94068a06bb819f0117c84420ff887fb50a9c0a9f15dd040045c72258809b03b6a0800848445c727f7508c4074243ad0202c1d7498bf0e8d090a451f0237815368903452d916182002121112148b8f4fdfa28ec11fc1f7645cf84b750c580b7705be8165112548b66049582e291ab48d5e4671033a80ce00680033e02469117c88bf44558112040b42e3d15369fb945de018182daa298a171e8bab46092273cfbf4552c71b41b086c1c20d812068852104d0ae715f7080246472214c0850171444f3a306c137e8a5f195d0853021409e7858d0afb843788268647236bc1c6610a1097da32b91b568a7206c5037a854dc363c71bc40c1191c8c0b06152306c9bf41590f3fc12090a94240a156c08dd0571215c912049f73092022cdc164c8b2345b9062c84f5a13d1116689bf447781818f4542429171e84f444f5217b01166894f047785a08d680269c137e13d212148b8f446e82409166e123b459322c8d0bc0093a2bf508024a9b06f281004890a45c7a32391b060daf071982099214212fb455b0237422c00daa46d5a2b891b0e0d8a02b101c001bd40bab4bcc2306c21b832ba0a7024aa191c8b7f036a038781c461e9b024124bed120c8c2a4609216380db084ac03280361c1c0c0e0f05bf0b3d85c7a32391bde86f846f9a5d310d840d87036301528152c05440547028ec1b060d9f06d7836e80dc00dca06e901c080e100e2a0719838ec1b240e3a036b07c49158c08f20f44222c83cfe10fe05d5a32b918145d5e1004890a441322ad811ba09024477822cc12549f0544dfa6fc0113e210a13ce95bb2c41134246f7a5d310d840a96038414908290174c82ba064383dee8a3603f21edb85c7a3ffc1eb40f5d07ada3d3c1dbe07a6039401ea91d1c0ec247a9a3cdd1e0e8f5703d4227f00a4005fc043f049b82a5e1ade0f58248011378897e362d1e254413879881f861abe47d927af8765c200912148b8f464722dfc0ab40bab460d02f6d13d68c6f042b022c8195c8b7e04952303c167a8b72061522c6c27601c4a3b001b2c03c4214801ef81ba5077703f281f8c07e0473185d3035bc0fbf4401249b8248c6cce171e8562056b82cdc17569bde42f00b26848522e3d15c4855a02c702ead167e8b3d460d017b0129e27ae191c86d4071184bed09048c2a436c21b690b1c0c0f06c38363c1c0c0e370ec08b3f871ba363c36d430a92a2e240a12148def46f9a1b080d8c0daf036b024a911b6240a13440c1a2f2b090a464721c211c248e1343610361c1b140d9b036a036f41b9c0def0703036c81c6c090245712236c0ab4058e049521148130e0b3d427622df4e064200912148b8f4647268953a141d5c4f0ba17f00bf00bea078583c380f18078e076d83c4d2e788f06439203a181756870847092384d1c2c86c206c3836281b1e06d406f781c701b760e060715836c81c6c0d8e08508403825f808264937223c8158c0a8e051d8240911b6092a4459043f80c740cae459fa2c780b1c0b1a02b82308c65f410013bda1913040b219c119c4067a09758784d344a9d0a0eae2785d0bf81e221e1e8f7a0ea5221bceb9477b93c020730074f03e581dd60fba07de83c3d0fb48f3d47bd03edc1d948f2744fe014803b066ff21f86080243c4227f03b000ecb4d96014801ef81da347318207c0820079447e303f280fc09ade08058f3e87ff9de587ff8210c3ab68c3c061f875f83b281de003fa01da91e348fbb443f1c0b8ec18773c0e600e9e07cb03bac1f740fbd0787a1f691e7a8f7a07db83b291e4e89fc02901bfc840122e3d1f861da509c221c801cfc0ebe43b0252811d8c0ebd03b203b4c1dae0ebf44fe0707c385c0826455b0727813788dc34371237190dc886c206c3836281b1e0708071981c301bf60e26037d0403815c4856205d5a1818b17c6cb00f1088024485227f00a401ba8439603b981eee07c403e4024781efc8f3b43e0273603c9412110c8c844a02940757d0cf4867c4671033a80d000d7a069b83578193e8a864663829ac84ec76007d942f6d18de32ba0f10887e1d971a254e85075713acc9d7242fe03c380f18078e076d81c901d0c4a2a10048b8f439803a781f2c0eeb07dd03ef41e1e8beb05f9021dc801c7541089405280eafa56c834540f7a3a950400445fa108845ec3ffcea8c10011ffe1ad6442f8108836281d064d12a74283aa01a601f771d4d47bd217f0785c75290bf81d3e0f050b8f439803a781f2c0eeb07dd03ef41e1e8fb345f58148017e465221004890a45c7a32390bf805f805f503c380f18078e076d83c4d2e788f06439203a181756870847092384d1c2c926e43610361c1b140d8f02a502a580a880a8e036a036d81bfe0714071e036c81c6c0d8e041322ad811ba09024477824a9113e093c45b9018b0195c8b26460d8167085143ffc0fe88f1642fe0fb7840122429191c9af64e77a16c016c60e6e075581df01f460fe607f703c590ed08fcf47a1a3cb913ec05200805a370d29f61b8a38169cea4e7423ddc362a1d92294087c0362b08024485273190e580e96077301f100f90091e07bf23ced1d8c8f0b43c9213e80a40100b46e1a1b891b8e86e443610361c0d8c0d8f06c1837f00e100700038301b580df408264a301487840122e3d191c9b1509c221c801cfc0ebe43b023af41da60ed7075fa27d8383e1c2e041322ad8393c100b46e1a1b891b8c86e443610361c1b140d8f0384038cc0e180dfb071301be8201c0ae242b102ead0c0c1baa2c5f054a054b02a3838e2870847092384d0d840d8706c501b201b860dce06f7837fc1c160e23038a036ec1b640e3604dd22b893860860604012323916fe0c0f0657218b038f604ea441d8227cb6b4242916fe09e302740210911be092a45bb043f9166e2c8a171e8c8e4e1c21b081b5e0dba06fe0386c1c661c6105d5a15881834099b05eda53d0e07432390c0c1c5704dd21b891b8c8d8706c501c301c4c6eae10048c8e4e20830a90e248e2646c3836281b9e0700038301c301be404ec44eb22f0d290e883b044f8278c0c541514195d0c8e460d813c8195c89d6431501ba117868d8a1c350b8f46e1837381c4609ba44cd82ead0c0c0c2a427909d686c1a1b111b1c86c206c50363c1b860dfa070b8388c1c6c0e1604dd2403813366f7a10048c8e480ba25e80ac40c1a04cd8209929e80d8643622361c1b14070e071b02f6d201c0c6f06152303c65743ffc1ff6073a075983bf41f160faa07f981da91e348fdd47a3a3cc90a4009f60d6f100b85c7a21091b248d9346c3836280df006e80571213b10ac44146171e8c8e426002ead0ac40c1a0a7a030a9181e09ce06572588116fa4b76164c8b23465d062c826004ba057142e3d191c8bab4d6821818375258be0c5432ba11ba0ab604212240915c4889f059b923b8401254bc24dc15360a4c26ef90d8406d406ff8382c25f690d246d92256c1b1406c406fe8518041342009171e8c8e46c1836bc1c660826485084bed156c116006d522b891b0e0562038602ead0980060605e1a30a90c545cf613f805200dd226e287cf42009372214e9439a03cad0f408fdc077983f7c20168dc346e3a1b080d8c0d8306d781b58104c90a12605080245c7a6de112cc0e4603bc26a104de4200912148b8f455102a8c1cbc0f9b4571237bd1be686c20363036bc0dac10a10483a241911b6458610049b71473d03f590f349ade0da289bc840122429191c9b4d42220222811160e720725a393936b41b5e46e1a1b890d840d8706e9038cc1b9e6d42171e920044de2266c979432390e108e124709a1b081b0e0d8a06e70374c1c6c152d06572306caf6c20092e981ade0900226f136888fd243cc225e8d99c200936760f1f479fa25e824dc08264a43a51f89c642009171e899b080583ca924dc0bab44bf020991b0686c44361036280da80db225f7080245c7a208c0824075803ae03a8d1d0c8e8b4290052d50da88daa436b21b081b0e06c6038405cb91b8e055a09002266c5d5c6a59090886464225014a0117a867a467b219f12e508ce20339033a812e60680034601a881af40d1e069d835281a6e09be057305e400ab00a864577a327d0b6c0a6b12350fff039803a781f2c0eeb07dda3ee81f7a0f0f43ed23cf51ef40fb70765227f00a401ade0805826f11e4e84b40225014a02e5022f61b868dc7495b21b080d8c095b06c1836bcd68c2e3934b285c80d3586b087d941b58b9d42e3d1b0686c446c721b081b140d8f0711838d81c2c100e29c70dd706ef02808513c6b0134de68961d969abd07ff8fc787e183df0352e1aa50d4aa11280a5012eb433d233d919c40672069181a8819f60694069d835280a000ae602ac0141915de85b611ad080244852232c08cc0e8643a423a2d0a40087e0266014d8296a8a274c8d06d48d3b81d401cc607884290021f813f807e045c7a1f3034fe99ef42e802e880ba40fbf479f21e5120168dc7495b21b1812b608db2581080245c7a5d10326e8966040121e5112f4209a0a5012eb467b256c90ce40b6b060381b0032d42f7034c08c7f46311a2a824221ae91aee8ce2067381a0019ee08bf445f2224c1156246a1ffe073a075983e2c0fe80f1a42fd1954820021211171c8fff0ce2233880cf40cfa0693834cc0d7408bf445f24bac1126084a04558109011ac091a46812340d0d0486720673819d80d2c069206b1835f8173c85d60cfd81400141c84b405d9031fd18b61a214d12a685d3454073a075983e2c0fe865520bf80f0b078b01c901d0c657a1ffe0ebe4765217f03b543b2d1ffe1a174d0801ce81d660f8b03fa03f7534223dba0e600e9e03ed23de81f6e0f634479997387be01e2113f80520043f026f11b868dc7436101b181b5e06d60a5a83f0c1cc619cd0850853a51ece8f9e0779956085c7267d0150c85064507a286c176431fe0c8c8a7605298288d18be327e10048fc607e503efd1e7c8eee03e601e5133bc952f0805a2cec15c48dc3455b01b081b06209a171e8fc607e503efd1e7c8eee03e601e5124dc100b45d5a370d13360562060d01b081c362f6e171c85000507212d017640c7f462d865d511e61eca09088b8e467781a000d080d0f0691834f00d4406b006bd02e790bac19ad445582b98123485b60449822fd19ec867206a5199b85c7222f919ec8cf7433e219c819ce0cea067d81a501a940d77069b8158015cc199942db0224c15de85da15e5048445c72246911ac1919028001328141c884f425a02ec812e60472063fa316c33100f7c32eb090a464723ffc16c40b6303fa23c591e5c8fda47a1a3da91f6e8b3e427e01330147405fc0381264a026e4398c0ea00ecb4cb80651c3f042e3d32a8995e07cb03bac1f740fbd0787a3cf51ec6852005f5813300a6c0bab428b238491b0e377e0bf80f0e03c601e381db6173c43c224a28205c8a3b24dd0b8f47ff83fec1dfa0faa07f983c691fa68fbb4290021f817dc126e17570fff0ca083c691f768f32427e19378c9f227dc13f63c7e32760f064c9b8f3d8c97a64dc1e1c0edb324f0520043f026f1256c8dc744ad81b180dac241a1e1e8f634290014d8099805164c8d84dc83610dc38c92a21f83c441e511f8c0fca03c421ec90a40100b429b013300a2c8dc343610dde83232299811cc0a8644a32294c8b2c1001102c886a43382338833c426a8146e17c144e101f90171c982642240224c30d618bd4c69a25bc31d898f8045f219e919ee8ce2067381ac00d145f020800848445c7221281156091a43402340d19c40ce706890358ca8cc100109088b8e440b219c119c68ceb4671019c80cec067a0689034cc0d740cf30359022f9115e8b9e44a102f78150c89b6450382f3863fc1001171c98b1045f262f8102c86704671a33ad19c40672033b033e81a240d27035d01a200d6408d60b94860a45cf462d8242410010908987c040b262ac316208be4bb3a22ac1a24891a46710680833d233dd19c40ce70bb1a1a28bcb4100109088b8e43232621c262408be448d219e919ec8cf74671019c819ce06840351035cc0d0c0d4a0345035dc15cc097742e402f880bb80bb605dd026d918fe8aee44c78109818cc85c006618946820021211109408ab048d21a0119c40d0b0689025dd17c426da0908867046732338819ce067a0697834cc1ab40d03045f224691286094205c522a1916d614b2090884300bbfa11700ce08ce34673219d119d693120671019c819ce0cea033b0246919f40d120693834cc0d740cfe068501a201a7a0d6606be034980d6408d6056103d49171c86464c1482e7917bc1836426b060f418fe8c62031701400193e8a530a0d0646463d0281c187e05e845432331864fc2e390c8c89b2426402f380a0008eb063fa2829187e0a76064fa2dec4a342e390b90096f2ff1048445c7219192fd28430021905dfd0ce08ce34673233ad19c406720673819d80cf40cfa06890349c1a5e0d33069d01a901ab40d6b035d033cc0d100d4606be01ac8117a8ae60457a242c12860942046b02e29150c8b6b064fa14b12fde17f242e402f88188409b24507231fd0a1c265e1ffe05580302057885c7226bc2fa00a0705cf218b863fc1001171c88bf433d233d919ee8ce203390339c0ce006a20358035281ae4068a06bb82b982f7a97d005cf22f78136c8992040b225b8be742e39176c587608008b8e4323212e010660b9e45ef026d9179c0c7f4625a196016d615ea2f745eae173c8bde04c909b685c725e6d2e525e46171c86464619030d81e668f5c4bbd011280a5017280505a4bad1a4e95ef2eff044a2f510794422503d490908852804b505ca025d688bd421805dfd19c6964843390250819e622be117e95e5136f15e4136d0c2a460510c785f109b7842f227ad1b2e8d8a0dd50be2173d0c07052b09cb82c70b3f820021211118c07424743a1d1912d45dca1004883f02100a1786472322d19148c4f2107130a08010a030a1516db117b0f1f44b50f378b700f3387a7225a8793419e845ec2e390c8c8bfa05fe0aee82002121108c408c7074523a1d0e8c8e8f4a99a14a02cf8282a08008430026c2212845f4100109088b8e433801a000d600816448d22e79086008ab04c915e7848523239195c863a0315032f916e4092a44778240916342cfe1bde8df3436101b181b060daf036b04284b9d4360d0d8886c206c501b501b6410a1120d0c1b195d0f1242d20f1e840122429120c89074477823c81254846c104d0ea342d20ebb838b243949c3c2009121488ca04670123897ac5c705c7419e919ec8ce2033901a301a3c5c760a505c7e0a50044a0ad908bd822513b784df09c784dba2f2826c435f095cc29081378909b4a288dc7823409328401210a010a627ae130e13b2171c864647ff816d811260b8a457302bbd15e485da030221561191e0b4316f906c20e1104004242235691abc8ce20675019c00d00067c040b22469111c22fe0800867006bd020592572044802e324cc445fc442438b41b086f7c22fd117c84482a0f0ce206bd12b984a3229ac64fc27cc13e41e0a1e2e896a0f590f1b44b50f5c84852251c12962a6e20981a42171e8c8e431403138812c2dd82ca424292da00594449b824cc54dc24290934093b1537062414170c8e4645a322921c68c4e03330384d195c8d8a1c6d0c8b4871a314c0c5007084361036f41b8604c4137908b70b5225ac50e2c8718436101b181b0607082cd50b8f46472322921c6866605e981c211c2486c206c38370c1c44100b0c1d169b438421b081b7a0dc3038b026f119168c532c730b8f45bf8438d1c5e871846c501b181bf60e2606e3837cc13789200492302f5817568bbe2b7d0b8e4323230c818660c3603d223dbd1eb88f334299014600a500a1f4505a34ad19c4349e0d00246a0908864646732339c1a060d7c048d2327d14a40a672c91090a4471a246c126e0933228f0dc725db0448055502198117e841a467b219c867742e3d2cb08e2e438c2361c0d8c0e1f06e383049177c26f219168c8a4a76043f00c500c7646092267c1c3e920046c386e2833e256c919d4066c069b8a8683382339919c40ce70699835f0acdc182018548e23471321b081b140d83038403718976c18a026242ef8262420091c248e1646c38363c1ba60d8e0b11882685bf830bd1786855a0b0506ce06df0373cb12c366c1b7a0dce022915a889648e268401227a910ae13d21b3e0dd2045989ea85dd05788200225a8206c868e468f233880ce406700689820590860098f09b10b8f431402ae818160bbe03030322d1c5c8d8706c901b38114e210a1b9c8dcf43610361c0e100e2e21c715d50afda39e8aa143f18af8c2109163e24f21a248d134671019c81a46069402800a0b87319567840b2338833842cdc571429c84f5438cd299486c2038b10fc86350cae845f2136119ee8ce70d150d7a4993a33880890067a0a8388be85c7a2678979c38cd1c6c86c206c501c581c2653b2152e0e632b310b8f4645a322921de86280719a2ead0d8405ec06e192008a850bab85c72352c0d600b0605cf22af482c441808744327d229e356a16142c9a0b0430be171e94cc17570c1a134f098b029915a485c7a30a90c180bab431402adc5e1c19190cf4867c4671033a81af40d37095c8327d14ce2a1a171e84ea44eba2ef84c3c14a012d404d8468921a2919c40ce706bd034d825722a1a0d2886721a270b8f464725508297c10a146d7a36c90db486c206c50363c1c460e13071b843bd17fc0bff18550fff07fd81ce81f160ff30a5f055f82ace956f21430802464722a6819b60cdd0657238cd1c6c8e374361036281b1e06d4036201b68989c36c90db48d8a06c78384ca4441c21242e86c2240b122926110fff07e9a2fdc78943ffc1d0c8bf71d67090a44832241d08f008ee046d849a049542009171e86d4436b21b080d8c0d8306e384801137884ce04cf12bb8521828f87af43628709c290c0a403c7a086c209a12148c8e452501498a264412838442e3d191c8c37076ba52f8645c314c645c27ec13f81e0a1b860d8e254d068c034814a7854d042a0807423cca95c262c0a64287a18e40a6f2a230def4872931c86078297c4ebc31c814de0a2a454da2968501432390e108e13484ba1b081b140716071b032291916863420c30be228430d871b550b9e45ef09b686d5a3628713423cc28b424291254924021fd12dd02d021459158c269a171e8b9f2a150982142f0c8e432803028a41c1001090888ae022b020590ce08ce646710339c0cf40d03082708bf83610361c1b060700041322ad811ba2c8e10048e23471321b081b140d8306f90427041342e3d191494c0191707f042d207e683e722d0c7cd41f8116863efe20a230aa100489074483211b008f0209a21c630ba16fe055a03140322d0e2c8e2e43610361c1bf80700038302c2816ec2c8a296212120e688b461cf9055a05650ae285c7a38cd0e3486c206c381c581b4e0c8a4645a23d90c50063617570802438b238c90d840d8f06c1836bc1b5c10a1262708024485223281196120a123494ad42db0335c5c5412111234925d044982e29264e4ae6137a27761c468e264361036281c660e2f21df0ece45a3076c86d7a1b690d840d8f038b038dc89fc2e3d0ae48ae345630158823c80bab45de8c2f82c004b489c2c1cd11686399a1f9e8b431fb50f7e45a187c0871b90ef85c7a15c915c6855a25d1060e18550daf493421b0811e4429210048b8f4850a12b012b60daf436c236c90d840d8706c501b501bfe0e0b06cb01b401c0c06c406fe822d828c00826447902b1810bc84824571216380ab412f0167f08dd09200482827b027dc13f609fc054b81530151e0a930731945482690bdb87e181e211ef850c20d8c1c62146e051a076323e4d0f4c8c53046f0322d0a148e2e46c38ddc85c721919117a867a467b233880ce40690035101ac01a940ae60577a2bc90bb40c0705cf2327d131c060a066389e289a822ca826ec0ecb49c3844a427148b0b098e042a0271c8afc0309141c864fa4b805cf42f785cf427705434315865f414d014d4497612ae131d424221919191c8cda051b83f080fc80f7b073103a7c0fc40f3e43ca21dd81f2e044a099384f782624139e045ea19e919ec867c4671019c819d406840351034ec1a940d37057304fa417148b6602db02dac12348c9f429a032fc128c8a864657211c80a50090649d90f528200219190b800af24577a301c180c0c9f42ac22dec10064f1e080084844323222b808ac133f49e3a33880cf40d330975a10c8102c8ce34673219c819ce06ac068182df112348cc702950a868200212110c8c867003400355c102c891a45be210c80a540cc70975a2a190cf88cea1a6f12eb44e3a33d90ce4347a137c272e1b548c5606c3838e865f42e390c8c8bfa05fd82ff41e5e844a045ea19e919ec8ce2033901a401a3c04f0453b09cb8200235691abc8ce20675019c00cf808bd445f211200860205a0908864645230291c543412d85cf4442025ac90d248250d8387e5a16907dfc25ac2ac438c9220844ca0b004e0a0ecc85a40ed90b8f42b922b8d15664ba2195c862a05b78cbe85b90cbe8453093c84b588168295022484e5c2009121488ca046582338091c0490073f22e3d191c8b7f0483a1b511b5486d646d721b081b0e06c606c781c081c1c07000383037cc1c641129075da16901d469342091da156817568562059ea2cfd199c2dfa1004890a49a2a23281d4c8b4305a303a8d1cfc8ebb4926090789a1a2d183f044d043f04160095e42d0c263a3efe08008484445701158265e8ce2033801a00102c891a4219016d825d68b8a433e233a86af410010908867a06ad022fd1714843202db10128200235e91af88ce20673819e819cc08bd445fa1158984c4c6c7e5c4c6840144c20765c37bd1be686c203630360c1b5e06d609169261820021a011a068ce20673819e819cc08be4218010c840b449d824981303100506340cd5103e0e31125424c308dd120f12a1097e0ebe8401221d810dc209a21ce200a2142122d21a50b8f497312d6871983898815c1c000e0c48ee1378897b175705e0175705ec175706e246c38dcf890024ab04de4112813e422fe1466319a0ac42eae112622fe1be486fa46c50363c1c4c06e424170c03061e865a89618e268637818303354295c32d41001171c8550160f125f0fc105a602b9220090b4c4b2e1bde8df24361036281c660e2625850572491882ad8413436286f9422f9117e845604490223c80dc36286e3430bd209230ba0dac241e13e449e6095c089e11850ab20ae50bab44bf082683232335c0cd8327e12148dc346e3a1b080d8c0daf036b04284125488ef120d080245c7a25ec12f40bab44cf8826840124801137884ce04be08268401221e810e4209a12148c8e45bf829281496091e04910257c54dc32391916918608310c2a82d5127b8787a2fdc7df425a8505c246916dc327e17de05f4175708024817210f080141b10413422b81124246a1a7c86a046710339c0d000cf703570171924f22e2e1b1c901324ed0484445f249c045fc360d0d8886c206c501c581c6c43be1286092f12350e134914a36281b6442860d8407161915080246d7a36c90d840d8a036a01b10120e88dd104d0b7a02de012110c8c85b605b582469193e8682433b0d7e85b58c9f892602419245a847606d7a41e80d84071621df06d446d721b081b1e0e33071910ef840122e3d2400842e04cf843c857141600156c0ae2491da2cdc5854323916fe437e171e89fc0900226f1185c897e240d0cb206610c9f85c7a2b8d0ae48ac721e5090a44832241d08ec41ce1004890a43842384d1c2c86c206c50363c0da80db206c702419120e88db046e824a908ec209a1978298a10048708470b21b081b1e06d406e183638120e89bc441f0826821a07868617a30b9240089bc45df02f585d5c20090da80dc304832216813f826ee0c8c8fff04ab82d9c22ae115342e32356d0ce40d4f035b016210cb018120d840d8a036a037bc1b640ae348508216c48342b8d0ae48c2e4617a17a8177a2eae10048e23471321b081b140d8306d7836ac1be44716100487084709a38590d840d8a06c781b501bde0db206c711c58401238cd1c6c8e374361036281b1e06d406f781b100db405724413242848c9c20090c8c8cd7033603368193e8faf46bd235ed19c40672069f035381aa611a3438b238c90d840d8f06c1836b82352885f02b40439c3e542419120e8472046782cbd17062c4a19168c8a461e0316c0b108b83165d0802438b21c611c6486c203630363c1b060df306d71042841f89078401236ac1be40906442d8ae38711a38990d840d8a0384038cc1c5e426e1b0686c446c721b081b140d8f038b038d81c2c426e1b0686c446c721b081b140d8f038b038d81c2c44fe09088646469f21a8119c40ce70340035e80d5c116402e322e2d16d405b4048d22dec64fc121109540956123508ef1255080244852388d1c4c86c206c50360c1b5e0dab22310b6702250171922a02bbe16ce05c64577241346adc33886bd432390ccc0668167d0cea0d7904a816fd0d4f43390d5b829d0a9b869fa19c86a7c339c35742009121488dc046d10cb85c7a43e06474200912148e33471b238dd0d840d8a06c781b500d8806da22310802448521c591c6486c206c78360c1b5e0dae22310b8f4645a32290c680c6b088a0bab8401224290e108e13470b21b081b140d8f036a036c81b1c09064483a209911de427a171e8c8e45df81898195c8e33436101b501bde0906459d8ae283610e33847902b18120c903f15c70d8f0479103d84a922cf5150e0b1a197d0a7305be895285c7a322d1914862820f70c8b4645218d018d60cae43130bab82ad0bab845fa339c67bc2e3d191c8c8b4645231380c50105c195d10e318550438021e08268361036bc850c2e3d19168c8a431410648591a2c9919742dda0c54059445b9032f41254853815370a86429a091a857122cdc591c2009121489064483a23bc11b608dd0495220991b648d8a0d890802448522e3d16fe06d446d5236ad0dac86c206c3836280d8c0d8306c901c000e0c0e2606f982099185c88dd055b0160015c4856205d5a2ef0177c05944421224e85bb438cd20f486c2047781b50483429c854dc2cd8335424290958095b1255046c1255105917150ab615c5106b191d0c8b464523138841c32390e108e134361036281c460716071b030a919168c8a4627106986472388d1c4c86c206c501c201c660e2f20c70634195d0b8f45bf837e80e2c058246452302c18d62eae12148e33471ba1b081b1e06d4036d105b846d892a84852388d1c4c86c206c5036bc1b56416e1914906803330cae85c7a322d1914862605e98bab8645a41800cb832ba171e8c8b464522ef018ce2eae125488db120f05b61235064646a9035e8165c85bc193f067206a78b1283030bab83c3210d03e54224c48d419c86a54338833d419c867b41b0836a42e3d191c8c0b0607102585bd091a822c092a8477092a84132241d107e15ca0dac86c61be70dae120d0b8f46472306818360bab46050cae8294025a827342e3d185e8c2e4303030685d5c27b8811c2e3d0bf00bea17570b8f4647230bd185c8606060782ead0c1832ba0a64098b13bb0400424223ffc1f1407d407f390128200212110f0c078a2025080245c7a25e812f6400e1b1e385a102c891a46732339c681c323919b80cde195d080245c7a26f11376897a04bd8266813360bab4413238591b1e363a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19309 23404 == neg 8 ||| pos 12 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 48 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 48 ||| neg 96 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19309 23404 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 48 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = false) (b48 : f 48 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 65, 77, 78, 97, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 48 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b38 b39 b48 b96 b103
