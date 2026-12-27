import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81922811273347) (leaf 90719172731011)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)))))) (.fork (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028)))) (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 94018647187587))) (.fork (leaf 1155085) (.fork (leaf 24740957888517) (leaf 42333143932933)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471))))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (leaf 81605370723245044590043146) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 120295719821861886777966726)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 29139004465157)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 84626873552489231146975240))) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 3959676955) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 88521357615247) (.fork (leaf 87421577519247) (leaf 122606218076311)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 106113677910169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528357404677))) (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))))) (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229502117))) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 97318121824393) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59926403964965)))) (.fork (.fork (leaf 59927477723179) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 61026049810471))) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91277957943850287122169894))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834773) (.fork (leaf 64325255864341) (leaf 64325524299797)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 65424633258023) (.fork (leaf 65425170161703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 100617327796375)) (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529)))))) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 97926090784102505085681668))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 47834057990151) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 57730333745223) (leaf 57729259986953)))) (.fork (.fork (leaf 57730333745221) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 119310502109321) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 50033081294923) (leaf 99740291233316286277107722)))))) (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 1679437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59929625468997)))) (.fork (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 130305886871693) (leaf 130305886822541)) (.fork (leaf 130306960629901) (.fork (leaf 139035177109791426989342916) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61028197556295))) (.fork (leaf 61029271330891) (.fork (leaf 61028197556239) (leaf 61029271330887))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 113813078204559) (leaf 131405532684431)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192783)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 114912858317001)))) (.fork (.fork (leaf 140244250521373594172883088) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 141453323896930263275028676)))))) (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 65427317923927) (.fork (leaf 52232775720983) (leaf 65426915254343))))) (.fork (.fork (.fork (leaf 48934106488855) (leaf 65426915254295)) (.fork (leaf 65427317907527) (.fork (leaf 52232641372183) (leaf 65427317907479)))) (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804250415255) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))))) (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 1810525) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699514015))) (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690051153) (leaf 53332690051105)) (.fork (leaf 53332555800657) (.fork (leaf 53332555800609) (leaf 53332287299617)))) (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))))) (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 16309346531)))) (.fork (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 134705812644067) (leaf 128108474425541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134705544192165)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))) (.fork (leaf 147498100659037338362216616) (.fork (leaf 147497805479605312215908520) (leaf 1941613))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735)))))) (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856913457)))) (.fork (.fork (leaf 62129722695761) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 68727329300533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582258228)))) (.fork (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975031351)))) (.fork (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 2039929) (leaf 66528440393833))) (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528440295481)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440164409) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403)))))) (.fork (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980598971)))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245)))) (.fork (.fork (leaf 141304224768237) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337)))))) (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4325663) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276537) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007))) (.fork (leaf 4260159) (.fork (leaf 4292927) (leaf 4227393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4309327)))))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4243795)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227433) (leaf 4260201)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4309359))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))) (.fork (leaf 4276599) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4325759)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (leaf 4505989)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4505991))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4522391))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4522393)))))) (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4506023) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4440499) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4555189))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423)))))) (.fork (.fork (.fork (.fork (leaf 4440509) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4456903) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424145) (leaf 4489681)))) (.fork (.fork (leaf 4538833) (.fork (leaf 4407763) (leaf 4440531))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4538835))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4489693)))) (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4506085)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424169))) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4407799)))))) (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543863340) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))))) (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616)))) (.fork (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 9664421904)))) (.fork (.fork (leaf 14698020880) (leaf 15771762704)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11543928876) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488)))))) (.fork (.fork (.fork (.fork (leaf 11544059948) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825064995) (.fork (leaf 745507) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 16308863020) (leaf 136350985551916)))))) (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 14698266670)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 12080341044) (leaf 15772057652)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 12214558774) (.fork (leaf 15772074038) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 1925179) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 13422362691)))))) (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187))))) (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 16643981379) (leaf 112163608428616)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 113263388508236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 14698528846) (leaf 16309141582)))) (.fork (.fork (leaf 136353267253326) (leaf 1925211)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))))) (.fork (.fork (.fork (leaf 16643981403) (leaf 1925235)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 37716295688)))) (.fork (.fork (leaf 38119047188) (.fork (leaf 38253281302) (leaf 38521847846))) (.fork (leaf 38790381618) (.fork (leaf 38924746820) (leaf 39327498320)))))) (.fork (.fork (.fork (.fork (leaf 39595999320) (leaf 4964915)) (.fork (leaf 5046879) (.fork (leaf 5128809) (leaf 42820592185)))) (.fork (.fork (leaf 5309055) (.fork (leaf 43625996859) (leaf 5390985))) (.fork (leaf 5407371) (.fork (leaf 5472915) (leaf 44968337983))))) (.fork (.fork (.fork (leaf 5489301) (leaf 5554845)) (.fork (leaf 5571231) (.fork (leaf 46310679107) (leaf 5653161)))) (.fork (.fork (leaf 47116083781) (.fork (leaf 5833407) (leaf 5915337))) (.fork (leaf 49263829579) (.fork (leaf 6095583) (leaf 6103631))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f43069e85d7418b92cc9844e87a4c11860cc30b418260c791120c98ef887c745e93178904784dd263be21e930ef98596c66933fb10f8448d26125a3d889ea4c7ccc17552d498b5c87fe26a931f950f5a4952618020bf10f2382d1c2bb60c3b04ed831ec3f7624a106204a9263d6209f09924c5ccc156609b30f9985acc2b66089b04ad82fac4e6120498b7682bb47d112f8985da857c4168e3b89861d87eea57132ab105594ce266912171c91c4c2b741a053d89867685c725b131f6b057587ccc3d661eeb0b2d85a6c62113e898f848294c3fe615b305ad4ea264e2208009544cbc042bd532898f418560c79130c5d04018294a69131df10f49877cc2cb6308993b887c2241130bdb04a34fc2671420c409784c576c3e8d370985f8831943d5a1eb51984cb42446131fc90414826225a130c0104f8857c4114221909484c30cc19c93109932089cc2421316b304ad8294a5c13083305294d82616260d131d04c2d4c17a60a529904c781c17b61dfa9e04c34f4127a17cc9a04c7dac3e661eeb14188cbc260131f6b05758ffc63e661eb30f758596c2d36273095f8c7dc41a92171c91f8c77f47be31f950b5682ed26be30c550f3487f442b8129f1860085e6417321e69050c831026de33bb1063249bc618021f6106b08310265e3089d067582bac2d661eb30b4585a6c19320a9906618230c117a37718f6e831724ee315ed05294edc61002089d0b9987bac2cb62731054d85acc2d160a99064c832a41552098104f4831724ce31f6b057587ccc3d661eeb0b2d85a6c68e328311398491c63e12175104784a1c6634215f09838c7e54136920718496823c27f63096d05294bec63d5a09f09bd8c5cc44f63092d0fb84eec613b21de50f6c4cec614d2179891d8c56847b631f55045a4b6c658c208b49ad8c330c11860a030f018c6c6113a1e930f418560c6d630c5d1358c294c2bd62ab18b598256a6563166d0f8e48ac63be21dc905e487c2269631df30bf987fcc3e6616b30ad98226c2bd60b5b1398c22743d260cc304618280c3c062d31862e82a0c14a525318f998322c153129318ee2822a419ca1fcb061587ccc2d661eeb0b458a0c43e31223185898f0c67da20a9a9618c7ccc3f953431923087f2a48630b1d04f687c225063089d0f3e8a64240630c650bcc8766419720d1893e8c32cc2b553bd18fb5823ac3e660cb30b55856ac10ea177492e8c80443dd539d18fb58ff8415d531d18632878942c913ed18b598216a5da3169b1b68c7acc15d526d18b59833aa75a316ed0f844ab463e321fc1054c48b4615d6171c9e68c2ed459a315db0f234d34666c231809268c5ccc13661f330ad98226c17d628a097a8c5ccc1301375184f882a84177615db059d4cd46132637610b4982a4c1646176304a94e54668c2179a94a8c2eec10f615db0b1d8259c3cce26e09328c2004113a1ee90b748317413022c5185f58d1462b6609b29228c7f6c16ce37609428c3274147637910b1d8329c1ab9379184c98276c2fb629e10aed87f6c2ec60c6705b38254c1646169294c8c75f418b931918af88864617a20c409f48c2fc413e215f104d887b4413112a919eb082a2a65231f33044d48a462f620cad04f84b246100217c9067287f2c18561f330b5985ccc2d160c991388c7a843b4209809588ca4443e320c8b0b4587ccc2d661eeb054d8a2825223080119088a2843dd60beb0f99856cc191609b314084c8461002089b054d87ccc2d6617330b458a04613020941064c480463e661f6a9ff0c7ccc3d661eeb0b4d8a28277c309690f348cf861aba23e18f0c831027bc30a2b066187acc2d3525e18b53828f273c30c4114f0c276c2fb615db0fed8319c16ce26e19bb082a4a75c337610b494ab8612d20d5c9970c227414961eeb062e878f4167a1fd89c70c2684174209809870cdd843c2920e18b4d833945ec31eb305154dd8618ca09930599834cc12a53361944087c9a46c3089b06614f5861966084a96b0c79a412d23a6092b0c5cf4170539618fed87c9a52c30bd10ae04c5862f363da090b0c318c18b93e6186008327414d216691d30c310454c30d5d1930c28ec2c760ca69e30c576c164d2c618b59822aa68c30c5d1230c7ccc3dd538618589831e460c31f9b06598232a7f43080104c087e842e661f330fd94ae8616b217590481858427b430a6306894b6862bf60b989ad0c576c2bf525a186598326a73430add05894a686164e31a18aed82eea43431e83046187f6411361f3305254ea862bb60c7a9550c2c9c3e4e15db0fed82eec2cf624a184f88e2863d6209889450ca504113930a18b418317241430add05a14fc864642089c9790c340c168537218431831724e431e1906ae4ec86193a15fd0b7e8357246430cb5045a826546a431755062e4948610021eeb05f587ccc2b661f8b0b958586c113609b3065a8330c13020cc10f4a826542e820b5906814a0861002089d065a822d441821f3d04c08265418b92bc1844e87cac11560cab065985acc3d660b6b04cd833ac15360c5b06618f30415ba0c030589855b43eca1f1c9e60c227418ba173d1260c344c2c26098506914c3063f6a0c0c9060c22742e6609b30f99856cc2e56089b05f5822d411860cc30f9e85b7418b93941844d8230a528308c3066185a0c18060c5c9720c7ab4193d3641840c82e624c83089d053e825f418b93241849d8570244831df10f4982eb42f5a0b1c9220c574413113841844e83174117a0899064c85a1410d137818400877c417ae1fd70f1b8c20247031df10f498214c18a61f0892c0c77c413be0c9f0f844c606193a1efd067e835725d030a8d04818330a4d03168d0fbe87cd2550309fd057e8357245031fbb1e40c30ec2ff52c818baa822d269030c411240c26242fb628818fed859ea610309810f8482acc5e0316b30bf94dc063be216af0ed787c2256030c9d067c82de42fba15b906ae82a1c187608a69480c327413b6083b051d8576c1876163b0b4382a1c194e15b906ae85f742ef134018400877c42e661df304c08257c3e11) (ReplayFast.packedGroup 6 0x15eb0f9985acc3c5609ab0fb58256c40ab0a530b3682c7446d22eb91094823742eea1fe105ca4f6561aba2d959bb087d8c152525958f498596c5ad20a530b368b7a27d2b1eeb04f5857ac3e660cb30b598226c682a1e0b0bd585b6c2fe6095b108a87d0a612b3da50f75827ac2bd61f33065985acc3ed6089b0f0585eac2db617f304ad87d0c682a2b65108ac77c43d261603052987bb459520b1d0f368ec643e1209a516524d05669ca171d0f768bee2502b0ced1a2c4c056113a1e930ee48259416ca22b10ef982fcc2fe61ff30f99832cc2d6615b3044d85d6c2db615eb05ad8a0c4165e2ab90b018300c14860a53062e87bb478d134e58fb5883943e3938e584b687c2251cb26411418832ba41cb089d0f498586c11361f430bae88e9256cb089d1d5287a4a46cb0c9d04c98791c168e15db061d82c9c12ce166706ae8b99612a6376106b182a4a74cb0c01064e87f54177a39e09e32c32741aba39b91c1282c9a70cb3b2505cc8dd842bf615db04b34be962e060bdb0f2a8228c4bc12ba58abe859f418b923a584698340a7b4b28310b6b4b69618020c9d06ae8e6e4164e15db0afd8791c17320ca10fca856d2754b161b044d87d0c2eba29249e52c7bb45e492ca58fa6858ca694b0993059387c9c2bb61fdb063382d9c62492f258b8e87c7413da37489d92c3004152629e10b33830ec2ff6179905cc829a447c1292593f48340a624b376104a982d8c15252e25864e831ec2cf62e850aed87f6c2bf61f270bcc82e642cd227209c12c576c10322da09812c5a4c404b08a306ae4ff1618ca099305cc857ec2bb6090704b3824e410ca095296e2c22743d261f431a2c85d7414ea0c5d18e4824f42f561fab065987acc3cb61edb1ee48294a598b21390fc8857ec2bb60cba9462c576c187609670b3389b825e8b1d6d0ae94dd162cda2c6893a2c5c743dda09ed1fc24cd165992165b05ad87ccc2b661f6b0ff988ac47b11314593c282eea428b1d6b0fb5889125c8b0c9b0b4d832cc3d660b6b0575889162ada0b1c9e22c788411912c4585c385e1c2bb60bdb06238359c61c120459cd08340a7f0b089b1bfc87ccc6e9127858aed82e1a770b0d31046487734194a09629ec2c57ac4c812d858f768294a6b0b1f0904f685c72730b0d3104644a6162b061ea5061c486163be220490f494ba1618020c7b0b3d8576c3fb615fb0bed8c362790b089d04018a2e4198524858f498226c6ff230858f99859b42cb60a529782c8ac42e39370586018c9e24e0b1e93059c823942e3a083305c18294c16360cb30f2d4e4161002089d0fb5823ac19d61f33065985acc2d561eeb0b39856ac11560875062e8300c2afa169505ba832d42c820a1097fcc7ae410f137f9844d85a6c3e661eb30ef982bac45621f1c96fccc7e42e3a1f1d0f36859b465f131f9844e87dac15d61f330f5987bac2d363779062e4cbe63be2089d0f498d2243e66089b1bbc831742bd616b30bf98256c611137798abe8300c16853b798f368d22256f3166d0b0187c745da20b4296bcc22c4119135799eac831ea4af3089d0b368580c3e3a1f6b057587ccc3d661eeb0b4d8317464f3157d0661489e611ca22b1103c8230a68f3171d0f8e8e1e615da3258943cc5c8c12a530798f9982bca40f332910ef94fee64022171c97dcc85646f73171d0f8e827b464b12bb98ee98254a6773177104788f6e62f82098096dcc7ccc2b160a4b185c4e6e6193a3e6106ae85e646b420b26975cc7dac11360b1d05fa87d0a5573089d0f4987d0c1306168305298c96418ba28b98fae85b4a61731f990fec482e63d26158b05258596c3f320a530ac187f626673089d0fb5823ac3e660cb30f75856ac18ba0c030bba484e62f320b99060c8f9826c73264104be87bac3e661e2b04d582e542ae92c3984ed85f6c147615db0fed858ec18ce0b6706538cf626fb326410b968ef663dd620110f8e4cf66193a099314f08dd843ec60b630b49835741646095290ecc5a4c18761666976cc3004193a09930ae18770c2f5e0c9306338599c2bb60c3b04ed85fec61b333b10620483662bb61fdb0afd85f6c3e4e179915acc31042ad20d5c91acc2c9c1ab93d598aed8319a5ab30bdb05334d56618ca0cb9055c82aba52b30c3718acc338411ad21598f4987dac15d61f330f598596c2d362028992cc77c43d26166d0f368fa2268b31df1044e82c743cda1f090ef982fcc2fe61f33065985acc1036089b0bd5857ac3e8626410bae829d411fa0d3d040648666113a2a99069e8e264101a312905f94aa66113a0c5d047e827ac2fc63499865985b6c2c653899844e834f4127a3b190b1987eac3d661eda938cc5d0417293b198ef8879b414ea1f090ba4820325a33089d0b3e855f418ba1eeb04f5857ac3e660cb30b5987dac113617ab04ad8d06413060a4316744d0663d261f430b018294c3dda0b1d053a85c742c6a080c93f4c234c58d13be98fb582bac3e661eb30b4d8d4a25bd31e93058e827b417ea177504d5856ac3b561f33065987acc3be6165b060d8336c5b920a529674c22743d26157d062e87bac2bd61f330b59826ac12b60a530b3687c74126a2369858e82fd42ae92d698ef887a4c3be6165b0529859b4163a09ed05fa87c242aea1f890ed585b4c3d660cda9e34c24f42c652c69867682c7268d31e6105008598270d308010ef8822743d261df30b0582eac3dd6165b1b9487d0c19360cb30605824ac2b562ca90529859b4163a1f1d0fba827b4126a08dd0f8483094149208c105ca4b2a63be21eed0b8e82c743c1a1e6d0f8482694119a08c89b94c22743d26175d0b018317414a60d3d0f76878326a5316ab05d587bac3f6a31c89894c32cc2f5521298ef8822743d2609ed05fa87c242fe61ff30b59856cc2bd60b5b062e8294c11ba166d0aba480a63e863fc98b018294a5f930b1d04ba859d43e86160d19e4cf524113523c9841285d627b9309a50b194b7263be21f091ba4830947d921f1c98e4cab24113921c9869e831727d93089d052185b4c18261f5d047e4ab26141a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f430ec18260c14a6174506628225c10ee0a7706a785c7c2d3e099f0ecf830242c120c9f0687858bc2f3e086f0bac8260419c235590b568dc043b823c4d109c831042caa2c029d21cc90c58d12a438ee8831026487089d0fb582bac3e661eb30f7585a6c6e0528438f498226c19361f3306598596c3eb616d305294ae0e4b0615750ad5832cc11d6224117d64960e3d2617b5175c8d3b43e6608eb05758596c19661eb30fad85a6c2da63c83937687d0a5907246113204d20e11d62c689241c2274135615ab0f99832cc3dd60c9b1b81c31742d061f429d81c330c5607169b0f5982bac58d13d038f7b88e025a070801044e834542e2a15749481c77c43d261f450462833925c0708010aba85d042ee93a03841283392540708010ef885b842bc217749601c310c2fda15fb05fd85fec3ff615db0fed830ec2c760c7b0f6387eec2e8e098d1b844f7f63afa0cb3064d8330a4bfb0c7106164e7f6703a357d066b8d3b243fb22810f784fbf62bb615c704b3876346ec20c4d0b498b564184d3cfd84c6876d259fb099304ed85f6c2bb61fdb063382d9c12a637611f064ddf646d21f4293becc6d476fb0c65065c8f93266fb0c010bb08258418812d7d8634826626afb3cdd105e8c5f419ae3d3c98bec7a4c2cca0cd712688e37451421d850b428226c19361f3306598582c1756165b056d85fac133637bd1ba28294a6f7b08010ef8822743d26159304c187bb42c660b1d0f368788c3e122c1d04c08598c199a1f4d062e823247632159504d482f72797b0bbb043d8576c2c7609670f338dd84112520bd8ef98d3745e7b1e930ef987fcc3e6615b3044d82d6c6dd93d3d8ef88227449a238dd14508226c3e661df30b0585c2c17560adb13ee831742d06343d0f84879b458d1343d844e827b4163a166d180e82694583a1633055e8ac424fbb1df1044e82a7455ba1f0904f682c742cda301d04c182694583a163315888798c199a17e906488232255bb1e6d058e87bb451b93cdd8f75897b469bb1f330b0188d8271bb275d146ecdd14603930dd840085f043f8208390ffc856924ebb08010ef8822743d26159304c187bb44bda08c3058e8226c19360a9b0b4d879b43e660cb30b5987acc3be6160b05d582b6c3b6609cb0bf58266c10e616cb051587c24134a1633160e826044b3a0c03053a83174197a080c92ceca67446922e9c94cec227417460c5d0aca898725d3b0801044e8927419821e630b3183174175217851f0e83392493b3b1d06728598c113a0c5d0aca82f747c3a1fb9128e4ec76113a1663062e8565417ba1e230bdc894762c5a1f4d0406859d42cc20ac09f0ec788c144a1da905ee4987610260be3067282f7417521da905124b076100208911e2287832703b171d0f768dee2603b1e9312f68294c514232910b2d49fb613061eed055287e8c11861633044d8d7b63e660ada92f6c7a4c3dd615eb0f9985acc1136095b1b76c230c4ddb098305294ebb610020a990f8c87f0479db17a104c04b3b675120a989a76c20043d260c7d168c8beb450621e7d0ebe87bac2bd61f330b5987e2c3c5609ab044d82e2c12b62a6d1f4a8260c14860a530b368bae446d227190bba4a9b63d2609030fa18760c130608590529859b4104a0b1d046c8304442512fad96868320c3b0609830b418290c6f720a2d14d687cdc15ae2f2c9cd6c57442be129ad840087a4c4c821eeb0af587ccc2d6609ab04ad8294c2cda2de9175c88da42e8236389c56c300417e2095106a887bc4196d2f2d8632822743d2615e3178682d7411ba0cdd0fae896543e661fb30fc5826ac46d2166d192c87fb414a61e490f2d8256c1ab60cb30b5987acc2f661e0b0f85825ac15660a6b0bc58563410b23a5506a2820dc3eae2ecc9ee6c327417761fbb0aed830ec164e17fb06ae8306417312ecd9986834dc10020c0105f88319413ae17370f7385f5c126e0cb91e2688d2411ae378d04c082904731a0c410f6b820645c4a0b991b26826242ff617210414830ec3f7609f09f26c7fa417312e4d8ee285d626c9b0c6505cc8ff142ff60b330b9188762789b0c9d04ed828ec53c215db0b1d857ec194e0b9917c6c5ef41ab9378d84008280411220ad50458879841a421fcd0464857e42bd1398d840887d62531b0c9d063d859ec12f615db0fed858ec18ce1f270bb38f652451b0801063285c14188a0a2f0652824c4100a08c90610877a25e1b089d062e823f43dd61f33040d4cc362dae234914ac4f436125a171c9686cc834163a09ed140a4e43618ca0ab90f6b4c4362f323209056c4f8362e4616929706c2c9c694a15db05998319c1525320d844e87a4c2cda36351f4a8990453ea2fb9052987fb42cb61e5b05ad8c4d43e660cb30ad98226c2f561ff30fa185d7443923b1894fac2004113a1eed0b8e8d164145a09a5189a8324411223d350f9985ccc15b609810b19829043b46093d062e82d743dae31751c6a4edd62ece163b04bd4cdd613260c7b04bd8576c2c760c670bb38a1e42e2531759aac8b9d4125a2958973ac99d4106e2074933ac300418ca0c9d0494834a4169e09cf0ae785f3c105e159906a28c6d240eb0bf1063287b9c7d6a16890f4485bdc3bee17f70edb83514636a0b990ff48798c3f6d31b58afd8a3142ff53eb586328b3541a8a3cb5049b85f5c456932b58ed8827c2456b0d37179a4f2d6193a09930ae18bb642ade0c93040c8599c79020b98979ac300453c20c4104eb8f19410323864919ac798c1a3d3d35844e8206c11361f430bae829d44331313596e28bf2411361f331c344d8d63d2609030fa18226c4e8a1f330ff68596c68b20a5304d282004113a09030fa18226c19360a9b0f99832cc2d6617330ef98582c2b160bab056d8212c14362ca90b19832441122093d042c8260455320811066e87d6259ab16591f4a899043e6d38d5980a8855251ab089d0f498a3943dd615eb0f9985acc3c5609ab0fb58256c52aa3e9504c185a0c1486205494aac28fc2efa0b2e90aacc254130616830521828dc74ab089d0f498f6943dd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1de7068785c3c5c152fdb8b2b827dc3b3e0cdf17054af6e10ae0af704cf87d7c197e2e0a9aedc22743d263d1b0b6187b0c13860a570f2b87bdc2bee0bcf05cf82b7c3e7e1ddf0f568926c5b360abf1d8d822bc75d61f6b067582bac3e6616b30f59877cc3cd6085b0b4d88e0419861f4304f6831f43b06096f0f1687734122616310658826143c3e09ef1dbe85f4443f9245b860082eec3f763dcd0aed830ec14aa09db0bfd82d1c2b6a17990bea855a418812d9b85f88aaac18fa3181066182c9c3e4e089b0aed87f6c3e660bbb0b3d877cc57d623810af8879244881249b937883384147608af0b1d8329c76360abf18c08de2a7637177d0ec28330c78621e129e8dcb5ac52362e411d0587ab44235291b92758c7ac6c35211b8f4b87e7c2aee39fc9b0dce82c44363aeb0b6f4a86e3e8633c904064886e75d624929e0dc20043be208810f70857844c822bca980dc276c2fb615db0fed82eec2cf6229115f5c2fc446120c6491f5c7a4c3dd615eb0f9985acc1136095b1e414c7ae129e0b1f0bcf8ebac6dd7324304be8e74275d70ced0f1685c7265d7177d0ec28330c52062f610b4d493ae7ed617450b8f85a7c52d60c9e9fb5cc42c66d63dab0bcb823dc1abe2e0a99b5c7c5c18ee1f1f17054b5ae3fce16b706a785d3c5c15296b9ed58225c14ee3a6b1735c9bc41476360b1bc54e9ae55560c7d18c0877f419860b270653858bc2d3615db0b1d87acc17760a3b05158a40c129a1685156582a8c2edd3dab9dc58b0ac655621ab175587e7c2aee2e0a90d5c579c2d2e2e0a9755ce82c5556085104bb8e7f2555736f318e54caae18fa0cc3044d85a6c3e661eb30b2d82bac7856171d04a68f8ac56561f9f0abb8d5f256573181059387c9c194e15db0fed858ec17760b67051d8e2b46c553e2b8af385a5c6af9362b8f498264c5596172304a98774c14a53c2b96c287a4a585708010ef88220419020ae10f708578413ce1e9719e58dbcc18fa2bcb9cd98330a67970ced18e5831f41986301d044d8260c3e662eb298e5cde2c4e962b131565858ec3cce17671d704ab2e18020bf10632825ec3f8e0a270ec687e34189a16550ae88310413121fc9152449d2e17e20c65064e8228c2e462365132583574164e1f270aed87f6c177616c70b3d8cc245095264b9025858ec138e1fc705138763450963a6505e8859541099284b862185fb479f9204b84c98799c2ece2e649bc5c319476160c9c9dc5cce2c2dce328a99c5c327410a215e70abb89bc413b617db051d8576c3fb6163b063382d9c194e376118c089cca65170801063282274193a3a0b1cfe82c542e2a169704bb87e7c701626f1063e8ec2e13b60a3b167e8a7842bb6163b06998358c18ce0ca718124c42e122a0a970f3b8b82e741639fc9b05c58ec194e31809d05ccecc3d252a0b84008227473e60b150b8a82c7c11be3bf29c05c77c43d260cc3105e8226c3e121f3304f68b7ca77e71e9306768cacc3ed61f3316f9c2eac2cb626ed04064e7ce113a1e931fd987b0c13862ef3867689dca6de70c65064e8b5cc3f9215b113e9827c41146172305dd821ec694a15db0b1d8357412ce1e6716ca49dce2c5a0b551959827343ed63d738f99879aa5ae70bf106328327444e608a30b918a634694a098906ae820a42ba21f6314a8857c244e70bf1063289f4c2c2a082913894e1ce195216a905124c1ce3e0a1dc506724fece3d2636b30bf382adc129e39fd19d9c7dac15d61f330f598596c2d363c829cd9c226c603a1f3304c187bb45d670bab0b064dace5566157d19218caca556739d11959c58b47b1122b3864e8276c2fb60a3b0aed87f6c2c760c6705b38329c6ec233d31399c2a4c59fa169306b1880924667275317198b40c2b560cb304758326c3e3a0cc3069a8d8ca5c670cd712194d8ce1002089d068a82c545a0615ab065987cac2c5a17349219c2cdc5606089d06618dc1453a6167d1a304df4e2cf6098893e9cac4c69a60bb104f84cf4e55020c9c91e9c327417762b130aed827f415fa235894e9c26ac3ed6377d049a87c725da71df1044d85a6c3e661eb30ef982bac48613cd38b74833a42b4934d386008b0e4562631909469cfd4c648639fc9069ca88c2ee93f538abe8bd4e73a239fc9ba9cd90442712753866b8b54a76a70b950fba4ad4e3be217f1050848d4e3f9e177d0bc74b54e18ca3b03063e88c8c5e263a530b8782d14128a16df0bbe878ba74a70c651f498d14c50a6158f04a2822ba68a70c650ef382514182d2853863288e4c168a0945065785cbc2c5e09b7146a8b62469d923938632822dc181e0d0f0b478351469da0b8f04be8c90a7d270c650bbe875f46126324311208924c168a08b70ef38343c69d924938bcf8355c17ee39fc9849c31942b1e0b45055f4bc4e166e39129b89c329419c927138b498d5e413112b1385dd821ec2bb6163b04b38799c75c1251384548b93272273be3053e85df412fa3a430400822741a2a0c970b3b82c7c12be2d0304d5856ac3e660cb304758326c163a1f1d0fa187bb4182625949df1c8f8c58d12be3845b83384136d23e38400877c4113a1e930fb5823ac15d616eb0f99832cc3d6615b30ef98582c10d61e6b0acd8596c2ce615ab0fad85a6c2c562a03168187d0c520632430ec18260c2d060b5d0ebe823742aea1f750bda85fd417ea1df505f08294c790a15c50532830942f8a08250508878047f461f090516823242b1a09cd06588258a7f4708010ef8878043e1208c90b18832c411ae0c371f918f28c53460d3710514a68e18020c9d044a83254125e0a6f040f856d476fa17470b1d87fea79470c01064e824a416521f8f04278d564621920a38b9b8bc8a7e470ce10b6b4bc8e2dae35590aeb8275c2fa23dcd0f7848c8e1002089d0b8283594644616010f0083404166e3a430aca875f43eba0bd715c14a88e4fa20c9a9911cd20c196608b305f98212c2b561e5b0fad8a80c5a060b370400830043be2089d0f498e90c16ba097d0ebe823743eba0cdd0aba85b4c2f6a2c69057587acc2d36) (ReplayFast.packedGroup 6 0x3baf84008f6bc11020c811be74f6be735e0ab704a785b3c456139af84008df3c2cee0b1f068087c04680136af85eb82004113a2e2f0f40830a42c5217e7055b85b3c3b9e090104ce88ac43be61f33053987e2c3c5609ab0fb58226c2eb21f4305088260c64b217750fba82fd4479e091c9717c20047f9e0c970b3b8257c11be0d010f808d0043e6609ab044d8b40c3e860983192c4ff3e166e37ce97e7c7ccc3be537cf85eb8ef3a4f9f1e9504c04ef3e659e161d0f1b8f73a479f093505ca4f73e5d9e0cc3064d832cc2b562a0316a74c73e18ba0abd1f67c5af43f992ecf96a7820043be21ee10af08833a659f30cf0ef8822743d260bad0bd6821b4501e091c9867c5b9c5a9d20cf844e8a80c13561dab124187ccc3d661f5d1a4b8336c2da52d4f8bab877c43e121df30bf987fcc417a1f330b59856cc1136175b0af582d6c5571224f95d282272789f08010ef888eec490e228f054085a0418a20a510f04824247d1e0d6504968aa3c113a1f1d04758c90c741639d1065987d743eb616d29f47caa3c125a17710f8e8ea3e4da21ef29547c59b4741623489147c77c47c1e08090604828243cda0cd71f874c23e18c208f09047c7cc42ee13f0f9d078e7f4761e0c7d1ce84ec3e113a39fd14698c90c741639d1046e87d743afa0c2515c14c43e13123b7504a94f83e562e2a0f058f8257c741f244711a44a83e3be2089d0f4989fdc175a086d0b6788904501f39d104758c90c196608dd0ad5855d24fef08010ef8822743d2620770614858a42fce094f048085c04133a0b9d1cfe87dac11d60ceb05758e82c3e660cb30b5987acc2b26166d0ef98582c10d61e6b0acd859cc1096092b0ad5821cc3de60a1b0b4d885643e1223c90661827b450ee32770fe785cb4170a0b7d06988a9de18c21f70993bc578c11fa0b2d15a985dd42fea38778ac68ee1250ef1f7d05088ed4a40ef1df10f498895c2e8a1f450462833142e2e0897053b8353c2e3e169f04cf8767c62ae179f155b858bc2b0a3a87123088a1a556f24b70642833942c5615b30b7588d22496f0bef179b89cdc3dd620b78f9987dac46912f37863e8e74446912737999b821bc3b063136999bc31943b4a0cb90ff48c0dc193e0b2d1b1b8c4de3e86169b0f5982bac46913637844e85a0c18ba157d1b8285a5473a20a9b0b8e85acc3fea08ab059a4c0de18020bf1063282274193a2349047582bac2dd632431ce8832cc3d6615b305ae833741096169b0b1585d643e8629030b578320c3d0a176f063485894133215fb05fd8576c3fb609db048382e1c164e096705238c9ec12720d5d1bb08785411c60ac9058285c845989315785c283394450e0a2b0f9987acc3dd6169b13208330a44af1df1044e87a4c552e28d31cfe87dac11d632431ce88e82c3e660cb3054e823743eba0c7d0ebe8564c2cda1df30b05856ac570621590f84855d414ca21290bfa8e612552f08010ef885b842bc23f1711a44d25e3d260bab0b2d8294c13061eed0b064fc5e113a32431d0582a742cda3338958bc20043be20c650b828805c11020c810f70857841a120b09150b8305c1a8a0d571b758e05a542f34170b368a80c2b563dfd12414d05e47d6283115e54e05e2e5a1f1d0b3688cea402f0c6518338c99c450e1f330ef98582c2e160ccb0f758566c7dce3ae704a782fbc750e1f850b174fb9e18ca16cf050f83114554d3ae78ef8831943e1209ed1cfe823ac15d60cb30f5987d6c2d360cc30fa18760c130616831d05859b46ace164f062287e1446a5356786328c90c4c8228311e428258c2f8a266706a288a324ccf0c651472829143bdd3267863282c7c12be1fef12238e074188a172d0b6f4c19e484e2ba7058f8257c2dbe24470b968e072574f22870f9985ccc3be6160b0b858252c19961eeb17138da1c554e24a70bcf8a40c4c823de09553c77c43d260bad045f889046fb239d09253c77c43e1209ed0652824c411920c9104488cc9c2e3a172d12494cc9e113a16eb1921856cc153a162b0ef48e82c19ca1df90be285ae25c4f08010ef88227414521e2904a785b3c3e120ca50498877e2484f08010ef8831941a8a1e4510e387a04129e16cf062788a1c73fa1f330b758e82c3be615b30be287c242c56371290e3cb31c450e3f870f99831f42e661eeb1b4385cbc2c5e2f529663c2004113a1e93068a82c542e2a0b1f04af834043e0208ef12238e074648e166d0ff68a86c130632590529832942cb61f33053987f2c13560ce505ba8771414213247968182c74135609ed0f998d002488f08eb1d05832cc2cda15ab16814fe1e113a22870f9985ccc3dd636870b97858bc185e39fd14698e82c648639d10b3685f14144608dd15c14da1e751232871d43ca40c50623de09943cd024690d22878fe587dac5206348791208e7f2490f089d0f4985e743f3a16c30f618270c10a60c53052b87bdc2d3a159d0bc98b1ec5de639069283c5d44130139078ef88b5ec2fe21e6d1c034f81e18ca0ce305d2821c416093a07860083194193a0cb90bcc82e641832081915ac4e01e19da092d11a48dfe43ed60ceb066187ccc2d661e6b050d8773411fa1f310ac28c7ec3c3d39fb8fb58f5cc3b9931fb857c8abea43f70bf10632827942f4a0ba519ba8262255f71df1049688d246ff21f6b067585bac3e861f330b59856cc3b0617330ee587bcc2c5615a51d4483394171208f096bdc8d243ed61f330ef9879ac470209ed0496834c43b99367b863d826224cf71f0705c3826e41209327b86008238416c20c40963dc77c42e5a0b85048985e6c10b61f330b59877cc19d6171d0f8e827b43cda1f0891ddc77c4113a1e93119982eb414da166d0f368af6c49760ac30b6187b0c2b1e22bb15058d76a45770c65184982514763608ae925dc200418ca2fdb141d8e0ec168a094504228f4ec6a760c8106ab88cee47d63c1a9e9dc5e7c65d6162e9a9dc2004113a3a0b11f58a8ec162a17150b3b85b7c3c5e177d1c054a8ee100239fd124982a042f6e264113f68c07270772a0b1e8d4a0ee116e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb30f0d8216c2d360b13066182d4c471150e1bb3093d842f4234090f8e9b9842e394f61844e87a4cc0c21f1d0b8e955843e666b6186458586c11360cc304618234c1a0608330f6e8294c57123aecaab0c20042e6609810ad09b982b2c31f490ba9882fc7da20b12a8b0c7a4c106617d304618f0c41a256e61857685bb487417661844e87a4c17263d3b148187f2c18562b6f0f9985acc3dba17330b458ebb2b8c31f7d0bbe85f7a98c3089d0f8e85c7415da16ed37d08fe146e920cc30f9982b74d7416061840087dac68121f3325d05be863d260aed0b768dd247f0a1f3306618586c47496ba18bcd82c4a974315a117a85ce8610660b82a9d0c55b43e661d6aa1d0c7a4c7f0a3749066187ccc11a668c132d0c586c1a0545a1b0e087a343f2a2e6b15f58d344176951a19cb08c602c343172b04559fa863e6616b31ba4833ac3e3976a18b428221416dd66a18f998322c19317aa18bfe8324ab5430c0104f885b042de172a18f4682ed2a5430bf106328264c138a0c6f0f57932866de208b930505528618ca78213f9087f942bca0b450fd7875bc2bb260a1a4e08576c2c0d7f21ad9093c841a6e4920a790c31943c7e0c3f0ab782f7c864217aead90c3194147e1faf049f875bc2fbe4321845c87a343f2a49c13e108576c17b60bbb0f238776c14f626f11b845248618020c65064e9a7042b5e1edf0b37822e4938215db04139f08417b61ddb0ee385c9c18821d8d06ae82f4412aa4420be10c5bec1a0e51c0b610c32743b8e17270ec683574884308a305265e08617e20c650b078283c117249c10aed8581c2bb20be531e0824e4123216fb0f7d827ec17b61fdb061d829ec2ef61dbb3ce058f0617e20d07058385c1c17b61fdb061d829ec2b761f7b3ce0c26242ce209c8b4e0deb04c38149c1857d8241ca3830919049c5870618022e6b19cf8c604164e0ca70aed858ec17760a3b18c85eb0618ca0be5060a8afac18f60a7b0f3d8576c17b60c3b0b0385bec1a0e0a070aec8246418b2163905575a306113a1edd040182a64767e1f3306455fd0619da0b82afa0c2004113a1e93046992d0418521dcf054c8294c5c7e0c8aa5a0c7a4cda820c99064587ccc2cb60b3705295b50610021df1044e87a4c117a17d92a2082a6419160a8b0f99832cc3be6170b0ac585aac17560d1b0b2d8212c3c360b83052985a74b8822381065287d24169217e904909e102b8831df10f368212475be0d02aa20c22743dba0b3739c05e106181a0a750fda5a106100209810b9987ccc15e62070a020c20043be60bf30bf987ccc196616b3057982f2c15663cd304c087d0440e17381844e8dac43d2563818b59857aa87031f711d4785c72bb031f4104c05b6061002089d044d8326c1536169b0f99832cc2d661eb30b9987dcc3be6170b0ee585aac1756086b0f3587bac2b36165b060587bcc2d160aeb054c8326444820c292c8085b9c9a020b370bab95206d6021fed2240c20043be2089d0f498294c6e92166d0b5283294169209490fda85634b6020a9d0bf482484181a2bfead80cc73c11396b018400877c4163a1f490f848f34c13021f4105a0829229a031df10b8e87c743e920b370bab8dd22b2031e930bc987f4c146609a50f5282a942e3a5c013d0093806113a6201062e85af413d25200bd00c20043be20c510528875c4116d5201849689ffac4030801044e82a74e8015c018400825c4f00274018bf482c04124216211dff5e006113a16bd04f498002900309f11f48876c4188160018400877c44ffe0a510f2887f324fff16b11dffc56343f992bff8ef8856943e923f5f0ac6878b412c61fcc9cffc20043be2089d06148d02418ba0b1d0f75827ac2bd60beb0f3687ccc196616b30ad98322c3d961fcb0f0585fcc13660c99067287c2470e6098106108588411912d7f84008227411360a9b0f9985acc3dd6168b062e830a41531267f8ef88227418060cc3044d8326c1536169b0f99832cc2d661eb30b558272c2b56168b0515821d415320ce50eee87aa416ea1f890512496fe18560ce514dfc31242ad931bf8ef8822743d260c5d1a048200c1986089b0b4d87ccc3d661df305158339415a60c251d6882c72417f1e93061582a6c19ca0cd306614ecfe113a1e930f758596c14a629031d43830ac3dba16b30b4582a62427f089d1a3089d7a5c7f1f330b2d4d8fe113a1e931a04889046bbe0c5d06018330c750e089b064d82a6c3e660cb30b5985aac2cb615ab0b45821d414a60a990b36877742ae935df8f4987bac2bd61f330b5987f2c1136095b14818ff2419853adf854c82d642d1608590b5982f6469bf0a9b04614937e1002177304658afba61bf08a90ee2831e27ebf1df1160f8dd7e3e92171c93afc322c3f96161b044d82a6419ca0cc306ac8340a4abf0ca50bfc4e57e18020bf10af8827c417a215d10ad882ec469013a5f860082fc4164e1f2706538576c3fb6163b05dd859ec147615f104f8856c41762279f984f82622773f1f951b844ae7e73f6171c99cfc300417e20c9d1bc58c47c2be209f105e88574418821eb11f8f4ba7e3eaa09809b4fc32741776087b0aed858ec164e09670f338dd8415263351047183572613f1ed106204827e19460d5c9f8fc262418f6167b04bd8576c3fb6163b063387c9c2ece351f9bb085a4c11461723110f4c47e193a0bbb043d8ac4c2bb6163b045185c8c164e221f902583572783f0c2104c04b07e3ed60ceb057587ccc2d661eb3068d85a2c2d360c99046185f6417052bef863c829e43e820ad09ef7c32742ba215f105dd821ec47a615db0b1d8228c2e460b2706ae8cf4c40952aef8ad08f3b265df167b0fed85f6c3e4e337d19e98b89271df080104a085ea261df0c79053c87d042f512f6f94d08c6026edf0801064c825043e312b6f8415828ac46df0cb30f598786c2d360d0306614e5be2e4e1f2705ed87f6c1a0e0c07062c878e24cdf172b0fb582cd43cea1f1c9137c588413013c6f95688200258df3c4f0ee482f2416ca36af06618226c3e661df31dd78295c7a05) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1feb0acd8596c3f6a158d056b9432468120d3738649b8a45cd673f0af14c82fcfae16e298f49834dce1927ec90ac99dac4af926429058e8234c15a60cc3054d85a6c2d661eb30b45828ac193244810672590a6d05216b3054d8b32491916829844e85a2c19326d89045e827a42d7a0ae90b1b8283413da0a90abe4c319417ca0c1515f5831ec2cf615db0fed878ec177616070f238209c2fb60bc70f939cc24d11242890ff685a6c2c6e1eb31769828ac184a6d8106725fb263d260a5336648afac18f6167b0aed87f6c3c761e470bed87c9c15da42890b1b8b324b6e20a6536c05b3263be26cf104619a324163a5b71172283124db0168c98f7692326db121636b864d352418c950c98f4985a84881215930632822743d260d3730c494524198608c316648200c11a61637062e85cf4117a1f3d3aa49b6249a930b4539f85d52610020b1d067585acc10e6168b1bb7821842f821fcca8a4c2fc418ca1e93064d82a6c2d360cb30b5987acc10b60a2b05759be24163a0a6d0ba982b4c12da3749067287924194a1eb90eeb8937c108a15d70be8857c4177617bb0aed82f6c18f61d7b04c482c4463a16f898632822743fda5d8905a2821142c8a1f370eeb8575c2f8a082314218784c10062160aec4d8a24db131e8d0f16830043be21f370b76987043e1215810eea856244a921eb4b0c4c3194102a2beb063d859ec2bb61fdb0f1d82eec3c8e08270bed82f1c3e4e7309214498a2619da1636a144c3004193a1e8d0f5a82ed42baa1dd506ae83104107a0d1114b05a2261802089d064e8330c59921ffd0401858dc18ba1e8d0b1e87ad4176a0d5d0eea820f4d6130c41068885762e613089d0f499f824198608c3166482d4c100608d30b1b83174163a1e8d0b9e833ac176a16b318c08216c3c261f36bf04c7a4c1936169b065987acc14560aeb058e829b42ea60ad304b68dd2419ca0ca50f5c8775c49be15d70be887bc4109a17b10ec65102618ca1e9304c98294c3ba60d3729f88585417ca2beb063d825ec2bb6163b0fb385d9c12a61f030eb68574c2e4673f18f1687cdaa7e36cf1046182a6c2d6608730b458216c15da08010632822743d265b71055287f4c134a1ea50eeb8211495e209410b8c821843b82082130e087af43e6e0c5d0aee8784a95e3089d0f8c8f1bc2fd216b11f675f3c613aa1e8d0f5a5b3c6113a1e930541830cc13060bd30ac1820cc18ba7d710b598216cb6e20cc3056e87b743c260d3706328275c2c6e1f3705a2995c2b6e31df10b4d8b9143d660a2b05759bec419c97d718ef8830ac2ed60ceb06728a6fc163965718b458216c3e323c6f0f0987da43daa1f370fe6987042c621d910eea8dd429ce31e9338388294aace308010ef88227410160c8b0fe587dac3e323c6f067282c74117a09810fa4831743c8216410af5829242d6617f30f845a1c63c2609f90b3c5c1c63be21e930619820cc19ca214537d8c312416394fb184008334413020991069051ec63be2089d0f498330c11861edd346082a6410660c330b4582c742d6625bebad8c5af413d20981061b833044d0159b18b16830dad363089d06458226ca3630c99045e8230a8363089d1158889e43be608bd33505dac63d26159305c997cc41986089b064d82a6c3e660cb30b5985ccc3be6170b0ee585aac1756086b0f3587bac2b36165b060585a2c45620a99064c8c6fc14ca5480af98c22743d26080306698234c18ba1eeb04f5857ac17d61f33065985acc2b66080b064587f2c179617f304d982a64193222b13c98dac0419c959318f498adbcdc620d03148182a0c2c367e31971f8294abc63162d04ef5b8c6113a0c5d16bf87bac19861f3332d05e8c63c6e43910feb970c294636fa10b8e5c8c611d6236f0575588c619661e1b06815f0c678c23180ae18c7a4c89a2159305c99c744dfa244318ef887a4c11a60ad3066185a6c7f0a1eb3051582bac6ebe0ce4b7e8c2004113a1f1d1bfc87dac19d6340906618230c3e6616b3040185ccc10d61e6b0f7585a2c18ba158d045e85cf43e7a376f04c085f04179949d19e308791ae3a30801044e8772444f222b11fc2877cc17e617f3066187ccc196616b304018322c12d60ab30535857ac18ba158d045e85cf43e7a0bcd1bb78f6e4193144d18f4982f5c8ea20bc9113c88ac43be61ff30f99856cc3ad61f6b05ad855b414a667518419824728ea31df1044e87a4ccca21f33064587f2c3ad61f6b0b0d8226c3e3a171d06618230c2ada0d03041983124153a1edd0529833943e321e5b0bec832cc16367f40a728c7934164e15db0413599463be21e930695821ac3cd61eeb0b2d8563414a66051254885c7411d60aeb0b75832cc3d6615b305b585a6c2c56156d04618312452116051844e87a4c3e3a37f906758330c11862cc90b59820cc17a60a830b45831743dba3c6f0f6a827328723509131089d64417ae5be0a6c8cabbc100175918ef887a4c3e3a171d20c883024172629030ab6820acc3230cb305b5506463be21e93264887ccc2cb64a910ac98234c15a63749066187d2441c14a918ef887a4c14a634890419828cc189220e1046153246113a6b610f49552462cb664918ef887a4c3e3a171d28b08294cb2c23748a848c2004113a1e93068a82c54163e1e9d059a85cac3e5608ab0f99832cc2d661df30f0d833ac153622b1066188e943e396d11840082274145a09ad0f56971848c220d15058a82c7c12be16df0fcf82cd42e5608ab0f9985acc3be60ceb1158931828c231df10f499f044175a17ad04ef82474c42334090bd098182f82308010f4992b843b920bc930f096f841726179f3bf087ccc2e661eeb2ff088ec4130217a11f9057f8611562bc10b598d37aefc3089d0b0d8226c2f362045066156f86113a22b1113c877cc2fe61f330b598322c3c56172b044d82acc2bd63aed066187b7418ba08bd0f9e8ddbc2f2a0b34b0f0c7a4c193e17df12c0889e43be61ff30f99856cc1136179b05ad8d82419854ae1844e87a4ca1c20c9f0bef9318411d60ceb0575832cc2d66) (ReplayFast.packedGroup 6 0x1df30f758990418521629048085c04fe0a50852442c5c742dda6304a842c33ac2d66087306305fc163be24759069887c243f8a63050475833ac196616b3042587bcc16b21d89047858c162e3a1f1d05768dd22ba0b08010ef8822741502168106288294418ba5a050bb85a41610021df1044e85a84c7f2700525029a81415021681062882944116e0c5d05b89681660f21eeab502c7f5ca4094a058be48c564111d5205866b877c4113a0c5d16c487bac2bd6171d0f9985acc52b216ed057985fcc170a4d58b802c77c4113a0c0f04db85e3c3c5e17c905c2831745b1247590f75857ac1a621f330b5982bcc2fe64d58b1fcc25c487f329591f91834babbf31e93377c926e4e1720cc30f018280c14a60aed0bd185c7411d60ceb065985acc1336085b12605bbe610021df10f4982a042d020c510528859443ca21e0105808b624ff721f650ec282a14130a0b850b8e87c7475d617b705db822dc15da17770be88294c137e1e030ba9859b419861d77044d8326c15361f33065985acc2e16092b0439822ac10b61613043182b3417d251790abb87e84116965798abc824128af30bbb0fdd965e62bb60c3b04ed85fec53e15179851a87ab43f2a2be30f468765414c2087f0bdf87efc3d7e1fff063f85ffc14fe0bff0b3f877fc3cfe15ff04bf827fc3afe1eff0bbf82bfc19fe08ff0fbf85bfc16fe1dbf05df855fc180a15bebfdcc22743d267db905298780c1986089b054d87ccc2d661eeb042d8344c1626086321dcc7f0c18b97db9857685e8c1a261dcd1eb985e6aab73173d0f9e82f328b730801044e82c543e2a09cca4dcc7a4c3eca22b10ef987ccc1136179b06618344c3c0656b98bd18294acd731e0311e451ae6181e15ad065756ae63bce15ad06ab52ae6116e15ad05fb54ae611ae15ad0f9b50ae67812089cbe5cc5a0c19aa080cb65cc7a4c1a56086b0f3587bac2cb6158d16648294c15da49d8b85cdd8e46ff150b9844e87a4c198608c304698200c16a61f1d062e833ac2e7a16b3271c56ce682725d39044d85a6c6ff21f330f59879b4cab15d398f498330c11860c033e2c82a0c14a6165b04ad9a4e63e6616b30f4d85e6c2bd63cc0a09cc7a4c2b26160312428330a9c73085b0b095d8e61136169b0f9987acc15d6171d057685bb46e917239a21c948e680721f1d1bfc87dac19d608c30f9985acc3dd608ab32ec510e6135a16ad0447560e6100208b10464828842f995039a5ec9576480735ed90b8e87dac19d60aeb0f9985acc3d661eeb045585a6ccbb208c2a5ecc7c746ff21f6b06758230c3e6616b30f75822accbb255d98b56830dacbb33db11410517667e422e9f045a567663e7a173d04e6527663d260bd30541827343b9a17310f6a57b66113a1e93057685bb4c3423f85045a832d4198608c30f9e85b7411a67c58b16cc327456267cd98f918328c443d6cd98b2d92a4299b30af3106488612a9b3089d2a4887ccc1136179b06618230c16260d13056e85cf4f8b17f59b0d085b3411696f598f498596c41721ea5052959d66588a0c64a3acc7dc487020af30f7985bb415da7ea0a9acc77c43d26084904ba9d962bab31e930ac9910c29ab320c90f845d5663e4634a4aaacc30f45f19655985758ce228ab315db0b435e5663f2a72a0acacc22743d260cc3046182a0c3e7a0a53045a8234c115626d10f8e5d96611a6156cab2cc22743d260cc304618dc142c067c59054187cf414a62e3f13375f166113a1e93062e9ce043dd608331fdc591661aba17030f2a8228c14796859858c9016290b30c030b018b4c2a0b31e6d10c25816641a60cc2a02cc31d4da225c99063e87df42efa0d37056b87d5c3e6e4b9915f59d66297330c7b0b3d825ec2bb61fdb0b1d8319c3e4e1767334c5d666b5320c0105f8831942f02095106a885fdc168a311f0b78586663e120ad30fa483392bd337c99394c5ba66113a1f9f12c08aa2418b96699863283274168a351ead4cc2b5cc5324a998f9b9ca6618ca0b4519cf58a66186e1f373e4cd026418c95c9986329e8c43c6e59b1051a87e5417ae4c1904bb85d3c3ebe7f190f1685b7c81330b4517355fc6618ca66193a8c8585457d60c7b0b3d8576c3fb61e47063387c9cf4325319864e8c6042b6a169305498228c177a0d5cba8cc2fc43c5a16df30e08ce7c63020b270f938576c3fb60bbb0b3d857c413e26e198ae88e2829c330c65069285744c4316619863282d14f4331e2d0b6f568663d260a5306818596c3e66161ab10cc2db42c9142198be28208c3c2630610f3c53066dbd215c91158877cc2fe61ff30f9985acc2b660c8b0fb58226c2bd60b5b06618b324ee5216a10fab82b5c18ca0d370b1b87a349a9273f130e08ce7c3baa318124e887ad2dbd31f5738f4537a62e060d5cbaf4cc604623d55e9864e8310c3d6a0bb504de8c6042fba0bfcb8f4d6ca43e661fb305398202c19161f4b0fe587dac2c36089b0bcd8330c11861ffd3b9485a8415ae0801060082274193a0d372fd4939c4e0e20d030f2d8256c1ab60b5b054e82d743dba0add065985acc3d6615b30f8c8f1bc2ae60bcb0bd582c6c15661eab0ff9826043f6a0a410f209a1a482d22beb063d859ec2bb61fdb0f2385f6c3e4e0c4106ae87f542b6a318139f8505a63be2446910a282c742fe2158906248952419ca1e790bec8575c2b4a0b83054885f442bf20c0d0af88784c1aaa0bbb0f9b9f0c42b6944698ff69b62469061636b434c3194168a08450b2287cdc3bae68710aeb57ea63be20c650f498234c10060cd305a982c7419ca1f4926a48200418021df1044e992a418ba15eb05f585acc2b6617f304d987c24ace21f2904a08784410c20a490ee082d44955215f105dd85eec2bb60bdb04ed824ec18820d110ae052aa618020c6505f28305457d60c7b0b3d8576c3fb616070bed9ac22c953089d0b41822f42e7a16371bb78784c10c21f370ee091684c3821e472794cea8457d57729844e9a6c4153276b10f6e9b8c2b65309730fb9877cc2e16094b0ee5834ac2d560bab0435879ac3dd6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a3050a835742c320b98a4dac300417e20c65064e8319c14ce15db05ed831ec3e0e0b870f438262410e23e070682828642c3209b906208357415465115061882da43bca0cf8aa5ac7a4c14a6165b04ad87ccc2d66089b0af58a0c4d3620cc334609ce02be6b1d710f7c833929e6b0c41061882932ae6b0c31062059cd616062f44a39ac32742bf61dfb0aed82f6c164e16a7319ad2c541ab94335844e87d0c3c7a0cc2b69ac563417994d358afd877ec2bb60bdb0f8387a1c2b727094b49ac7a4c3ea20bc506729b8d416a61e030bd4879e2dc6b1e9305298588c154a66358f5c829e28c6b1e930f8e85c7412da2e08a51ac5cb44c8250b92a6c588d6189229091ba45f0d650621eeb05f587ccc2b660af304d9960d2886b094717d288d92b06b48351bc597552906b08010ac285b9c8faa092d1bd897f564a0e08f0b7eac2234191a0a8d0b1b91254146d47d58ef89a7543ed60ceb0f9985acc3be61eeb0f7987c2450623f232b6a9fb541a62092d31f287dc43d0a15d6b4ead9b5483a949d58aeb8775c3d0a6b14b0eac5d743e8541d59bc59fb5664f616d6af6ac5bb47a196ed59f9195b529dab3f23049695b5652b20c0eb36ac77c43cfa28310f75827ac2bd61deb0f99832cc2d661eb3057987f2c3ad6096b0ecd85fcc12b6166b0f84903546f1616ed068e824b4baa940d5b6aa82a34103a0a1d3daa85a142b0a5d5531f28575af6ab1df13eaa83394194a094904d28258c2b1a1dccbeaadd1543d255d5593788235adaab378b0ef889bc411ae15852caa9b95419c959558f4982b4c14a615ed1e8654556a32a4e550fbe830dafcab1df1050e8bd22dcab094913d853956c4aa4b94bb2ac234c691156558afa8b1baccab161904cc5195618ce0a670aed82f6c2b8e0c270ec687e32c4ab0b370b738335cc8aa0c36b62ac347419ca74558569855b2a8ab70550632591562d1a0b2d2cca85d5c17ae1fd7282a5c1561a8a22b2a82ac77c43d26224f0f75857acc1ca1f330b5987dac2fe6095b3dcac7c742dda0aed19a452e562dae295905be8235c18020c650bb082584128a0ad70f9b834dc2fae378b06205665612be09df112089744449d51958ee482f242f927c95066b82cdc2dce1757254a857ac2d6617f30f1b82f5c45614a95b14a8a5643fae224eb14ac34bc3c5e224ebe4ac75f43cfa1f7d0eef87a5c3e9e1577374c512563f2a09d50b5a56256153209f30f5987a2ae12b0c650b12831a42ef140958fb8883241a921f08b78ac298c3e620d130fb88296c2b6615f2bd8ac24b43e624758b58ac7cc43ee14b158651875a42e060a3cb18acafacedc9431586329305419395d15b1f28c9eada2b0c01063283274a22a6de51bb082ccc12ce34a50aed857ecd1c9511586008327418ce64e50b3357856168a094506575385618ca0c9d0b0a8305457d60c7b0b3d8576c3fb615fb063387c9c2f320b990549955642d254c15b00a8585457d60c7b0b3d825ec2bb61fdb0b1d8319c3e4e6ce4b00ad17946ec24ae53f728327417760c673b7285a4c2cf6097b065187c8c3fb6163b0f938887ac7cb17db122892b92fbcb16931abc8afaadbcb16933aac9d79699ca0c9caaf2c576c12ce3760a2f2c259c16ce17670aed87f6c2c760bbb0bed825ecedc97ee58aed831ec164e70e53b72c300417e209f10af88774413a23f08b572c7c843b314ae5864e8276c147615db0b1d8319c194e6ce5be6c85a4a99cb0a930b4987d8c413d64e58aed830ec164e17fb3472c5e6477c20b98b872c21ec2c7662d8b072c7bac2bd61f330b5987dac2fe62f04bbb2c22743c7a3c68b3b2c22742eba0cdd0bac56d96139a1dcd0f1087b52e6cb08010ef882274bbf20c7d0bbe825f414fa0b7d348294a943b920bc90be482d943eca5fa50f84877cc17e617f30f99832cc2d660a73068587e2c1356175b0479825ac2bd67065062e82c543e2a0d010f8096194183a21850f0185b4c5a0608233752561962b9a45b9053185ac2e0cb0801044e830a42c52090115d057e9610021df10f4982a042d020c510528859443ca21e0105808b6244c821eeb04f587ccc19660a73068587e2c3e96175b0595825aced4a1dcd048e85e8c3bc60a53053c8780c2cda6ea58fd48584419b176a58f49833b415da0c1d0f6a8294c179a1e030ef185b4aa54b08010ef887a4cfa8a5f45349282a042d020c510528859443ca21e0105808b6244c82171d0f8e8ebac3dd609eb057687ccc19660a53068587e2c3e961fcb044d82cac12d60b1b0f01820942ea61ed50fa182f3417061fe30672829e417b21fa9335c5a4961002089d0f499c2e4b18a7bc50b8e87c7475d616ed0576829b464b20a5339129831418521629335c5c89618ca09150b4b825dc2e9e1f1f06af8337c3f3e1e2f0b2f8317c128a1ead0fca9e5643c8e09470aed82f6c18f615c706138afac3b1a084d33e2c2f442ba22548bde2c20043be2089d0f4987dac11d616eb0f99832cc2b661f730ef9879ac1a361f5b0b159e314162a1f150f8094b1419da16ed057687c246e920a530fe28780c2da61f430ef18284c17060bcd0672822942d6152c58ef887a4c8b7215cd0ff185e8c14c60a530b588209412920ce4bc62c335cc18958c58fc58212c3e660cb3047592212c18b1df1044e91d143d255f458ef8822743d261ff70b87822dc8e8b0c5d16c4857ac2e3a1f1d0b5985bb415da17f319a45f51610021df1044e87a4c170a5d05385c98e14162a1f15042e834043e025f850f99879ac910a08eb0675832cc2d660b0b042587d6c10e61ef3322285bb415da34010529831843f8a1e03047887d443b121fa9066c591163d2615cd04e6834c42f461de31a008294c6e921fc53fc2c780c2da55f858f4987ecc15e61f6b0bcd85c743e3a0aed052985d4c12261ecd153b54e162b820c40b1c2c20043be2089d0f499f2143e661f8b0fe587dac2f36171d0f8e85bb415da0a530f01820942ea6096d0fa18339412261f09053182fcc2fe60cb30b5982f2c2bd615a5132082f64185266b8be42c2004113a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x169b0f99832cc3d661df30ee58596c18160a2b27ce82c74df3a15932fcec3094f2616f9dbd7a87a4a9f3b1df10ff68312412da1e6d3f3a5ee761002089d0f6e83174157a69b1045e82ba413d21ee90f998230c130216ab0b2d8edc419360b41066087d0419660c0b0ad58786cdd3a1fed27005ba763d260b1d05248309414a60d030f76979d2b53b1d73050585f2c18560a9b04ad8230c19860c83200e87ff4c13a1f330496878b4196e1f0f040782c3c3d1e0be7258e58276113a1e9306459a6c415321edd2d8e8564c186608331cff964c2b63b1e932f988294a963b0801044e87a4c2e660bb304a58332c3dd62cc9340e82c7411da0833052997cc4129a162d049683534169a174d06698580c16a620bf0b1e822f43d061f250ad28326415f21ff9054585ae419664fb10465829243cf20be105a087ca413021dc1069087c44a941681d8ef8988d43d25701d8ef88d2243e9220bea00ec7a4c3c061fc514848294a9fdb0801044e9cfb418520a2904a785b3c1132494d30b65cfb63d2649ed22f69d7b417261f930bcf87614895975edb4f6876143e6d65ed8588938628bdb2241045f87614681169edb8c698cb293db0c6520169bbb42e0a0b45389695bb4c6596eed8fab9abb4135a772cab76c7a4c17261f9306878561489596aedb97685d7ce9d972ed860090bb4108274eca176db3b4feda089f3a765b3b6193a095d3a76d13b43b5a169f2096513b6d1da1d9f0b9f904b2d1db50ed06a787b3c825950eda7b685d143d3e412cbfb6d3db42e3e0b5f209653db6ee5a097128b687e5c1a7e22410fb5833ac15d634090f9985acc3d661685044287bac2d1608ab0b4d85bbc143e08c339d68277c196a7a6d045a545b684da412cb0b6c7a4c1916168b0f9985acc19d60a9b0f8e85c74ecaa0cc2bd36c2004113a28210f9e8248418ba1ddd044c509b610021df10f4987d14198a089704cf8582417261f93225685a14110a176f05f79ceb4193e6bad044d82a6c3e6616b30b9987bac115623b11f9082602d75b08c32cd68330ae75b45ad137890c5463020b270f938576c3fb60bbb0b3d996b657d6780ca2d6c28ec6c1663e4acd6c5f44d29a0c9f2f5687ccc2e5665d911d889482bd5b0801044e87dcc10d61e6b0f7585634cbb21f2b045582aac196616b30ad982c2c16d60ceb04c587c742ada2e81060190d32895b089d148187f2c18560a2b0f9985acc3d661eeb1d9f85a2c2d3651b1062e5dcb6e25a412d06878561452061fcb061587ccc2d6617332c4658cb668121f1d0b8e87a4cbab254b527468d222aa5b0c01064e829542caa0d5d0620820d44bf9712d8b47889042b0a3408a096c7a4ccc5a15851a0487c742e3a5d592f46598b6113a70b904618330c905a1f6b06758d0243e6616b30442821ac3cd61eeb0b2d85a2caa9a7f4d0ac6831742dda59d8a416c7a4c3e3a171d046988612805b1df10604828242b12718d0b82856142d0a08850fab9c8e4bb9a08d6a5e6c2c9c12ce31811d7058f363c9a748d1f7e8209abb9b09370b9b917329b9b0c650b0a8afac6af20892a2e6c2fc4132617ed2e2696334158a16c50f628227c3ca617ef0fb782a8c2fa21f790b438261c3b0e15db0fed858ec170e15c70f138289c899a1d8d291c83134149a0a9f0fca87db2899b0ce30bd883412b19b0d37041b87b9c2bae17d134a6948e4186d7f4d8400822743ed608eb133887ccc19661f730435879ac3dd6165b058585634aa9a434d862e8e1042e7a1f3d050085ac41799554d844e87a4c153a080331268294ad29b2e6b2b26525361916168b0f9985acc2cb60ceb054d918d411854e4d973585f44ac9b431518c082c9c3e4e15db0fed82eec2cf62beb0af8589363d2670b93c3a93e32b89b0c0105f88327412521729040b82d3c3c9e0a4f055185f4411f216870f438576c17b60c7b0bdd992329f1b0801044e9c2e415da08c3066185c742b061edd0fb5833ac3e6616b30b85821ac2d16158d044c8ae7c2c4217e8a2c6c2274f8b20c5d04618ca443dd5718d8f498d0243e3a171d04b697a36d9b254b52746c7ccc10663940ab46c2994db0208c32fa08330ab51b3181059387c9c2bb61fdb05dd859ec57d609f10af89b864c381748d98c087e549ca1648d95f582624136216f0ac46c20043de6168b047887dc415320c990fa0889babe1b1df1057987dac57e1770db5868ce7aae1b1df30f998322c15324041064c5ac3697322beaa586c2eec78c20c9d05dd87eec10f62b130aed830ec2c7609670bfd8799c6ec2179905cc955641525710d86008ef841939610d840082ac42d9a098106a082cd29c1b1ff5059a5d83610020d410bca5983618020bf11d9087ab4164e1f2706538576c3fb6163b05dd859ec14762beb04c4827c42be21eb110c85e03690020c00ac06c22b4c7ca6d14a406c77f4115a5d14a806c20043ee20bcd37fa97fd610421ed4b7face38410014ff5840087dc4196a1e2113e751fd658620ce4bdfac3194193a09930621831ec14f6167b04bd8576c17b61fdb0b1d8769c18ce1787064385d9c6ec20893055185f742e4609b90bfe8254c2b7a17a5048253bd618ca16d706a287cdacdeb166905348cf82f5eb0aed052956bd61002089d0f4987dac11d60aeb0b7587ccc19661eb30ad9825cc12960ccb0f758596c15b60b0b04658266c3eb6169b0b158b3249aea3749052983094790a0ce5062e8c90c114a1683049e82cf42c063be90548828041662693516a4535d6113a1e930ac982a943dda3a0b3bb285d745e1949759cfe8233ae2eb1f3306598252c11966634bf3adb604b6e15e75843a875d2dceb1df10f499c9d42e3a1f1d2a6c828cc189226411a1883392e4eb1e930fb5833ac15d61f330b5987acc3dd6085b0b4d899041a26787585e98230ab0eb1f330b59833aca9217075a85c8294aa0eb1e930b9682e147f0a1f1d251a825b44d6177b585cc8586414322b58a3dacb83418c97bb58633965e42ccd6bb58b2d8256c3e6616b30fa582d2c5ff17db586328327419c621fb24da8324c1526) (ReplayFast.packedGroup 6 0x56638b9e83172ccc71f330b5985cccb4c73a892c465a98e3e6616b30b9987bac11564ea2a131cec8464c2327aae31c3004193a0967106c82d9aa8c70c01064e855a413820d5d3431ca68415e1486394289ce8ae0c70c410fd882622c0c70c01064e831ec2cf615db0fed857ec2fb61f273bda85e62f747089d0f758cb8443420c5cb9d1cda7cf01953a3864e85e64173229f104b48586454c14da3860082fc413621db104c483104122235f0b4d1c300417e21dd106788274418820989050c856448bf94ea3a2ec82002ed471eeb129087ccc3eaa7aa38b95822d2b54715ad218a5aa8e14060c5ca551d16b464f629f13dda857ec636a15db0bb18238c97fa4bccaa51d488c864670b9291c8330c814650a3281c85f7aa14716ad0f9b5828e88720b8ea051d6ce4ce46171d241682bb42dda5075046b59c8e3ed650230f9987baca1716b238f4992f0c2b2650b922188dfe286471df10f4985eb43f5a22410b4787dac19d60aeb0f9985acc3d661e6b0f75822ac10b6169b04619388c19856e2385c28344a9c47089d32ec8277ce4460c5d056e85ab4117e4a2385c282c4ae44759d9044e5488e904622410fb5833ac15d61f330b5987acc3dd608ab0b4d8230c3d5a65d904ef5208ea4726bc2b811c7ab42fbd5023844e87a4c3ed60ceb180487ccc2d6672310b2d8216c15ba0a530bd18584ad7871ead061b52f0e3d2654d916c49df84e4ea7e30bee1d02543be15dc3858c9b70e3be21e9327f6828b4e58617090ba28225c14ee094f06a785c7c2d3e099f0ecf82e4c3f2656ed225685c143b0a16850bcf85dbc9c9a162d064f5cb0e18ca0cd72061876b43f2e0cf70f6787a7c16be0d3f0b9f88904e25a45ed1a0482d142d0a16ef2726978c281876ffd049b82b5caa8617050ec2856142d0a7b42a3a1c2f6c3bb57b43846b85f5c3dce1f57041b87cdc2e6e15d7069b93934b3616d43844e8ca243d257543840183172aa8708010ef882274681255032a0187c24cc06578321219c90c91060b1d0fa4882fc2d660ab30b45822ac2bd60a99064c9d6c4637d7243aa5a857b48f060b1ca121c22743d260c751cfe9910c6c7e159325815910e1002089d054e9a6c43e6617330b55821d49b061fed2441952d4134a62833bc1c2a0c11855783851a820dcdb054783844e87fb4910654b517228269411860cc32f01964c43dba0a98b6c1c5f5cfd054d83858e8d224e03a16030b59981642d160a99064c82d0413d20980b0c1c2a0c17461632bf41d620c18ea39fd3d8185bb4d3620b1d0f999220c15b654b504d28598c15061632b141c227411360a9b16bf87ccc2d660a83056d85a2c2c660abd064c5620e2e6e7082b441c260c11854883af8187a4ae1071ee7051b87e54125a6de9046b57c0e2b2608d3056995a3441c20cc2b381c300469020bf0bd81c2274ed62363f2581c26942bda267f062e8e7fc4a621eeaae81c2a64da070c990f5485aa44ca155038f49965f476e20a990f9982aa4113669b104618330c5d021e0336015780e1916168b0f9985acce03a5e28b301c7b5c3d26597d1db882a643e660aa9044d9a6c411862e813b589b00ee7020c33109f5d00e3c5a1faeaa01c77cc3fe61f330ad98226c16b608c3304e8330aa0070c6505f28afac16f24559063d5bff63be217f10ac4974f42e0a1d850ac285a14110a5dfca5fec327413260b2704b3835743d460952aefec24dcebfa1eb7333e5d7f63eae17d73cfe8235a8bfb1dd505505e7f617e20c65064e8264c3e6e7cfd04ae8570c3b860bc304ab859743cba15ef048f937342fa2507d0aed831ec170e098905d2826c41a097cfdbf3e820dc3dce54fd0b0f9aaf2a9fb0d37383e83194193a0c4337de85f44d29a0ce304719f1f4e6fa15db05dd85a1c3b4e0c6720de85bc42fca16050b49921f411f1737d85f88327418f60b2704c483574136216f10bdd8da7c17b61fdd06139b082b2fb0c8b0b45925f63e6616b30f758596c15362730bf3ed89f49cfa1f36b73ec2f6c2f0d4e7d85519da8419de527cb33edf4f4101d467d8f819ecf2f4fb0bf106328264c174a17a51887549f61546707cb13ec2d5c15460d16be3ec3194193a0c4305f28afac18f64b990aed85a1c3b4e0cf9243ec20f42ff9707d8f7793af2a0fb0c4305dd8769c18ce79bd3d505bef618ca73ad26e68f2f4977a15db06338224c142a44bca5dec300417e20c6504ed831ec170e780d04c482e9413620b052d50986f28b7b162d0bef5e6f617e216f10af8826c4490226f0a8dec7f6c16cd61bd859083102837b0bbb0b4385bc42c0a1f78a75ed92f4f57a56bd95f5859eca3424b98bd5ed7a645ede62bcb55ec2dbc2fa2694d0b168307ac57b7c99195a98702f97b0b670bb387f6c2c7617db04bd996b2c97b162d0577512f617e20c6506498224cf7ea09e50bf28dd841312675905b3826c43fb616f106828321c2fa209b8bd9ec264c6ec22f4504a952cf63c220a48b99ec22741a060c5d12308586afa7b5c4d0417574f63be21e931a049d97412e2763d058e8312412da1e6d27ce952d411860c33054183394427e082b30c891ec2ec7b1fed05768200418020bf1044e87a4ca96a0c253b58858f4d3621f330b9982ecc12e61df304a58332c3b96165b1db8858b43c5a0d4d067682d342e9a455d04618330c190608bd0f4187ff42c060b53064c82a2c2d160cb30b598302c11960c2b105f87c942b4a0af90ffc85ae49f621e79052487ca42d520be104c0877041a421f112d6e9f3743f0216890f44877dc16ee68590adb56b7618020bf10632876043bc21e1726508585af9bb0c013c6e82104169e09cf0be78333cb932084ebc6ec300418ca0c9d295096d74963a0895054a8297c10be1e5f0537826bc3d1a08b924e08bc243de95b5d85f88319413260c6d0aef858fc107e1e6f05d787e543d1a08b924e08bc2413e9455d864d82a6c2d360cb30b5987acc1816168b051582a6419321e932fce8294aecbb1e932d4e85acc15660cf3044585a2c14d6156b0af582a6419327b9d06618226c1936))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f6b057587ccc3d661eeb0b2d9bd642d360a53059e8560cc3aa0c5ca6a5d552c186d754b85169528aaa97092d044e87a4c2e3a08ed05768294c2cb61f330fa587f2c113608c306618c6c415ba1edd322582c641a6e1ee70beb877c43eae0ad7277a8861485160c490bc4833943cf208a520255912ef09616d6a225dbfd49d45784b9d449b70ab097604b0ab685c7416d60cb304755812ea7423488a025c2b5cc96616d6afc5c2f042d216f8b840d8226c11fa0cc2abc5c2cdc9b16390d04eb87f5ce17235b0a5c5c7a4c3be61ff30f99856cc11360b5b2bd98294a9b171fd728c55d62e13261e4704a38576c17b6096734c5c239c2ba60952b8c5c2534e6c9518ba82a9722c3be617f30f9985acc3ed615eb0f8e899043d26390d04eb830dc851675f304128234cf415428b8f4283214ae155c8b8f499382c2cca0d6505c287a14190a5b0b1c868275c186e570b0fb587ccc2cb60adb05298560c15da7765223955c2e3e3a171d0536823b4c9655b0b86a98e43413ae0c370f9b8780cbfe608eb0575832cc3d661f5b0b4d87d0c866a1d831786858dcabb20b5d1e429515446ca166d3f6a9e564146d4e0b9c868275c85e61e0304129e82eafe6520b260597fcc5da24334a905cdf644c821eeb307287ccc3f967fb2a605cbc34bfe608eb057585bac19661eb30ad98212c2d36162b33b287d0c17b20ce4aff9c77c43e3a171d04b68eb42afe71df30bf987ccc2d661f8b0fe587dac113615eb0672928d43e86433505ec99d945e1975f3844e87a4c85e61df305f985fcc3fe61f33065985acc2b661fcb0fb58226c2c9615eb05ad928d4449e0a530ac187a943e864473067282564167a77b2a179c77c4113a1e932d398294c2cb61e5b04ad87ccc196616b3057987e2c3e961f6b044d87a6c2c960ab305a5857ac3e3a171d3ee1928d4dfea0a6d0476830dceae6447317868290c19ba218504248312419b175738ef882274153a0b3d0f41945cc3e1217490fa4828e2a2e708010ef885e24189217710b1185cc43e6209810f5c992cc12820c78ad39c22742b061ea530d99a1cca8e64473049e82bb42e3a16331af687daaa8e7224f16289bfd288e72f0d05019c2e43e8568738ef88990414fa097d33719d98cc1c97fb38ef887a4c12da6198a7d9c31d4451d77b38f5287f62af670b390ac18230a8f6717a306895eece2e7266b8add9c7a4c2e660ab30f9985acc3ed6089b04ad87c742e3a0b4304699ebd2ab671f1d282c85c728b670801044e83454162a0b34a4d9c7cdc3bfa0c36a8d9d7564d9b161b3b96985c142eca16650ac282e143d0a0c852f1987c742e3a0a6d047698acc18fa7e32a959c59b476f162b3869b85b5c15ae1ee70beb87d5ce2660a353259c3194106e1737049b87cdc3bae15d73d9997b5415da55d9192c92a8c15460a37050a85a4c3f2a4654bd99c3194901a08ad067196034c7ca31b523da82854ebca0c6705338576c17b61627061382a8cfb6a552d041887932e2671fd7061b8335ca0aa5238bf19dd8e411855e33844e87dac19d60aeb0f9985acc3d66158b0f758596c15b608ab050d85a6c11861f43063e85d74c8661d9d2049823f2c8670cd7044e9415418ba163d059e830dc193a1e93056b87d5c106e0d370b9b85b5c3dce17d7049b87cdc2bae4ad334e98294c42b27ed50f01828dc13b60a3b31f287b5c2bb6163b055a82a9c194e6334b4e9c7a4c3e6e1dd70aeb92b4c14a621590f01828dc721a1f990f6b94e8cf746473504eb8215478c94ad385769dd92e5a758133ac995e4c186e7cd38feb8335ca9a56cd3869885cc4a8a574d38f5283392a9a74f9322695934e12061f42a269c20043d26094d3d8a91d641a6217312a2987c742e3a4885053682bb43d9a1f33192c82bcc3ad608f13ee18832416a217f30ab6920b42d66175305a187d0c15660913063e834e4130208d10beb824dc3eae0c0106329294c3b020b81062b8255c142e0b570acb989f41a8a16ad0fca98f3294a70ad7041b834dc2e6e4ef50f9b85b5cabb24c538aeb92a8c3bad54538400877c43ed60ceb0f9985acc2e661df30f79891c413014053862e82e8c14a55f9384a987c8c3e254f93aec991e4cc1c957938bcd8bf3ccc2547938f9c9764c68121eeb0af587ccc2d660af30bf99f70afb27264106895764e16321f3914189b70aeb2708013649877cc2fe61f330b5982bcc3c56172b0fb597c34156608f10fb89024c3e3a171d254994154196a08b504608788413014a938400822741202099d324985cd470f21794b649d044c81260cd722495524e5c7e1f6ab249c5b348eb14493844e93c4ca0aa171d065a822d4168616dd36895024e1002089d068a82c542e694f13844e87a4ca0aa0cb5045a8230c168617390b6e9b44c3e3a7dc30f3a8234cc46216f2b689c20043ed608eb067587ccc196616b30b99824ac3de608f127fa823042f2941138455832ac2d661eb30675827ccdfc5561396d8833aacc27085b052d85acc2b660ceb0af99bf8ae427167b171287f6c3e4e3b20be09d364488255c138afd85f6c3e4e3b211d035504e2d721df8b209c5ab46f1544138b4687df4bb855813844d82a6c2d361f330b5987acc3be61ef305759bf8efb86171ca7f1c55b41a3977e38ad698052afc71e410b6859f8e1732710d0bcc5ef8e3be617f30f9985acc15e60ab31d44823c287c71743044d9998c15356de38aed82c9c67a575e3b7fa88322abc70c01180d9d38c452179e3844e8257c448225d1062e5c78e3d261593051991fd469117ee38fe982732bdc71e931ba48294c10467f8520b159b8e113a1e93062e87bac2bd61f330b5987dac12b61f1d04b69b9d414a56ce38b59833ac910974e38bd887eec187617fb05cc85e64143216192a3183102a1c708010ef885d5c2dce0b37066b85b5c3c6e15d70feb87cdc4c82098505be87bac2bd60beb14ac87ccc2d6615b3057985fcc136617c90b9687dc411e208d10fa8826043c621f08a8b1c5b7c16fa1f9ea0b1cc3bc10017e638ef8859b43cda73813b31c57b43e11) (ReplayFast.packedGroup 6 0x797bb7ed8e57c2faa0bd505dd87eec48b615db061d82bec2ff60d1905cc5d9ee155a6d2aab3dc34c42b99667b8fe5858ac3e6615b30b759221294f709ad270a9ca62a4f709c11018589ee154a0a52a13dc22a410f17c7b85018577419b16c7b8b169c2e4acb1747bafc582002a8f70c65056b820dc186e0d370b9b87b5c9f76170504a282d142dae1f37342c9faea9f7715d10af882eec2f7615db05ed82c9c3af675e932f69faec3e6d63bb8ef88d2c43e1258db056b93aec106e0c37069b85cdc2ba215f105dd8576c164e75e90f9b97aecfd774edb051b57aee18ea54bab75dd52ec147d4ebb863285c142c8a08450eeb8575c3b8a3712b55dc2b5cfe754abb86618280c198608c30f018260c2d067380b65ddd2ec3be14cbb84d887812e9775c3b1ac2552ee3c5a71eb225ddc2e46012718b06618230c910a095b05018780cd2717f3b8f7387d5cde770937339d830daee771db104d899c0ace7708370632834dc2fae1737269d87cdc168a56bd05f89bf2cc3822aa118c0534ee18ca1e2d385c9d8ecb67247cb38f5918ac150a35b10b6b8775c13ae1fe928d5832e4cc1a0b98bb1dc5c149db647cab31dc300413e22d0904508776c186a0bdb0b23548ee4b4208c2b11dc2f442caa55e90526570ee113a1f1d20e5825b4198608c312f68280c6141583bbfed92aaad07751bd0bed520ee113a1e93062e9ce049d1a1eeabfedc5a84bb8643f8b7edd776c57d63a5f1caf82eec2f761fbb0aed82f6c187609db067d85fec168e46db24ed5776e18f6167b17128576c3fb608fb0afd8791c2fb61f2724edc5e64173215b53886829542caa1768af6dc7cdc9c2a6fcaa76dc78b4b67176db84969236aadb70b270ffd91b6e18020c9d05cc99bd42f314adb84c98254c2e46467cb16dc5ccc156609b30f9985acc2b66089b04ad82fac89b70cc332558230ab1b71fcb1ff8828aa91b760db2395904e4ab6560dbaa559996c601234b10f8e85c7414da08ed19249596c1a6e4d9b058c87d5c15ae1ee70f49830dc9dea17d70f9b877f415da5ff321458294ca366095b0f9985acc15e61f4b044d87a6c99b20b4b06618280ca2e6584aab2ddbfd4a471665b8f6b82b5c3eae08370f7383194d8b60ab90b6b8335ceb365c5bb80d8235ad8b7089d360d8335ce9360a9d046b952ac90b67e2b11a45216efd364d9b385c8230c198608033bcd87dac3e666cb8bbcdc7a4c3e3a171d05369612c106646350f2d8256c196616b3058d82acc170649b326a55366e2dae759baf6585614d7961f330b5987f2c3ed6089b04ad87c74118648cb27385fa6e3d26523937fa85ccc11660ab304d996ecc3e660cb30b59856cc3ed6089b058d8256c17d6171d06619b50ce741749ba44d9626c3e66173332258235ab1371f6b044d9426a91370b190beb9826aa137409b0f8e5826e9e36741aa04dc7a4c198608c304699506a9e37089d0fb5833ac15d672313f1587ccc2d661eb306a985ccc3dd6165b045585a6c18ba08c3285c858f43e7a1e83069b824dc11ae4a1b277a9a86c2e6e0a370f9b830dc2c6e09d70f46957643bfa23f11e32859a488696a1bb7fa822d2943716a12a51965642e6e1f37061b95154fda96c1b84b88335ce035741ba51887c72a8375a190f498564c106672310b8e5a06e15da171ca40dc56b4e759701bb3f59c7aaa0370bf106328264c15ca0d2505928262412a61ded049959faed7865beb04d687cdab7d7089d0f499c2e4198608c3339187c742e3a488537d0820cc2dda1f330b6e82b74c342179b0b0982b34166971eb8fab87b9c83d561eb860282de283d717d7049b820dc15ae626b3d7585a84bb867a2b21fc5ebae18ca756b04a28e4342e6e0c65069b87b5c146e15d733d58589418d217d10f9b91f2c150a1dd728d587a643fd20a1937b5857c43de20c0528015bdae18020bbb0bdd8576c17b609db04038781cd6d70c41052c8344415b1536b8f499f8ac839633450f8e8330c11a625ecbab5c5cdc2dae462b2535945ac1a6e15d7061b939343e6d516b8f499f04c2e660ab32dd987ccc2d661f6b044d8256c3e3a463506618234cb0954a6b863282d142c8a1deeb135c31948b56786b203585c14168a79ab0fd7828fc2d7e6858bc35c5a84bb8616d719be834dc2e6e54550f9b501aebf561685381557eae2e6e16d7069b9deae721a1f3733d5c300417e222b32b95956ace5323def04f8857c467a60bd10f93831043fb61eb11be9556ae57d632ef0f6b516ae130a47cabcd5c31942e0a0b4504a291f2c195d51ab8afd85fec2bb60c3b04ed831ec3f7665acbb55c77c43e9209490be651aae1136169b0f9987acccab14aab8b509770cada952ab84198230ac557089d06618230c59926d432adc82e0ae9577e310bcd552ae170a47cab255c227490b21e92bc55c2fc418ca09930fd285b243d921e15049c82c943ed2095304028768c1265572b85dd9b78c9619472b844e87a4c3ed60aeb0f9987acc3dd6165b0b4d8330c90b208c2b695ce97c67a64b0d04f8857c418020bf10ad882ec45872279eb895c576c3da2367ab095c2d1c771277cabf15c7dac15d61f330f5987bac2cb6169b1664518ae3b0a47cabd15c58b4a4715a2b863e94552d4571f651158877cc2fe61ff30f9985acc2b66089b0af582d6c8855542b8f16990aef0561e92a215da0ac2dad782bbbf082d4c1625682b941889cc4e0570a370b9b972643dad402b844e82a6483623770b7e5c5cdc1a6e4a98bbe5d9f142be157cb8bf999f2ec7022830a3e5d2f0cd6465d591dec5af2e156615eb27655cf2e3d26179b0fcd87ccc1966165b0fad8294ceb9708253fc25572e11462364b2e5c3004193a0bb50eda8595414aa15d50eea8e982c3970c2310b05072e2d3636d113a257b2e2e661eeb2765ca0c4f09576cba4659632c2e6e0ad70beb820dc126e1f37277a828dc2c6e55d90f468f7c4ec725ed5318288d94866a1f3305ae9be2ab1971d8313a287d0a9197158527c99756475122c5114185fd2e2e5a0a7d04be85c7415da7380aba5c22743d26)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc690b129255c3b4a1fe90f4c857ec3bf615db05ed8276c170e1e870582833e41862083138315255e18020c9d269a87a646ea615bd040c8ec8452020b2706208576c1862168715805695e3d260d2305298b8fc3d3552578632829143f0a4057322b9615c113a176f30e582fbac8af089d048b9872c162d5857b7cb822742e7a0c5d06118298c16dd4057844e82edcc39617b6b7cbc77c4113a7e9704318317418460add05b782d0c3f4646ab0bf88fe12c72f175704eb87b5c13b60a3b2c099f34c2bb6163b0b9e857ec194e0c5d05ae8308c1aba15d7060c8b5f2fd2f1e930ba982d4c6ff20b42bb4bc31ec2cf672130aed87f6cb8260aaeb54bc20041282164105ac54a5e68d20800b14bc264c1ace698abe4bc893c4c8217deb64bc5cf416854c97844e82b7413ba4e0d05a15125e197a0b34bc4bc77f42b69589785db8771484f54897a58b825c49c2e7f170bab960eafe2f0bf1063285d5cd5760c89054485624105263bb276d90c5ad62f1e2d39b252c5e11ae17573b6d54c5e170a5e16b18bd10e4e0454317b48b960ec10a216b7063b879dc11ee0af704fb82fdcf9321576b48bc2fc418ca1757355d8322415127e178414951eabc2f1e2d2ef35b85eabc6797aa70bc2fc42bce08892c1d9aaea8c2f082931dd5e85e1a06733d2d0c8786c1506523aa90bd305c2efa28e5060b85cbc136e5646a60bd739cbbce0b850ec28305c136e0c0f2e33912ece03570178ef8822743d260a532c2585f4c109216133e3d8348aafcf1e93044d87a6c2f360cc3046182534e6ca08d305018256cc7023cc0aef3c22743d267ae70f8e85c74a2c26ee70f998226c2f360cc304618344c16260b530b9e82b748b196ee78f4987bac2cb60a530ba9888c4a1717ae78f4987dac15d672750f9987acc3dd6165b0b4d9c1d2b9cf089d0f498764c4482172f0fb5823ac19d60aeb0ec287ccc196616b30f5987bac1336085b0b4d82c4ceecf0cc3046182b7479814767affa82002f6cf0c010af88be2417761fbb062a8576c187609db05a3831043baa1db4bab3c2084179955678afa88eeacacf1ead3095857c45f121db505dd8576c13b60b270600832742caa0a55062087f541ab956678f8e9f98c2e3946679158877cc2fe61ff30f9985acc2b66089b0af582d6ca58d5c67854696ce2d8cf0a370f168218cef4e15db0f1d82eec2bf616870578876c4df4e62a72033c3194a7461de52a535be9e18022d61064e5de9e17e20c65064e8276c18f60b2706ae8ec8410aa096934d382bc413624da304c4824ec1a761e2505ed830ec3bf615872a535a69e18ca17bb0fdd915e417b60c3b0ef287a1c2ff60b47067c87664136a17c30fb4835542c261ebd0bcd87ccc3fd562a79d9087c9c194e1fdb0b1d859ec14764da2aa53d87ac3b3164a785548280c3e3217430eec85d62914f086321dc8294aa14f168d061b5829e113a1e830bec82f6418ba0aa90bac8aa443e316727844e82bb42b0616330ba18598cd54573278400877c41a3a1f6b047587ccc196617330ef98302c13021f090bf082922b24f42c706725a49e3d2608a937238c1cc10b20aa53dd98294abc4f178306b19406a9c4f168d0b16945aaac4f16410f085989e2dda5f06a313c77c43e121f5105e29a09cb78e16a90f548994419322c91064582a2c154a1f3306598dd242ce60c0b259e5a09e3d263a890ed085ccc15661f330b59829cc10161fcb04ad8784414920ce504b6989eab78f0a99054585a2c3d160cb30b5987acc11960c2b04f997cd410f175c78f4582a62ab8f1df30bf987ccc2d660c8b05598b3b475126d02a8e3c3524990d61c7840087a4c19320a990fb882bcc3e6617330b058596c14a609a506728232470e63c1ea963c2a34a48e2278a163c7f2c3e66094b06659504a998f0801045487c6478de0a9904c0879042c82427b05ac87ae411d20858a063c31743d061742afa3c20043d2608a90ee2833943f96082b061587ccc196616b30b998212c1196099b0b4582a6478de09810f20859043cf20cd905a98280c2c4569478ac187a9419ca16331af687f2a828f0aa30b9185c92bc8f17510f845b91e114a08e914985d91e125a5846ab23c7bac2bd61f330b5987dac2fe6095b30235c91ee30e1e92a923d92ac19856247840087bac17d61f330ad982bcc191609b31bd8823c4bb020a98ac23ca0c42b0a4f9305f58d144751160478ef887a4cf72a60e4afc3d6e1c8eb26cd3069898c142e3a1f330b669ea8ab70f1df137fa85ccc15665bb30f9985acc3ed617f304ad97b548c6a1f08aac3d7b5468f165878b3e855f44af27c5939c08c7e4d0357187a395959642e3a1f1d044d82bb461096e878fb5833ac3e6616b30b9987bac1156444aad43d95ec2d256a878ef89c21c3d4a16a50f8485fccae1a16b305598ea22990f1df13843825243e1217f33df185acc2ae20ab32c465c21efaf666633043d53ec810f176b067593f8abe0f08012c8398c1c3e660d2b0435879ac2b1a457b0f6a9a3ec144209a531fd58c1e3be21d6b0fb59f5ec1a3a09a50b5282d242ada45fb05c19b7eab20f0801044e87a4c173a0a9d3d7d87ccc14e60b7305798342c3f161f4b0eb587dacfaf61f710bb88347414ca16a50652879042ada17530469858442da26dfb2f7d85cf43e7a0cb304b59daaa900f177d13209401e10021eeb04f5877ac3e660cb30f5987ecc15e6096b0b3587dc42ee2158d0f208573410420c60b1fdc582c10d61e6b0acd8e1dadbf71e930fb58226c1a3a08d30ba1517ee1636171b0f8d832cc2d661eb30635855ac1736090b1c3b57bee11661d8b06a58ea2410b21eb9046c9058af5f7089d0435879ac2b1a457b065e87732c5f71e930eb587dac2f360d1d251185d4c2ad954fb8f49830ac19d60ce5056983472d1f708013ebd87ccc2c160d2b0f6a828845af15f7b85c287cdadef7080105b982bcc3f96179b0fb885dc419ca1e410b6885f143f72738104be82c4afaf71e930fe5875ac3ed66c54babdcb7cc3d25557ba5e6995ee2e4655caa2bdc5bb4acf5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd530beb820043be2089d0b739c7bc2cda2b790b0187c743ed608eb06759e3bc3e660cb30b5985ccc10d61eeb0b39822ac18ba17550b4185cf4166a3bd10f4a828443fe2158d04c085f04b85d71efa77785a8484de7f6f0b6b87d5c3dce7b6ea777d6bbcf5de16d70f7387d5ca5dd7aefadc39fdbab5df08510af3826dcc9de52ef846b9e1bc106e09370f9b82b5c1a6e17372a77c26b4ef5564efbfb785d5cb70d78ef844e87dac19d61f330b5987bac11562c81062e5fdbe12e25c6f30eb9741413e617550f59832ac11697b6f86328327413260837049b87cdc15ae0d370b9b828dc3dae09d7277a8235c2c6e32ef2ad58258466fa09db0eed85f6c147615db05ed87f6c2c760c47055382b9c16ce0ca71bb08254c67a608650f0a9789c7cc26458a137ccacc16aa5612ae37dba1c8eb2171d2f6a9fd62a8df63af0b7385d5cb0dd786faf0a83192b0df089d0f499eebc2e3a60e50fb5831743e6617550435879ac2cb6158d05298598c13997baf8f498861415da1e6d05299524c3e3963afae57956bc1136169b0f9987acc15d64a2eaad7c22743d264eaf39c08294cb432165b05a187ccc3e7a1e2b0b9582cd4ec1a08b4a757deabc3e661f6b0b0d9275c2e397aaf844e87bac15b60c5d05419113aa55f080104c085e5411aa0b34ae57c7a4c8e5e48af05a18340cb4321e1b0be9832cc11d6171ca457c7a4c1136169b0f9987acc2cb60aeb052985f4c2e39772fb3e785b9c2eae5b2ea397c2274b6ee1e92ad97dc4bcda5e089b0b4d8dfe43e661eb32eac9b36445a16d2f844e8330c118656590b9e9f0bc60120a030f01920ec2e39712f844e87a4c3b9222b1113c85fcc3fe60bd30b9e85acc2b663f850af582d6c79120cc2a517c22743d261eeb0b2d82b6ca85d7c2fbb6d9716ab85f089d0f3587bac6a420bccaa17c317414a60a83057685c7412ca1632a417c22743d26172b045587ccc2d661eeb0b2d82a6c18ba7783052959f3e3d2644cf0ac985d5c10021e933e67877242f9216e71158904e444f23f850ef982fcc2fe61ff3066187ccc196616b30ad98234c10061e2b0b9587dac11e6096b058d82acc14d615eb05ad9eadc123a158d050098aac5042610d0b585f33ed99e472b19585b33e2dce76db2eac9716c60121f1ca267c77c43d26784f044d8326c2d361f33065987acc3be61e6b0f758596c15b615ab05b582bac14a6594f26a79f53c2e3a1f1d0ab682024d9b17d4f85e4855b415da091ca6a7c77c43d261ff10ab682474dc9e1f1caca7c20043be25c4f2727829443ca272470ee687a4cdc9f083332275393ed89e08010ef8822742dc215e1150182dd42d2a0c5d05419c91c12ca0c1d0b195713ec956544eb627c8ac46ff26cd90b8e5513ee48e644f84b29113e15da1632bc27c20043be21e9306618230c2dce468f05e49563c8cce3705052887944c71e09eb0af5832cc2d66096b04ad8294c10661dccb1c7c2274c9560c5d0f2d87cf41966096b05e65563e113a1e930bab88ac43be60bf3179e8d2c497161f3306599e85c3ad61f6b058d82a742ada675105c151a3eacb27c8f0f75857ac3e6616b30fe587dac12b64e70be47c20043be21e932f878294c599227310619820cc15067d710b59855acfe1e0a510f2887732fe1f7e9b2e2d57c3e3be2165b04ad8356c3e6616b30f5982bcc3f161e2b0b95875ac3ed60ab30bc587c742ada1ff106249d78cb8b60a031ad89eadc10b26a97291c5243e12a60b25256d5443e10021df1044e996dcc5ee16e10af08342416121601040495fdc1a26179b0fcd8216c18b61f33065985acc3d661eeb068d8596c12560b6b067582a6c19560cc304618b324da8664ab3d5b82a7410060b830ab694584123957f78f49947dc11360c9b054d87ccc196616b30f758596c125615ab04558216c162656b9044e87a4c16a617530fe185dd418ba1795224b547de113a1e9306618230c17a6173d237b82d4c10063951058951bde3d260a5339c08596c6e0a0a030f999df82c5ef089d0f49949dc1a260b1328bb923dcbbce0b93148187f2c105646770515523de10021df1044e87a4c3b926d770528879443c124b7706618230c16a60add2dbbc2f4c2e7a7380a5bbc226c3e661eeb0b2d9f6e4113a48a70f495b5de17ae1e9311589199c44f21df31a5882f4c3e663f8532158330aa2ef1df1044e87a4c175a17ad0ec9824743ed608eb0575919de3e660cb30f5987bac1336169b3bb3549de3be21e930bcd87e6c10b60c5b0f99832cc2d661eb30ef987bac1a36165b0495830ac19d60a9b06558330c118675b733db82eb42f5a091cb3dbc2f5c10021df1044e992ac45626d431664829443ca21e013d5b82a74fb720b82badbca40c44825de6b2dbc34e4167217390f9c823942eca54370f1b85b9c17ae1757061b9ccdc3e66165b351b9cadc8e6e0b12bd5bc227418ba17950f9e82cd2e56f089d0f499bcdc3ed608eb057587ccc19661eb30f758266c2d365c37285b82d4c3f86566305a1542de113a1e9305298348c17a620a0b79bc7a4c3e3a171d0ba985f4c14a547378bcd8216c3e6616b3068d9c8dae66f089d0f4985cac3ed6089b0f4d85e6c3e3a171d068982c4c2fa6175305298256c2d6615eb3b1b8308c18ba3cc1065e82d0c4cde5a18bb1bc2274e5ae0d23264b82b744e0a0b42b51bc344cd9c6085ab91bc33ac15361f1d0b8e8f294bbad5c37844e87a4c10460c232029550de3d260a3523eb87bac2bd61f330b5987dac2f36095b112087c742e3a0d13058985f4c2ea60bd7052951f5e3c6e76d70bcd8216c3e6616b3067585b9c17ae175724425775e113a1e930be98294c11a66c970f498564c11a60b8305a15275e3d26159304198bc82c3af08010ef88314414a21771045b53b5e71de08f0bb6bc344c16261da30be185f5c15ae1f572e6b85b5ae5af089d054e82e8c2e7a7e972d2b5735e126e1737041b82274193a1ee7292b834dcfeae16a13f6a9098c62b216e705eb98e5afeaf089d3b4b95d5c2bae0c231b9055d5e18020bf106328275c3dae) (ReplayFast.packedGroup 6 0x15cd062e87b542eba3a0af320ee904912efe812e3387ab4116dba41e5209236c17ee16ad244b6a9062eae8a40e520c2e14bbcd8a41df409db6d7b0215f53f15a0e04145a583b7ac08e43510820c8f0507b84043f2a15b51d759ccfdc88215fb2af2ae103c8830c9d0bcc82e642cd21fbd16d26e1062bf617fb0aed830ec164e1667298c6210694f6a6816bc09b85ce80680410ada87e54dd758041864eb3e042bb60bbb0afd998ec3f7a0b98e7c0c276c164e46db11408b423af030c01063283274182a2beb063d829ec2cf660632eed8576c17b61fdb0afd85bec2fb61f271d0382e6419421fbd068c60e06f85e41cb255d6f607cb0231597ac09d52ca52e1fb324be821cbeb030c65046b9bcec2b124616f2c0df0bc145ab9810670878b52501b98186328283c1572f181193d9904d13031e2d05c77c607c202db00d8c0c791c2e8e15db0b1d8276c164e1ffb1d037fa06c62e60a2df40e520419c2d280cf40c3194a356369f3e5e827c46ec21db1434085b94f47de681bcaca9a063c8e4f29309561a06c0c60b990b0c9218bb5030bbb0fdd8576c187609db059385fec740db28184a69ac5ba5039881764064a0618ca4a7b049f87ebc147e0ab917129e56457d6612af640c7ab4bdb5ac818f4982e0c18660bd30464960e43d219481f0408c9ed7102f8814240d904c3e6df8818b96afc037103641305c7a62064c821eeb0af587ccc2d661f6b0bf98256c3c5a6046f040e1c04145adf013051bfc06ac8e2640df80c2e155e01df018b5697dec3e6eaf019320825f414fa37d90af598394cdc616b3302585fcca4158701f5808235c125a70b8ed80c323cf2b20a8ef580ef8041aca0a65046baa405b2021df1051b87cdc3f2ac6013c4b835544692f5010bf887f14178a5af51c869314bea031df10496833b4faf61f330ef9821ac3cd61f090ac6915ebb2030a370b1bb70043e6da9018f49825f414fa172d1bec99b8c15a6584af080c791c2e8e15db0b1d8276cadb5be01d300899043dd615eb0f9985acc3ed617f3046b9fd2c170a172d29056980754021f36e300c791c168e15db061d8259c2cce37612d436a80618caa001060a8235c125a667b051b9d5fc19ca68ff3c7fbd0042c6edc01bcac8791c168e15db061d8599caaf5f401844e833b446921f6b047596bd43e660cb30eeb8252c2d560bab046592a8c3d721fb50aeb9f2e43ea22f0d066e821e340030c6537ff832e411ae092d2bc55bffe3d2608d7051b824b4c8261f95333d9d5fc19ca1f25347f9e3fc2b124eff3cac9e25c2c6e0d55067688d24b5ea1f6b0f9985aac1756086b0f358566c3f6a158d04e69f2e43fa60962a77fc31943c8e094706a382d1c2e8e15db05ed87f6c1876163b05938259c108e0a470b3387fec8db6376125e69051c3c2978ff8ef893dfc3e1168ff8ef887d24134a0b492f6a825243ed61f333d7d98fea9eff1df305f987ccc19661d6b0fb582c6c3e3a171d11a4920b42ada71e3219a87d0c1aa676cb05c15d5fe3d0a0c852629595fe3be215c90ee482f242f9209650fb28c564f4fe17570f8485fcc2d6615eb13208235cbdb615ad38115e9fe2eae1df10f849199c44f21df305f985fcc3fe634b1064187ccc196616b30ad98e4341136179b0565857ac16b60cc316649b50ced2e08d72a1594ae43e6e767b2b95858dc3dae09d7051b827c43d1a37530b18857ec17f61ffb28d58576c3fb6163b0eeb87aec120e096706738291c2e8e37613c55876d43baa1e70af5fc31f43bfa3b21213182c9c3e4e15db0fed82eec3c8e167b209f9ccfcf97e42bf8be48235af97f6cbf298b822dad97f76db225f828b4b67244bb2e2d512fe3c5a60bebc5fca6fc3be158bf8634858943d321fe9050c9adaac17f536b2d9c9716c151e0c8f16c487a343f2a1f1d0f5a95f9c13aa1f330b2d9cd92e67f0b8f05fb85f24edb5433f96c48596c3e3a1f332bf3534fe2ba2660cba9fc34b4c27d553fb2098c9eaca7f0c650ff48769413320c6937d3831643f061e38b09fc2df483bd413f95f587ab4735a660cb71fc7f2c18561f332b1fc5acc3dd6085b3ec95e8fe3d1a423f0aea8238c2c321db51668899ea847f0c0114289218c18820c7b062a8f342a87f1df1241f87724179216e70bab87c22907f1f1d32c385b9c3be25fdf0ff89811abfbf08010ef8831943d26156d0ac99811c10a20c510528879442bce16b7063b879dc11ee0af704fb826dc17ee0d452cef929ec135a4e54acefc22dcc3ae0c8505b88258c3c6a0bcca0efd5a7c2eca1f650b32835942dce5adeab6fc7a4c2ada0a53171f875aab5bf17570ef887a4cc73e58df0bd687eb4448279e30fb582bac3e661eb30f3585a6ce44608c2ac6fdc97c17ae089d0f499967c69623249180487c742e3a6cbb36af8330c118656590469820ccf8b21f3d24178294c166a165b0f99878acec196d5f8ef88227411360c9b054d87ccc196616b304b98562c14961eeb29598212c125608ab062e9d834a55e0b350b5e9aa5c3e7a0859051c85d24e8f5725fb62f82f5cf85e472b0f8e97b642e396c5f8ef887a4ca4720cc5060482e4ce73e08c3174082274df3e1f330b95822d43e7a76a3062e5be7e113a1eeb062e87cf4116a1f2b3c77832cc3e3a0b6b0ab65ce7e11366a63054d58e7e8b3e0a03066185a6c3d660aeb112082f5ce171659fb63d9f0ba8b3f6e9f044d85a6c3e661eb30575889043e3a171d05eb94accf85d6e9f9b82878dc17ae7c2eab4fd443c3c6e0bd7044e9dcbc1a720b390b9c87ce411ca1e65320f82a742fae16d706328264cc43e09713c3782b5c3eae1ee7041b824dc2dce1f37069b85cdc2eae1ed7208f9b47c146e54ef19be9edbc13b617db0b2982c942bb61fdb0fb382d9c95b56d1f84008cacc16aa0ced21379707c3ed609950f998fe842d560bab05e08c302823f169506018b7e4b83e561f2a0f87c72ac3f1f6b04758e4143e660cb30f3685aac2b5608750aba5887e2eae16e72fc38235ab83f32b305aa833ac58c20b34aa0fc59b44e09641f8f49951bc2b26)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dd75b88876e589220d5d05aeafc4582422641047887dc46f620d315c907124617e20c6504c9a38842c32095304cc875b4134609250b26820c412f209890b8882e9413ea1e0504e9a64437e23099305ae825a42b46e211051e9695c16062bb8db88c575db6220b5d6090823c43ee237b10fa882345e2c1db11864e835742ed26654d588c2fc418ca09930b2c87e552c4264130ec687cdc125ae6210eebbe884137250e37488a38842c320953059287c0c3ada09f505888262414620ba50b26878143da69911866487853d2230c9d06ae8f98416ba1703710885f0c147991118f498564c1aa6b9e104a182d4c3c06080306698590c721a0a370b1b87b5d282216a1193d82d8462b209db0eed85f6c147615db05ed87f6c2c7615fb0b038341c180e0ca74608b8846c8261f370496b04846f624a23047887dc42f360d310f99ac48318231e8506428575df4421dd6ca08cb895c202dfe15808857ec2ff615db061d88fc43f2a09db0fdd97dec6e1208d6d808c5e6417320c690b348575dc0421f050eeb7ff86d346bfe1a6d182bc3bfc3cbe1046ba5f842bf617fb0aed830ec13b61fbb1dcf65f862f320b991ba9859a43ed209d770108775c114a0ce516dc87f2b97c3092d511082004113a0b130bcd87ccc2e66086b0f3587bac3fd60c5d0b1e8218c2b1a1f9504da835543baa1ebd05e68f9842c42179904c0829050541b9e1de10825c52442172d05c2a6c8503c21636f8f0f158562c216b304b682074a9f616a55cb060787bec21df1051b8775c3f2ac2e14970b6b842bae17c50411833958ac20ca50b5985fcc11b61f0904b685b4bb5c31db97a708791c2e8e15db0b1d8276c164e1ffb33f164b87cf82390d04528e80b85c3089d0fe5830ac3e6616b30f758216d8ac27d930fe188583e9c309b50aea877543e626fa7547085e643b32e7c11c8687da4114a08252c936a386193a15fb0efda0a842bb60bdb061887c1c164e1e870adc835742b4608f8efb0e858418020c6504c9828dc3f2afd610afd87fed054215db0b1d856043d7609070f8382e1c12ce174704dc8254d2c4217a55eb0832e43fd20843049c8781417220a70feb0cedf57ac31df10aeb8275c2f8a082362b085acc2fe60c2b046d833942da616a51c72715862bd6085b13209288b72c31df11ba487c243e6617f3317d85acc7b09f16186988de0362c373cb3ae59288c5906175ad0b0c300418ca0a370fcab89842cb2906104b48568d94c253a30ecc877941432da6106188310413b615db0f23a588558c1da61867cbd2843d0e20894b10729863ff682a10b1d830c42e8e96217a5078986721a1ed729d1831a43bf682a105ed830c41a223240d630c20042cb20825483082d7412d215a35cd0b0485e942096d05a8823c42ee217c106988de046e92164104a087ccc3f160cd8c830c31953f4215db0afd94e8c182a16e50ef2b5e833f430c9d04c982c9c134e096706aea388412a5d7a1860082fc4193a09930621878ec2d0e1e470fa385e9cf2b209b50441857543baa0d5d37d385c9c3e4e0ca705ed87f6c2c760b7b0b3d82d9c147609530620830c42b820cf9203382444171a09890b7a877b4121a09c8dcd0c200418020c6504c982d7412d215a36090bd28416a208310618823c42ee27a7d0be0858c41a6273270476a0a84a7461d99060a828543bca0a19062099c0c13b61ddb0bed8576c17b61fdb0b438791c16f60ae705b385de4136a09c904a9828141a1a0932c150c30042bf61ffb0aed858ec13b617470620877541369f4a18600b82842bf61dfb0ffd8576c17b6163b04ed8571c12760c270b5385d1c3b1a164d051e826d415ea1dd529c27828618020c6529d1876643bca0a19067c85a1c2b0e1d870aed830ec2c7609db0ae3834ec3d4e0a270620876342b820a3d057a859333643089d064e8264c2d42327b0eed85f6c1476163705ed87f6c2c7615a705b38329c12a6e6210eeba38841aba0b5d6090823c46f621f710698ac4843e66179b5710ae48610021df10af582fac2d6615b30bf9826cd4241b1218400877c42e661df35090d791c1301c121844e82bcc2be61f330ad987bac14b6ae21862e8218cfb258e218aea85e0c2c320ae3043e658863e5a6fd4f310dbc543e6226412d0287dc3f4430c65064e8e4343dae653f06348589414b209990b6c858649bd19221d110a120464f5a221851b87cdc47e216ad63006f08662b2ec214e10c7ab411adec21851b8235dcd021636c610d7afccafeaa41063aa1f04145a97c147e0710861802a8211ba983105804216550aea856d350430c9d040c876441732364d6010876f46369e021850c858647371c021864e857ec2ff615db061d82c9c2cce0d5d045192f331f83092d046b7df0678ca3753052aae1032f830ce163e079f0618ca0cb904eb71f063c5a5edac3e0f99042eaef8c166e0822743d2615930b368580c490a1f1d219a9559c3ed608eb0f99832cc2d561eeb0ad5821d418ba08dd0aba7370610020c01063287a4c132655b30fb582bac3e661eb30b99821ac3cd61eeb0b2d85a6c2b1a26410529bfa043ba67baf5a60a8b04171e160f3209b18041972327b6d608260414820c41040c82e642bf617fb0aed830ed8d8309670b338254c2e464bcced60c30043b820c410b2a9e25c1aaa15cd04e682ac43b46277d048768b0619c24a7b0eb7b5e05b50209f10af8858c417a215d10ee69dcec4669b4c1aba58560cc9a594c19320825f414fa15eb17809599bf18308012ac387dac11d60ceb7ea087ccc196616b30500877cc1a5616ab0435879ac3dd6165b056d8302c2b561ef30ac6b9d042cda16031701821d42bea4fb2f3a0c20043be2089d0f499eebd9c820a53069887c243cda1fe10ba8829241aca0a6504789dd941a820c5d0bae87dd3fa8308010f4987dac11d60aeb0f99832cc3d6617330435879ac3dd6165b0b39856ac3eb6169b04c08563522820a533dd785cc42b9a2b9f041082f4cc3659141844e859b42c064335062e823743eba3c850fba9d72c184a0a10e720c22748572) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbed04c487c342e1a176d0ede8241544a2097979f86dfc617e20c9d0bf682a84160a1e050ac887b8c3b7a157904bc8262417da0b0d0bb6bcfc7a1a2758ad9f8c578d4441d3f18aebbdcc411aeedf1511070fc6100209810b9987ccc3f660af318477b7c6193a15e30b96ac1c5b1e2b1f1052e85865f1e20c6578f8b0cc42bb61f0705c3826e43c0a16e505cc87e550541f1f1f0f88300363e30c017c78b07c5c3e31581062aa3dc383e30c9d677882155b1620d5d050c82c9c2bb6c330e778c31950542daf10eea82864136a0b990f2385b942bb61f0705c3ba4c3b5e30c01063283274188209db0eed85f6c10760a3b0aed82f6c3fb60c3b0b1d8791c2f0e086705b382a1c194e09b504dc8357413aa0b5d5c388341415ca16e504f2a4ac3f1e31631487885dc3b1e30af30af987ccc2b661eeb0b2d8296c4c82cf712511643c63ea2218524039021ca00e62fb0b5987ccc10b6c5610b2db3dc6b86e0d12c7b8c327542e215db0abd857ec3c8e3b7d04da8275c13aa15d552b8b0dc41aba0b5d0ab485e64721a1dc551b885e8c15da6946d1b8e92c43d25c3718f4985c9c114e0bdb061d85e1c10ce0a8704dc8341570e209e306118774c4212c560d2b8c300417e20c6504c982b942dca17a505d29818c2f325c6304a98262413821ec10eb68592342e30c650f8382e1c164e1fa704b3826e5c4e2b6710b0c82e642dca1e04db38c3194193a099306ae82d742ad217990b728341570e209d50b71826d412a60947058182f6c2d4e16a3051e789c618ca0c9d04c9877ec3ff60bdb0b1d8239c2e8e09b504ea857541aba0b5d5c388341415ca09e50bd28254c2d466734dc38c7a4c3b4609e30ee98294ce702165b053eab64360e30c65064e87a4c2c2a1ee505f283055d1621f690b0c87fa414325c6304ebb62c52562c5b10aed87aec3e0e0b87059387e9c13720d5d05ae855a4636217990efd87fec17b6163b0b5385d1c136a0d5504eaacac41a0a1da304f1ae8c43ba617c305299ce04147a165b053e87ff43e66089b0ba1716c618020c9d0f498264c188615fb0f2387d1c2f4e179904da87ca47cc215690f60827543dae0d5d0ee285c9c114e0bdb061d826ec2f0e08670543826e565620d0504f18774c2ca60a5304418596cd76a09f50f9987d4414da1f6b10c28347365630bf10664829c325630c01064e87a4c132682a1062085e6413b63e610aed823ec3ece176905ae830f4ce6a09530ee9a92c614a673810b2d829f410c6ad90ec58c300582a20c9cf458c2fc4173215fb0ffd8576c2c761ebb0f8382e1c4cf6174704dc8781419921f950600a0a84176a15810416829c3ee630c65739883054c0c62beaf398d959c17e20c654d9885b94174a6063122066cc7da6215d50b0c87e54136a1e470aed8276c3e0e0b876098ba4c386630c65047d857ec17321d99055c85da3da630c01064eac8c552620c55042a831041aba0a190ed885c9c114e0bdb061d85e1c150ee93184dc878135263c131671882e1c2f0e15db05ed82eec3c8e0a7b1dcf704c618020bf10678826c43b620bb506209c4ac3c8dce31db188576c17762fb0db18c30043e0e09b90f02828644321c6318ad6a7a030c63179b38ba87e6b7463089d048985e6c3e661eeb0ff5899043d7a0c5cd918c327413b60a3b0aed858ec3c8e0ca743e87f0c63ba674aade18c5995c4a208d772188575c130a1f050f9b8775c2b5a4e154f40790c7f0621dd7054296a8c3e6df83186328327490361f3748688edf4a746f75104eb83054142a16e50ef2bf74413b61ddb0bed828ec2bb60bdb0fed858ec1776157b0f2387d9c2f0e15a705b38329db7a287d186ae821543d5a0bb4ede8c264c2baa16194710826d43b6a1d9904a98315587a20af161289dceb87a30cf104bc87813fba30c0173688576c177616870f23bc7442baa161904da876d43b320c550620876c415e209790f0285e1c3f0e0bdb061d829ec3e7669a2f8e8c327543a2955105788ab84a94da1d18600832743ba209d106209dcec3baa0a1904da8766410aa097906ae87814dcfa1726f368c3004193a0b3b063d82e1c198e092705938269d45a20d5d05ae825a463621d994f28828645485a2d1860082fc4193a17ed052e857542c328e214fd0876643cd20c410ed88781415420b0504bc856443dc61dbd05788262417da17bb0bb682c3417b662970ebdb434611ea1648c868c57ec3bf617fb28d58576c17b60c3b04ed82cec18f6093b0fdd8afadffc1f751860083194193a17ed1dbe94e8c182a16e558a8876643cd209690ebc855e4129aa9510aeaad54413621db106208776c17b60abb0bc382b1c1a4e15a70bc8a89451c421dbd05f687c336aa30af118a2878132aa30b270f938329c2bb61fdb0b1d878ec1776167b051daff8352a30c9d37d3835743b626862d8a8c3004193a1619050cbf94582a30c55042a8e983fca30c9d4b288568c1ab99e51844eb5944e7020c5d0bd182bb4693209eaeb28c29f4d8cd9651859385c9c3e4e0ca70aed82f6c3fb6163b0f1d82eec3c8e173b0b3d828ec9b460bb534d182bc3c4a30b85511068946caf21d98e128c5db42c920cf50ae96f146193a09930b508338464f608e105b08c56413b61ddb0bed820ec147615db05ed87f6c1876163b045d85aec11f615fb0b038311c3c8e1f47041382a9c18ce0d070bc38569c2cf60c0705b382a1c2f8e0ca70496b1e443d0a0c8505c28575dad221dd6e3c8c3195432216e573e08e4342d32c5910edc9904c3e6ec1910eeba364411e21f711bd8858c41a62b9210582ac4844c821da356c8c7ccc2f366e22c6c8c2bcc3de6a9910f9985acc3f8a34892043716462bae09b96cc8877155321d9918fb8858c43c0a49d4d4c8c7a4c15e61ef30f9985acc2cb60c2b3a698294b4323ab115948706463d261f310fb882bcc3e66094b06658596c2d720a5305528798c2ff1d6918f9b8dd84c7ca0ab56d48835751c4208e32fc976a4613260ca304b487c4c147a176305818254b65230c9d0fcaa5884c8261d8d0f9b824b5cc42) (ReplayFast.packedGroup 6 0xf5698f4985a3419aef9a97634942448b66172b0f95822ac19561f33065985acc3d66165b04258266c19d60a9b062d992443e3a171d066183594130a9c68cf34d458d1cd21f4f05be87f3b1cd37c970f75857ac3e6616b30fb585fcc12b622b128539811b74d317df0b46b61a334d316cf04af8277df35208bec534c200415028268d934c78b48b79d26984008220419021e977cd48355b04d308010b40855ddf3520bf6ce34c234ce02dec698f49904e4b6721f9f22d985cac11561f330b598596c19d60a9b052994aac2e39d8698b6fa86a42fbde869efd48325c2cee0b1f04af85b7c3f3e170f069685a348b660b850b95961d41155dfa9866bbdea42d1a41df7cd482cb4171df7a984ef87a5c193e157704479429cedb5c7a98447a8ea43eca22b16dd4c77cc2fe61ff30f9985acc2b66089b0bcd857ac16b61e2d6c5468ea74b520a2d2e339429d2b51bda98fd9821cc18e61f330b5987acc3dd6165b054db56a618b6d8a8cad4df0bc867eb280d2d4c78b4b8ce50a72a5d7e6a62d1a753edcd4c3194921e0992ccd4c3214f629e9a995f5938542cf6396119e97c6a6a14e0c370b16a86a323530a2d7f40a86a683be0c7d0b3e8893c3dd609eb0af587ccc196616b30579875ac3ed6096b0ecd85fcc12b6543ee354c28d51842088d064682a342eae9f290ae485f243eca22b10f0e8c5643be617f30ff987ccc2d6615b3044d85e6c2bd60b5b6c54828dc2c6e1f37046b877f4efc6c6315e24692a61002158314c29decc18421690ec54c22743d267d93132082c4d41520a5305d182f4c18ba0add0ba1682a6113a1e930fe182d4c18ba173d0ba167ca762920c7d0efe85bf476424263059385c9c3e4e0ca70aed82f6c3fb6163b05dd857ec2c0e1e470b9d8341c2f0e0ac70433859ec180e0b67051d828dc2c6e1f370f16ad4a4150a0b8504c28775c11aef5c90aeb6d4a7239215d77214825353d920c010632a18a43ba617a304f18344db312179b042d87ccc2d66094b066587bac15b60a9b0b5cba7243baeedc90b2c831658c5209d773e0876943fd21e990582858e42e426fa6e314c7a94ce4d8629844e87a4c14a6a3710b2d8796c12b60a9d0f99832cc2d66ce490fc587f2c11360b1b62b08298c2bba0add0eeb85d0ddb920b836a1487f1568532185317d750a619ca0bd90bac790a618ca1e9304c98564c1aa609534ae48775c2f4af5c9046bbb7242cb21e030412bff2413aee7c1042187fa472ddffc98ef8822743d26f1e10fe185d4d8242a3c906898218c18ba1eeb0af587ccc2d661f8b0fe587dac113617f30672834742e8616a50f6682f643e1217710ec4823634793089d0bcd8216c3e6616b30f7582a6c818dedc99c8687b5c180258bf06327d72657d6780d34d1a55432b930a636cc48344c2f361f3304a58332c2d729ec974e4c20043e62e62110478957c3ff21fc15890647263d26eec95fa4b9f04721a15930411bc7853d933b9f046b7bb263be20bf10f498264d7e92159306a985f1410460953058985e6c3f36085b0f99832cc2d661df304a58596c161608cb0fad830ac19d60ce54c6482294194a09d70f848dd24108615893ae5834742da6098904768200c2c860b9105319058c3e1a16f906aaae8c33193089d0eeb87ae470c21f290f4c87fa413ae16a52f718dd243dba16d2c064c7e543e5a7cf0dfa4c77c43d26d34905319b8fc1a26179b0f99825cc3be6160b0f358346c2cb60adb052982bb4154a0ce530c1858cc178a15830f84832c55901d3498400877c4773e08d768a4b63c415da17a3371185e6c3f36085b0f99832cc2d66094b0435879ac11960ceb204387ae42b1a0d1d06249f9543ea21dcd043c85f041282c3f0d8a4e44452c91d1498f498294d1492a370d0a4c20042cb6095b35da87ccc2d6615a9057982acc6771ce498f4d85e6c1a26091304be8348b2c930a370b1baf1457862ef090eebaae242baeb2495110bf1242e5a08d6c524c256c1846dd88d924fae254442d9897e248235c3e6290f110477f1263d5ae680de24c30042b5a4e153db3b61242baa1dd56c5882ed43c8e17470aed858ec13b60afb0ffd949ec1881d8498600832743b6a1e4704a382d1c2e8e15db05ed830ec2c760b2704b3833ec3f7616670ffd8dd8413e216930549a5e2414ba0c3d3572b4e232f130c010632832741aba17bd05cc87664157209c10bb47ae2614c6a220d5c4ecfc56711cb8984a58332c2d7217f8d9c4fe6243e6dd389ec58826d43c8e17470aed858ec15f61ffb1018776262d66c560cec4e96243e66179b3ec9827ac3bd60cb30f5982b2c2e968588d2c4c252c199685898b5c82fe3f3131e2d0531a2623b31315f36090856cc12fa0a5b06896262618ca1f95694485754136a1e4704a385d1c2bb60bdb0b1d8276c3e0e0b2704b387a1c3ff615b91d0399f8c13ae1de51c86a3645d5121f7905a885f44411e08d6f544c7a4c132617c304d18244df8620952e944c3275b912096937d3835743baa0b271668826d3b9130c65064eaa3842f321de55844aa2243baa09b50f238251c2bb60bdb0f8382c9c3d0e15b906ae8568c2ef1a8898600880c4188247430b7d6c226180215810618880c415f616fb0aed82f6c2d0e08870adc82de3de130c9d057cb4fc56412f609050cb62c4df4eb3f10f9ba4c242bf61ffb41508576c2c760b270ba383574136a09d506188568de9419309863294e8c182a0a150b728779415720c01064e878b54a1215db04ed82c9c18820d5d06188568db4c1a5098600832742d0e1e470fb382ed43d5a08d7508483575af420ca704d1858ec19f20a3b2b9a684261802099305ae8568d46e2da61339a8774c18620953341d83103ec130c9d6d04832743b3215fb0aed82c9c1aba08550ad1b2983b413096937d3835743baa0b270aed8791c60e1b209860082fc418ca0c9d0bf6829742baa16190fca826d43c8e09470ba38576c17b6163b04ed82cec18f60b8706638249c134e9fa10ebd87fed1c42092505cc87664182a0a150b72879a41882b7f1063885c843f62))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b32b6f8216c8f658eb9864587a2c3e661eb30f758596dab51a6b9c35cad8e4a42d86b98446832342d1a16d70f9c85df43b0a0d370fab820dc18ca0c37051b85cdc11ae16375c5c820a43f922beb063d859ec2bb61fdb0f238209c3b4e0bc70f93a12e418aa7cf1429c612e6ce061dd51aa46e2e706720801063287a4c3f2ad739042285915f2721dd70aeb85aa414c60d130bcd8316c3e661eb30695821ac3cd6165b0f4585635dc725d02eb9cc30054d021eb506aa87754188209db0aed82eec2be209f10ae8858c4ee761dd705318344c2f361f330435879acda698339852082f44129af9390af8a9a04177617bb0fdd8576c17b60c3b0ae382c9c184e0ba7429cc7634c475f939840083194108a16450eeb8575c14c60d130bcd8316c3e661eb30b99821ac3cd61e8b04c085634ba060ab13ab37b8e66ede1e41210c87ba534b20a52db1cc7ce42dadd6398be4823944562ec390ef985fcc3fe60a2d0f0e87ccc2d6615b3044d857ac16b6d759041b9a8ad1301e239858c87d5d1871c239b2db9f0bb04730a8d42ac996dcb671dc39ad9cbe3a52981ec398fb282395293222b0c61cf33641a720b390b9c823943cca1765756c82234191a0a8d0b468350c106e1f37066b87f5c1a6e1e3705eb85d5c2e6e0b370f6b8275c186e16e7051b858dc18020c6504c9aed643f2a08d70b96bfb6583b23b21059385c9c3e4e08a706538576c17b61fdb061d858ec3c7615fb0b9d8341c2f0e0b670543828ed53b20c41040c876443baa0aa10f4c858c418d215d704dcb63c42ee2ced948788775c1aa61da504828254c3c660938d4ecc29a41a221e990ae087fa416a20c310eeba6b642badc1d9d1acb8404f2b1fed98632829143f0a15d70eebb63c59db30801053187cc5cc42208f0689823442f361f330b998332c13021fc1040266b67b1e2208ef56cc2cdce7e21f370feba0b642d9e22410fb587ccc3dd6264132db60b662dce175705eb8335dfe0265b6f66cc335df3520c36e66cf03a4146a0b370f9b878ddbeb2f0d9646c85b9c10020c6505ebbbd642d0209f7686cb1aa391b317e7055bbbd63e1b30a970f3bbbd63a1b3170504a282914116e0bb70be485cb5b1e261d6efacc215c15eeef5985eba5d643eca22b10feb8335db751d75993209136b2eb3b959066b87f5c3c5aa5594c40a56a376b30c6504a2831943d5a1f95534082ed47642660d269f82c9c10522870d1acf8404136a15d50eea8f984737217990b81877ed05420bdb0688824ec118e09f50bc6857034ab35b390feba15664c8225d14a606e566111a0c8d054687f5c1a6eca59066b83194106ed4e904a28235bc2b31df1044e87a4c2dda0d1d0ba982b4c11a60b13067285e6c10b616a504a487ccc2d66086b0f358346c1536158d0ba1895843b999a59840082bb42f465b64e52cc5cb4170a0cd70ef887a4d7b52f8e97af4a5265ab3217f15ecca0e65df320a650fa4825242d4a0ca5068e85d4c11a6c5610b59879cc1896171b054d8256ca00e089d1320b62a42e861f9b65cc82e0c1966d8f1431882344153a0b0b046587dc42c225efaf7ccc77c43d260ce5056987d4c2f8a0d1d62b0835242d660a9b04adb2e641626d8a9053e87bac3e666f7ae5ccc20043f360a5b0659856cc2ee615f30bb895f8c3ee18399ca74aa06419c9bd998f498564c134a15ed610ca4464c10e1f330fd1958fbab331df1044e87a4c3e12a6990ac9a4464154a1fa3067282f1418921fc56724a76241a3a1f330419825cc2e16158b052587bad97121f9913209f64c1662a4a9042d877a42d660a9d054da03a42e85a6998f49bca6522320a530b2d8256c3e6616b30bcd857ac14c67d92f94cc227412da0c25418ca2c65513231610f99821ac3cd61eeb0ac68317414c61f31609082f342ee216d55890652663be617f30ff987ccc2d6615b3044d85e6c2bd60b5b6c546a2661002089d0612833950632e3190f9985ccc12e6158b05258252c19961dcb0f7587ae42b4a8b19062eb048410c61e83371187e6d47920cb30f018302c3f32ab1904c0ac4856231ab199bd89d1ec61b98b198fe18200d8ac216d30b598236bc633179b05898208de9d1831984008250c14fa26410f75827ac3bd60beb0f99832cc3d6615b305798202c2eb60b2b04b5859ac136616d30ac68778ca01a173104c0ae485623308f10b208292322331df10f49b706414fa097d13209ce043dd609eb0af5877ac3e660cb30b5987acc15e60b2b04b585fcc2cd6158d610c87c2514320a330be983394178ace48c50cc77c43d260d1d06249f95419ca47673f71708663be217f14a74857b4faf5dc198ef8a57a419cacfe90bf8aa0642bda0d1d30439f5ecf17e16b30f9982dac2bd6085b0b2d832cc1936d8a8d40cc77c4113a1e93052995b7c2cb6095b068e87ccc2d660d4905799bded8ac21771054e87ee4b4adcfe98ef8b9fa4178a1f090ef987ccd6851e7e98ef887a4d47d20a530b2d82d6c3e6615b30579875ad9c921ff33c5f87c241a3a0b890f6685dc347d31e9376f487ccc3ad6ce493c5f85f4c1a39ede98ef8877cc3e120c4968747d7a63f960c2b4c74828ab2bd308010ef8822743d260a654a74aaba414660c330fe987a941a3a6e230bcd87e6c10b60a5b0f99832cc2d6615b30ac5834ac10d61e6b04258786c153640870af9821642b1a17433f2a85e242ee217c106309aa5c139a0d03054e91d9b55d31df10f498294c2cb6095b05ad87ccc2d6615b305798342d8ac21ff30f84bd3a418461f5150a493b5cd769f4e9c874820dda9d317374f94653a63be217f104d287d24adbe0d1cfc74c7dac19d60aeb4c74c7ccc2d661eb30f758596c10b6169b6c54743a615da0d1cc874c3194148a1f8505b7703a6166eaf68c074c340cb4321e1b05d1832cc3f360d12d7b4f49a514d29a6905ebac9a53cd2a7690fe7ae9a34ed31e934eb487d9445621df30bf987fcc3e6616b30ad98226c2f3615eb05ad82c4c1a26bd690b468330c741208c2deb4c7d3c3f3ed8a8ceb4fd5a43e9e1f9f7434825c58f51) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c59349388393ad8b0b197e62acb156cf21fd74562a6b1574d24ef5461066b1652b20b853b6db70e55e018ac5851abe6a54351b2c586328578c1a8a82c50efe954fda98982c58febbc6a3f98b0c650b9c85d95718a15e306a2a5315a98a1fd75262830dba98b0a3558fc653163faec4c55262d4154ad3dc4c5861b9fb5484c66412dc62ed9e42d421fd70f9ba23150472c238c462c2df43c8661b314ac7431611ae1df10f49a3d158e8a0bad0bd682e5c3eee095f059f85cbc3e72a9f8c7a2c5c5c10ee0b1f0acf858bc3e72e485148171d163fae16d70f9c82cdc2eae16e70ef8a31e4191a0a8d46a2be6e42bae1dd70b599571c17160c4b06158256cd24e46277dfc85fc42dda6086c6a2c79f450621eeb04f5877ac17d61f33065987acc2b660af30595825ac2cd609b35cdc87b542b1a3a8922bdae48411e1e1458f1b85b5c3e720b377f22e3215248a0cd75d2285f251c8ae445068763917fd02d64552228779bac8b1fd7432285d5c456257cb23336191611ae175735156e91617ae17570b7387f5de88a08d70ad6a111418ca7e17355d6491619aed6855a2285f25588a1717043b82c7c52062c312f656b1162eae16e70febbd116ec8e76dada22c2f5df08a170f7222c56b5488b0bf12d469dc33088b0c7d3b867e117ed0abe8547c2a2114116e4ab966c2b7613108bc045221cb81143bcecd85048b781164562c2857ac0701163b8a08a94fc2910e56f0a08d6cfc2c20043be216e104f082d631f0b1f8b4f428212b6f0b0c6542c2bd60418fa28310f75857ac3bd61f330b5987acc3f161fcb05c58256c2e9669270f5c909ec61be0b510be18ac4c2be216153ef27761610021df1062885944b12dcd85a18a916b463020b270f938576c3fb60bbb0b3d98c530b0b08010ef88572416ca22b106288594484f60bb7300a916b463020b270f938576c3fb60bbb0b3dbb2137d0b1f4b0465a7a163e660cb30f758596c19363470fb42c5fcccf9634b0eb42c7d942b0a08850b42af215650aaa85514282fbc1a1e481b0bb76aa16b5721de7058b9ceb4122db285845b82edc2f6e4ab939d668a17050ac285863eb2213050b08d70ad6bd603790b170f04779206c3fddec85845b82edc9572e878c642c2234191a0a8d0b73b5415ee09e4858fe5830ac3e6616b30f758a0c5f371d8858f0199ae411b20ca90b087221611ae5aa30aeb7c216113a0ce5164887f2c10560c2b051582ba43e660cb30b5987acc3dd6084b0b4585a6d44f1f705fa82aac136e0b1e9305298596c12b61f330b598322c3f16089b0af59929d960aa604d582ff9e43fbdcb058f49859942d4a1ea505299ce042cb61e5b057487ccc19660c8b0ab98592c3e320c990f2c9d1edb0f1f5058b56b18047be1d505863e8c604164e17270f938229c194e15db05ed87f6c1876163b05dd8791c104e1f6704dd85e1c2cf60b67054385f1c14760cd774fc87f5c17ae1757046b85f242b0afdf90edc826e4125ac604d302d829c2e85c6058f49be6e42d661e730bf98282c17160c4b0be5830ac2ed60ceb054d8256d600aac050ee2822a4be8e1ea505298780da8521742d602c20043be21e934402833942d4a1ea50f848294c3ea2096d763c8292413e61e110f5987684168275c6c402c77c5000a1e92d802c77c43d26085965fcbbfe419ca80058be282f1414a61f090af69021bdff31f257dfc858dc146e1ed72aec87e550192b9a90f5a8774c3baabbf8fdfcc32948c4dbbf98eeb856942ec61e4905388341397f31e930ee2822a44a260ce5335c82d6414a65359051983473fbf315d70b1bab7e4146d9df98624830957771adf986009576415461f95406487ad43b1a1dd5279a697e63be21e93041287f1414a61f090af69aa1bd3f33b9f051b6a7e72cf20d1d12e88a0c3e3f31dc526636c7e618ca0b1906a2877f4126e86f9063a878dd8df2eef9069cbabe3ddf316e77b7c82f5c166ee2f8fb7cc2ce42e7209d70f6b8dd4cabb2b8f8e37cc2235444186f9d57c834e43c6eeaf90546828dbd5f30b37697c6abe761f2088d5e7c82cdc3c6ed2f98b7382f5dc5f30cd70feba308385f31de70b478343d9cf1bcf9862185fb41672173904eb87b5d630237530afd82fec2bb61fdb04ed87b1c131a55d962106e3e6132615fb0bfd8c6d5804215db061d8358d8d81b0f985eb83275fcf21e3750bc82cdd22f28779059c85ce413ae1ed758c08dd4c2bf615db04b38dd84abb2f7c10eda82ef463698779e1bcac5e592f256550b0185b9d1842f3795f3c85c3be6f30801044ea3084162a1715105ba91e386f30801044e87a4c3d0217e7055b82674173a0acf0467925d4acaa1f6b067582bac2c061f330b5987acc2cb60a1b0b4d8294c11fa6882e4bcc317c132e1d7745206c5e62cbe1d974610645e6191a0a8d0fef685e611ca16e7059ba79e3fcf316ad573c6f9e62b5ae9a92f4c679e63fae0cd763546b9e78c0265cae73cc5c3c3feec6a8fb3cc24dd6cf3e2390f1bb89e32cf317c97cdc89b441a39c6798f75857ac3bd60beb0f9985acc3d6615b3064587e2c3e960b8b0ba5826cc998de27985ebb09e344f364a7062e709e7e8f21f36c13cc322c3d161f330f59827cd68f1ec79840082924ac4e08f0c63cd611c91b5f479859bb91e368f33a895cdcac48411e1e4798febbe1e348f31e930b2d8b614eaf5f879866bae1e62dcec878ec3cc7a0c15d20838f43cc31942c8a76e4e43cc5d5dbf718879844e82a6c2d66168b042d82a6419320b13068985774157a2d7eefdcf58e5b372172d05c2ad8e4a42ef8e97af4a5264191a0a8d43dc85df42dad87b9d8dca4ee42dadbbb9bd7a83473b7730af30f79857cc3e6616b30ad987bac2cb60a9b42dc64ee61002f9b90b5982a6c12b6d5b976dcae6e475125fd4f6dcc5ccc13661f330ad985e6c17d6d8a8eadcc2bcc2be61f330ad987bad0b730a5b6c547e6e615665a62dcdcc7a846f61d9b98f16a08e54d72b639290ba7084a14df1b98ac4ac6e63be21f090b7683475fd7294e904d2b8563fd731e9306729821c15a6) (ReplayFast.packedGroup 6 0x2fae0ad70f73820dc166ea2956f8abca542d1a0cd70b73878dc17ae1757215fa3a55ecf216a1049b87cdd432a17050feb8319411ae172d518ab6ee42dae1f85052292753432b1f370febb2c55bd2a0b19574a77a563eae1737654a830db5d2b0c376b7287cdb1d2b15e30feb85cdc3eae08d7049b830ddb52aca95058c856157a29da95863285c141a8ac315277a72a561a6ec6a90b6b7ca57be4a0cd70f1b82f5d614a08d6d14ac25c43eae90957b3cb7c5419ae1fd70f9b878dd712a168d28538a56487f20bd70bab85b9c126ecb15718ab0c53712b0bd70bab85b9c126ecb15766cbe494146a0ce1618a8fc8b212b0c650af182d142e6edf15066b824dd3e29df158f1ba6c533e2b1fd70f1b834ddae2a50a70ad69f2652f49d7158b7382f5d8e2aeb150b6b71c561632f9256dd2834dc2b5ab324cd8ac23958ac9eb15869b82f5d2649cb158af187614170af6797cd490fe5d849e3158f0ebb0e3462b177d6e7270c57adca1f3749f2af4561a6e08370b9b87d5dfc8a16a170128235dc94a0c8d0546bcf94125a1df17cdc85acc3ce61d730bf982e2c18961e4b0ae585f2c1856176b06758246c2e360a9b04adab055374ad3a5042cb48542fe21fc50672b10543be2089d0f499891d8fca15a5061982bb42e860d1d050185e24a6b20c5d05ac827a419526840e90ac77c43e12d4150fb882bcc13e61f330f5987a2d17ca08256c426b0563be21f994a0a87c24cc4ed415a8e3877c3282b1df10bf8b6055882b0c99064587ccc2e668278ec0ac22743d26a0150574a92a414a60c25067285f64c48e75430ba1680563be21e933123b1f953fca9df9067267f96113a1e930ad28564c18660aed0ba1834741a061edd2c4a9f9538fcb089d0f49b97943dd2c191062e8564c10060b8321f162f96691261c6f9f2c34dc18fa55d93e1a64f9618ca0b450f2283114106e17370fab8775c11ae15d7725283234151af6e50b50b9794125a8d44f2f2c2004ab8e5d03064582a2c2d161e8b0f99832cc2d661eb30b998562c1996165b0425830ac13e669272313befe412620ce50eb882344177209810b74877e3edcb0d370496b6f13adcb0c650af1ae1e42efa16a12ee183234151a0a37041b85cdc3eaedce5046bae394108a16450eeb8575cba06168b0b5982a6c3c5a8eb8ee72c20042e5af9b96ddca21e51d7216b3047887dc419320a9904ad87d042c42edb904c06e39611ae5d5504ed8776c2fb6083b0aed82f6c3fb60c3b05dd855ec2d0e17870b3d82a1c57d61ead55b2b3d943c5af5e8e7b2c78b52932f8e9443ca3ae419320a990454832a4155215d713288775c2fa2f1b93cde6ad963dae1e2d7ab282fc418ca8879475c8326415321f690f94997b41312e5650eeb9740c2bae16250be882de3eacb09b90adc997b42fa279bcf2b2c3194174a4cbae2b2c34e4167217390f9c85d9415ae1f5705eb8335c3fae1ee70b73b41942d42b639049b87b5c106e173704eb85d5d9cca50a74a52830db9ccb0d37051a9bb54fdaa0b6121318276c3bb6083b051d8576c17b60c3b0b1d857ec154e17870ad382a1c194ea865276aae094191a0a8d06a1858dc146e8481069b87e55d22215d50632834ddd2220c190fc1b98841332087d0eeb831a43b461da504dcb6625b321a865863287e149dea1dd70b96b9883a0cb0c657b3c8578d00ca0d450b6b601962e6e0837069bb5e9411ee1f2f7352b5314186e0a2d0b46ae093af4bc7a54bd2c34dc146ad4c570a271e976c7250a77352828b53649dba58f9caae93374b99a5042cb2fe3574b8ba559d287a5b174bcea50abbace962d1ab624e9d2c77c5f37216b30bf98312c18560a9b04ad8236d4bf2f0850b5287a956e0a1f0904b68780c2da643e35302b50a43dd60aa90f9987a6c124599a58ee297d1d8cf21ea55b828780d4c0a089b064d82a6c3e660cb30b5985ccc2b16094b04258232c2d16f1f8e752d429c186e44134b92834d5084a4e26f352c5f5c1a6ef6790af1b5315054a0c7d2853bca942d9e095f45928277be54b0c3705eb8200419aec2a50640a2c93854bf8a5459260a961a6e0c370b46afc95594a1dad3b866b29617ae0cd76a5285e5c11ee94a4ea52c34dcee1994a58b16ae093c94bf445048a85d3c125a90a4fc52c34dc122a169704bb85d3c3e3e0d5f066fb8c952149b0a5849685b9d564990a5869b85a5c2cee097706af8337da049bf25851ab5c93be4b17c904728779c3e1e1ff7068785a3c101ef924eb92e9c95764997258feb8335d6049a7258b678257cb32af3250b476ec9617aecb254d92c5b9c19aeab258babae093964b0b2d046b62c962c5a41def992c2cb483bdb325851a8b9adfc899325e354bc6a3c64b0c650516a34942e1e172d059685b7c3f3e0d4511598c9eda9898d25f29285b7decf20d2d067087e7bca4b15e30b1687e7c19c2d4c4fc92c5f243eca1fd76b1282c64126e17d70bab88ac43be617f30f9985acc1916089b0af58a0c48cce0cc3201585a843dcef679046b826b4d455b6258b16ac093ac4b17570beb824dd884aec2521fcb68943dcef678ed12c31942bc60b450b9b87d5c3dce8225063a9199c18faf1a9069ba1be5c2898225869bb70942b5a91a8ee12da8ada98af1a8f612c319417ce0cb70ec78263c181e088f2b6ab0be41a8af678e212c58b5158984258fbe98b6cf825b825856b85f5c106e1ee70fab824dc1a6e173768126c0963efa41dee812f5b143fae8024f012c3194168a15ad1735600977f8a505520ef6ff176c72efc50af19485bdf8b0c650f9bbcf15b78a0d2f463c8223c168a87c5063e910e4ee1987c5a21cbd604fe2e41eaede2c3195c28a17050f2282d14188ad0c4f9e2c31942d42d5c50697bf714edb6754b204c8303bfb8b0c65063ea3714fdaa64130622a66a4145d8dc586328303c8d724098eae2c3194db862831463c879f43afa0c7d0f75857acc1ca1f330b5987e2c3f961f6b0bf982e2c12b61f1d221c9599cb4567c350b8287914168a0c453fd98783c121e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 3 (by decide)), ⟨(sz.holeEC 4 (by decide)), (sz.holeEC 6 (by decide))⟩⟩, ⟨(sz.holeEC 8 (by decide)), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 14 (by decide)), (sz.scInitC)⟩, ⟨(sz.scPropC 1 0 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scIncC 3 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scIncC 4 2 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩, ⟨(sz.scPropC 5 2 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 6 2 (by decide)), (sz.scPropC 7 1 (by decide))⟩, ⟨(sz.scPropC 7 2 (by decide)), ⟨(sz.scIncC 8 2 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 9 3 (by decide)), ⟨(sz.scPropC 10 3 (by decide)), (sz.scPropC 11 3 (by decide))⟩⟩, ⟨(sz.scIncC 12 4 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scCapC 14 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106)) (b8 : f 8 = false) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 84, 87, 97, 106, 113, 128, 144, 213] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h84, h87, h97, h106, h113, h128, h144, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b42 b43 b48 b53 b56 b64 b72 b106
