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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81922811273347) (leaf 90719172731011)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)))))) (.fork (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028)))) (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 94018647187587))) (.fork (leaf 1155085) (.fork (leaf 24740957888517) (leaf 42333143932933)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471))))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (leaf 81605370723245044590043146) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 120295719821861886777966726)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 29139004465157)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 84626873552489231146975240))) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 3959676955) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 88521357615247) (.fork (leaf 87421577519247) (leaf 122606218076311)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 106113677910169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528357404677))) (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))))) (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229502117))) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 97318121824393) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59926403964965)))) (.fork (.fork (leaf 59927477723179) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 61026049810471))) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91277957943850287122169894))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834773) (.fork (leaf 64325255864341) (leaf 64325524299797)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 65424633258023) (.fork (leaf 65425170161703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 100617327796375)) (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529)))))) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 97926090784102505085681668))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 47834057990151) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 57730333745223) (leaf 57729259986953)))) (.fork (.fork (leaf 57730333745221) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 119310502109321) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 50033081294923) (leaf 99740291233316286277107722)))))) (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 1679437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59929625468997)))) (.fork (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 130305886871693) (leaf 130305886822541)) (.fork (leaf 130306960629901) (.fork (leaf 139035177109791426989342916) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61028197556295))) (.fork (leaf 61029271330891) (.fork (leaf 61028197556239) (leaf 61029271330887))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 113813078204559) (leaf 131405532684431)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192783)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 114912858317001)))) (.fork (.fork (leaf 140244250521373594172883088) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 141453323896930263275028676)))))) (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 65427317923927) (.fork (leaf 52232775720983) (leaf 65426915254343))))) (.fork (.fork (.fork (leaf 48934106488855) (leaf 65426915254295)) (.fork (leaf 65427317907527) (.fork (leaf 52232641372183) (leaf 65427317907479)))) (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804250415255) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))))) (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 1810525) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053652125) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699514015))) (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690051153) (leaf 53332690051105)) (.fork (leaf 53332555800657) (.fork (leaf 53332555800609) (leaf 53332287299617)))) (.fork (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))))) (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 16309346531)))) (.fork (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264581) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 134705812644067) (leaf 128108474425541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134705544192165)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))) (.fork (leaf 147498100659037338362216616) (.fork (leaf 147497805479605312215908520) (leaf 1941613))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735)))))) (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856913457)))) (.fork (.fork (leaf 62129722695761) (leaf 62129454063665)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 68727329300533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582258228)))) (.fork (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975031351)))) (.fork (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 2039929) (leaf 66528440393833))) (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528440295481)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440164409) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403)))))) (.fork (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980598971)))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245)))) (.fork (.fork (leaf 141304224768237) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337)))))) (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4325663) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276537) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007))) (.fork (leaf 4260159) (.fork (leaf 4292927) (leaf 4227393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4309327)))))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4243795)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227433) (leaf 4260201)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4309359))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))) (.fork (leaf 4276599) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4325759)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (leaf 4505989)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4505991))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4522391))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4522393)))))) (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4506023) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4440499) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4555189))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423)))))) (.fork (.fork (.fork (.fork (leaf 4440509) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4456903) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424145) (leaf 4489681)))) (.fork (.fork (leaf 4538833) (.fork (leaf 4407763) (leaf 4440531))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4538835))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4489693)))) (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4506085)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424169))) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4407799)))))) (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543863340) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))))) (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616)))) (.fork (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 9664421904)))) (.fork (.fork (leaf 14698020880) (leaf 15771762704)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11543928876) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488)))))) (.fork (.fork (.fork (.fork (leaf 11544059948) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825064995) (.fork (leaf 745507) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 16308863020) (leaf 136350985551916)))))) (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 14698266670)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 12080341044) (leaf 15772057652)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 12214558774) (.fork (leaf 15772074038) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 1925179) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 13422362691)))))) (.fork (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187))))) (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 16643981379) (leaf 112163608428616)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 113263388508236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 14698528846) (leaf 16309141582)))) (.fork (.fork (leaf 136353267253326) (leaf 1925211)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))))) (.fork (.fork (.fork (leaf 16643981403) (leaf 1925235)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 37716295688)))) (.fork (.fork (leaf 38119047188) (.fork (leaf 38253281302) (leaf 38521847846))) (.fork (leaf 38790381618) (.fork (leaf 38924746820) (leaf 39327498320)))))) (.fork (.fork (.fork (.fork (leaf 39595999320) (leaf 4964915)) (.fork (leaf 5046879) (.fork (leaf 5128809) (leaf 42820592185)))) (.fork (.fork (leaf 5309055) (.fork (leaf 43625996859) (leaf 5390985))) (.fork (leaf 5407371) (.fork (leaf 5472915) (leaf 44968337983))))) (.fork (.fork (.fork (leaf 5489301) (leaf 5554845)) (.fork (leaf 5571231) (.fork (leaf 46310679107) (leaf 5653161)))) (.fork (.fork (leaf 47116083781) (.fork (leaf 5833407) (leaf 5915337))) (.fork (leaf 49263829579) (.fork (leaf 6095583) (leaf 6103631))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x75f01d681cee076003b315288a8fa54a7458b01d641cec0ec703af03ab87ea054b8279ba21580ec80ecf6a61228381d7e053143ac22d38a8c44eed075b2287c0a24ab921d9e8ebf2a34952f5098d52ea1d5e0ece2a54876183b0b4ed4767c31e81d7e0ece075781d610ec807616a56952a5098c0a1aa8bd0531450701454a8c2af720eca4ab11d6d527d03ac83b1c0ebc52860eb104740757952109e6ed47d03ac83afc1d9e8ec72a4722c587284935213f821d781d5c0e7603b2151a4a8c751860ebc0eae073b01d90a8d24d9b69278158808725461313f0531463d014581d9c547d03ac81d92a3e43b1ea3643afc1d8e07652a3aae50916b4264fa5e90e7603af151c4a8d63ada098c524f2976a1d9416b5499a0a714d460eca075ea4c90c7a050d814389e6ecacf13f8521b85c3ce1b85f7539da9da83b3da7c8076503b003b381d5e513f442b1480c0eb0d29342c481628a7ce05a4047db3b3d19ac0ce70675833f80d1c06910693834e81a7c06a106b701ae40d880d8e036501b50a834d2ec297281340a84a88fe051f814e5a82288fb42e42325d712253f1052d219840b740c2e42e2a1808123c26b202e8a1359097804a9410b08fb4487b505411de867a433e2333c19ae0d1729f421482846c23ed133e54140487ae46571c423ee11f688fe2a06813250d128ccf06674f2082e42325da80484ba2549019490a42053944df0e244615630ba11f68c975c4894fc4a7f84fdc0a7305c8464ba29691934066102dd030b90b8a860545db8a91954fc1721192ed3d304bb913050ba28c9a0300018398f844895c70c1d940be226ea561f0531428b0289c0a220760076703abc1d768758475d34a4d0b12058a29dba2158a7a685a4a2b104005c750c0b90d12868a468b2345d199e0669066b0335c199c0d1a034c836980d2006a1033e0e4947230cfef0232014e511d6845802770103112ec27ee0eca05a4a3db0531463d13c3917dc08561877216240b14076243b003b381d5e539d03ac34e390a200a26075da3ae9605c8d16466b01b28168f3ae208008b4e2767b3bb49e104eb8066b011e111de84c9426521b50105e0846276d840c83ac2aab90db88dbb46df21b811b7406de06df81b840ddc0dea070b038781bcc070a0d7d02d5ca6d4d37945a3cbd785a393250971e4f08275c01325099484a80254812a81d74914c075da22f89d8ebd9e1d6e8b4729ab811f90a62cf08275c013250994896f04a78b7a40918d353075dac0b81d748a46045f04f68276227695bd208be5ecf05314297374c827281398139c09cf053701d681d5e075e03ac83afc1cee0e762982a21589c6c8764075ba1d801d9c075c475714ce4728452940ec3076502b10ab7555be843618c801b711b7686e04371236e80dbc06e106e3037e80e540e1e072d01c280e52530a156e148390b12058a030a83b190ec4c09043b282a7c88968aba0298a1d94889684c1060f908cc099885f0475da12c418b60a5b027612336266c14c5143e2bdc475da2d3a119c14c59e6e8c7a29802145475b43b380ec00765297aa1de01e9ed2b368ca81d850b440b16a41d52f143b281588a32b450e9c6cb9422959a168a9364273e97554b3009a13fa6a5d0d2e61d2f52b9477522c5a91b423ed9d9e8cd6067f01a440d4206ca036a01b609fa45087452b0295ca0ec890f42da0301c196cb1f06819328551aee84aa06678365c312428ec717ccf31052b941d9180e5032436421b250d948ccf033483358199c0d1a034a01a400d300d169f8f394203b0ac821a4e885652908391c875f01d949e6e8c7a28ca94a810be239422953a3cd80fa852680fb9076143af010010eb252a14204d268a947d26883b281d85162c527e694d22d6d61dc1d780eb25295474f01de294a41d9561dc2d1a9075445d0a880f2e02d2528483b2815101d2c0774079703e3c0faa07d92931d28482d2039da93541d941d2c0ee603ba01f540fb348160ac549d6127c0538073d83c3c1dfe0785078b01e02927d49ca93743afc0eb3481a1e6c07d415331499c78b41d78a4d20e7603ac83aba907416983ac42d19f7041699f7041588359d44fe95632b1e0a6285a2292c03c39169c05a607db23e7d0a2a19a80de4d195a92983ed99e6e85a5021c8f9f863d02d181f3e8439a32b093e053783afca46a84c603b203af81d5c11a8467da33f9199e0cd6034481b201af411821ccc018656a008856073b93cdd0eb085ac6a2b0b46a40d0eae075f01d90a422521b53f8148b41cef3cde0a628c7a028b03b381d5e0e772910215c4733085f12563a1d949f61450e0eca521d45ad4ac49a8ab4656563c14c50e7c0769078d81e300f028788556d13e850a2b3cde168d46a217de36d1641f075a075f01d801cee0eaf03b201d941d9d481617defb82a36a0ebfa4010531428b02d68d67547f95504fb829c6c51fb463d3a128298a3b3da3ce51ed03d2b3c600f10851628f8217c44e10b0ee4e1040d71d1fb5e08298b450d141c0a27028b014468c2c14c510ac51d503d2b477c6db634ab132007818298a17c4a3b0aadf5904a144495981e8a0a62878153ac26408298ac3b52304cf1805f382fac0be20d7746bd2a705199e0cd6068f834fc1ade0cfe034701b50171ea7081ccd0d459561e8a0e0513814580a22337f0783a1e114d1e392529c104c628cf946989e6c8ebf28d4146b0965cabdc8431135242870db6d9c3b01ea0ac44acf95850531463d01454a3408bfb1f955195875fcac78298a273814dc518e463d01454a3285195075f946483b0c158a7e343afca322aa827cb50761556fac641904d3cd910ac0ebf0767b46209c4138860bec0c2719b0935283ac223ed192ed17828b8a16b816bc074e077781f500fcc0f4e44e7cfca874701dc00f8c0f9a07a32273ca126604a1d7e0eb644e781d981d5c0e76047db3c610b12058a28ac13b3d1d748ebb466b0e3a80d1c0691035081b50724a391867f7823f816ece10617ce118246bba1af11af686be4667819a419ae0cda033d01a980d680d66033613b38156e0b1a09158dea0849c11e21d8e0eb644e781d98a130512403ac944b9127c513868898785a05f944d5a22439ee1d7e51304757046a169f4e6620eb08eae6a2b075e0757039d81d7e511703ac22d68a22005315d0fb75583ac942d4a22c893e288d23a380ee007c60c0924619a6f43ab81cec0ebf1c4db6db83af1443d1e1c8b5a023f2b15961dc17c561dd42dca17c50f8288421da14ea850d9a1bb510113841440d1cf6d0d90e8911a82850c0d7851d812a0a1f82708287b07588200223ed10ec043c09ad0d1f685e06908298b434081ae85f108c1235dd1af48d7b46678335819ae0d1f069f81a380da80d2e1c928275c6f209f61422b030f8323408fa454329ef8200223ed08a208a6748d2a3056b4040c50e4c8e4f46dd036fc0ddc0de654630400447da24e80a6c11a84228822986f20076e5500ab5a0206287264727a36e81b7e06ee06f3509b8697a1a61199e066906bb836980d92471619fcb4f9234b0a6f050d01420142c509e2853142a8a14487be43c2ad8107b749d581cf6874656b9874483b421db91dbca7545ae750a042f8d08983ac22d6a06bc3c390f70b6041eff076843b729d52785c16200b12058a073b1415683bc34fd0d428ccf066b035dc23053b3e180e2759426c212a444341d6162ac3aea0b9085394893234fd0d4086a14351212e8199e0669066b0335c1aee0690068b0365a7915415e8354325d0ca48da6436a2333c19ac0689068f81b201af439492834d032a79f8fbf864ba299814ac0a570329281cd1b4c8da7425d0333c0cd20689067503498131e84c944d38de2e786c2d58806247de0be210314393239391c9e87284394a36e80dbc0dbf0370837180ddc0e270390039bc0dd80e1e06f301cd80e140e3e037101d649f960ebf03af03ab80eb0893e050d13f7d13b604ec02d250319ca08c2e864bb3b3d19ac0ce7067f01a080d1c0691069f01a841adc06b9036501b50a00cd01a451d812a0717c8a5703292301c942a30ba080088fb464bb40200a728a56052b8243d0ca488af02da13c6d0924867c4443a335c10b6041671d708fb68000c97847da325d09a04fe927fd814e5147c051e03292243d16f4e102149e4fef076321d891d6ea6ea054f92600959c8ad7465d82aee7f7414a5c8c43aed14b48c6e0493811c8282c325d147604a80c8a214e54eb204d6432929ac80cc417161d748ec667ed0762824881486777410054dd4062a054f9260015ae8b1b055dab3c847da325d0a400a3f03292243d16f4e1563e761d8a9e6885c548ba1182851db8cc8298a13180a2a0bfb03b213ec10ae20ec727d893eed09cb3eae1cec4fb703af01d9a7d1c1398139c075c475ba65754dd53e3a0b11088a9f5484e5076393ead0b141d8a0ecd3e969f0c858827cf01d981d8e0e7603af01d641d7f08621cf60f1603c2cf39830882df809cc09ce03ae23add818c195d46fd21bf91b740dbf036e038dc0b18a6ea8423064c46fd237f92b62c20146dd01b840c6b06c60ebc05c9679f83b1c9e84076627a213dc109cc09ce03ae23add818c195d46fd236e80e6810dd1375107dd15b685ee2b634f6127a333d2555348c06073b108619ece4f3e1e1d040042e4308610a8c0a8e0ed04f12820021721192e8817073f01da80b9805ce03cd21e615748aa9a46b7a1ae50d748c0606678335819ae0da60361036580ca485f8608b07d103a603bae09443e981d3708620b12058a1f7f0538073b01d9a79e42d5a79d42d689596997a1d7e07599563403169d30f0e077fcab183b21388c1d8f3c8e127c4ecf48b605c586bba35e91af686be46678335819ae0cda03448347c1a5e068e0697019b1c6641d7a790ce5242e8d3c5c767c1a251a2e8ccf066b819f278b410010924b91a08f138866d8907669e27122b27671091823c43afe787c325d1b4c14366f570759073b4f09860b812e8270414c5144ca76e1d5d3bf60b9086ca466b034580da004ca4264a19190c8a8bba02f51fd6a71a93b35169c050e271b0e849971e4bd7264a016240b144ef045f70eb6a76333b9075b4af5c2e2c19e919ee8cfa46678335819b40d7706d301b2a768410019d9e8cd6036501b509daa4edb2767048ad57f433390cd88ccf066d036780d7d2a360cf48cfa4667833681aee06d2951b066a632d0857237b0b47271013ac99c6c3a12610e3942848d023ed121e8b7602e2b3afd9728852c9a870c97429cae1050cb40cd61f6d21b419bc41a251a2e8ccf066b835dc1b4d2b569d604e367425058802c482c581d6c89cf05f70286c0eca0eaf03b0014c50ec28762476701d611d8cce8e4250024fc35f486f146f3236e81b7e0e2703900396c0e3c0e4f274821544479f394260728abb24ab4e600200214c5192e8a9f273aa1440144c4e4f475da3ae912ac06320322a36790da28ccf066b81a940d600d6706d30345c16344e3b605d0401605902b5d0aaa0abb0208a1b711b7406ee047d211f1117408c61b9d83aed0c64064546cf2333c0d600d67565b0412022f016509c9e08fa605901bb91bbc8ddf46dd01b780dc20e3a039301c840e5c0b1b6e2304004298a1440144c0ebb475d218c80c8a8d9e4368a333c19ae0cce03580359c1a2e040c458d0c0b908d4e6ae3dba88271308025dc9a58194a139e3ada127c053808d43386d19f68cfe467fa1688170e0ccf066b033680d900d7a036b135d40ec03515819104c60757ce189db4bd0f82c51354076d29cda4e6ccb8f83290a6f029c132508d45366509ca04e604e7014e014ce0a6e26d5a16200b12058a058b018540ec00ecf43ac83afc0eca0ec703af03ab81d9c0766075ba1d710ec28e7603b123b19080285314326335b8153e075845a7136fc9b82909b4393239391c9e87284394a36e80dbc0dbf0370837181b8e0dfa06e701c141c3c0736038501b889b94041142600226c1576042a44cba231809620eba427611e3411dccdb923c223aed0caa0a5b028221951198e13920964044504cba20e912fe0456023083aed9b583aea9ac440434d4f053142890287c1d748ebb63c6810010c6408cf2119a78810c8a845806cf2333c199c06990206220fc28051e34f1041d9847e60ecf475f936811e6c104846b7a333c1aee104c76d30e76075701d780eb2407f76d3075925678761a5c0a15880ecc0ecf4763935f49b0e4d89073b010010a62875e26bda20580ef84d8595630e7e03b54d7b83a503b9e6bdc28380a28051203b421db9127c0b4e23c6bae183a801de80ebc4d744537846a11d7e075995db104c6d914d4e03ac83afc168e4d5220464ad48298a14500a628b57054f902c80adc909b560cafcb00e4c84a02385404302b622ae8157610cf09d9a2679181c0dfb615021b78088a06e4038c015f1163c20ea4e6c8ebf0826245d20ca416200b12058a075f81d949a5207590298a1d80972a85140eb108fb42e42325d16ec05c54657019680cb00646429ca36790da08a56024a0333c19ac06b006b381b140d940b1a06172435059dc10010b740c5e536d0b4e028701d6411f68c97656f12e3c97ae4c94266aa23f899bc4ce0667da14c8125e0494052b014a40b8a8cae032c10d4519ac0ce70348836380d9406d41c010172120984a8d46172367d99d2860e433491e348c60845802e501a180d3008ef444337de847da325d0a72865a0657828f80b8ac351424a833580d9406d4267481919951a85f206bba333dbdec10011b3e86d243348336819dc0cfa04772c7e8477d2e50981414e6192e8c9a029602de89842cc445c20a333c18befc6a11f685c8464ba243d99648c9a2622214a818be0539428f01244147e4939646e21715199e0660033a034381a34069206bb923a5133e104c1937a1198952406d044bda33580b9406ca25c00c2e864bb329c9888865246d321b51199e0cd606cf035e80c64c9be0b9085b402909318098d04c8a4868a333c0d600d6706bb82c680ba286320467909040b3c88ee455b4246867da33f919fe8ccf066b033680d900d9e06bd01b5a546c10010b908521029cb318098c68ccf0667019d01a340692034a01a641a760d7704eb8296998d005d16120818c0182e311d46cfb27890cd20c0703408267c98d4040c61234c4688deade2cbb0c30fc0c004351465b2335836c436780c8c8620972f0400430a017c820988d77435e235ed0d7c8ccf03348335c19b4067a0340036b80d4c06b406b3019b0196c8b1a063d8b009119c040c6127011e1104c124a11f68c97660ea17c80be8104c5039a35dd0d788d7a46bda333c0cd20cd6066b819e80d4c06b4067f0359816344c210487b30a10cc40cbe029ca147a49cc23ed192e85c542488aa7d0a72b9b863bf08fb447f12e5016f4debe11f6cbd4029cb2fe511fc4c0a45bd017157082b7af5fa3a3358199e06b646bd01b401b4c06690364ca8d847da1721192e86525f6d036990da885c5466783358092a067a1bdeb0d4511dc85ca04efba96847db2fcd0a3c090f467da333e50b423ed192ecbe20329236990dac8ccf066d019e81ad64939467f8fd1c121e85c5424702cdc4774325d97b68ccf06b5924e57e8e0cbe0b8b08fb467d8243d09232e161a7e86a165c606a28200223ed0b908c97429912e50975486620330832fc14ae05c5588ea36791b3e86d043692333c0cd20cd6066d034680d4a06b006b381a401b0e06ca1c20233e809a00b1a06172aa7d123c08ee441f010c574aa059c4302a1729cdc423ed192e865246d321b510dac8ccf066b033680cf4068521a8a33fc121ecb974310822bc92843adc56eb4b8403b003b3a53e423ed11fc052c04978fb682e2c35bd0d7286ba46678335819ae0d7706d301b401b2d2a360b7417160a628512050f87b683b34b7a8302a98591b0e862e03348367c322d2c9496504b2c03af12c9896784b72079fcb2e864bb2d7114de11a8467da33f919fe8ccf066b033680d900d9e06bd01b580c8c864565af22c580c32920b0c310f2f07cfca8da5ab83cbc1f3e4b0b423a4af1864ba2c580eb24acf658d8890966d08d4e46a7a1aa10d528ccf03348335819ae0da6034801b300d7206ca036888925171e8b8e430ca14d40a192c7263444b384797a17d879fce93d1aee8d7a4667833581ade0cfe036a046a07284e2061f7c8b16961b0f3603ea01f71959e1fa20800840a96410b475ed104004204010241d2ecacf0eab0400440b03ba9959e1dfa0cb0e80e192ea720139b23e7d66d08d4e43542333c19ac0da6035c81b280ca4b552171d0fb625610fbea57ea1d241dcc07c603ea03ed91f3e8f0e42d282c5866d0850e06a72ae1835441d6495ee8b161f7032b3c0b4c1e3a0fb80e9703e483ba80f10b9426db707886571229bc23508cfb467f233fd199e0cd6066d01b201b3c0d7a036b02d1e546d2b490b44398e1ca14ad4866fa19c10ce28ccf066b0335c1aee0da6036501b46546cf43d7e61029a168e398e1ca1374a858b3f2b8298af0903264142551bc6be954388de6486999799ca101d85168d2b0a0b4440bf5f70217c417cc1e4846bba1af11af48ccf0334833580cf40d6b06b781ad01b360cfe036a3f0a82b1108610b10058902c503ab894f8893a049f029bc23508b8709a8833ed19fc8cff46678335819b406c806cf035e80dac4a8d03b123b191d9e875845fd8c7ec8c63247a08008c1a0a192cded0842225a0b908c975937a41300c8cca820329218b80cbc05d142ed0c2e82e42325d187e065602e8a2f38617525190be20bfb05fb0426d6320072647272393d0e528dba036f036fc1b8c06ee06fd038181c4e0dce0382838780e34073006f301c040e6c06e203b123b191d9e8b47252b214280a1c050c075da1d6193ae3aea93880eba650981650937884014298b28c119760c5e031e01915919a0d9e43682333c19ac0694034c835dc0db406ca04eb1272c1d76c9db44d3013449462075c60f98296c12fe0997428322719109ce5f614aee4e60b908c97432931d891b4c8da7436a21728199e0669066b124e51a3e0d3f036401b1886a2863205dd017681d768c2e64eda1839942a8a3f0a1837d1829ca13784d7414c5192e864c464d019540ca8c9d4075da297893ae075864eda2698180e052024ff81d7183e6061004bf9ed3847da1721192ec3c7461f832b8848249e20322a18c00ba28d7746bd2333c19ac0d1f069f835bc0d900cfe029ca1715185c8a56059b81378121e88ee448d84d882e4236790da08ccf066b035dc0d94e3022c260eb74200afd18298c6be8580eb1658aa906322466819151b3c8ccf034a01a6413ac49bc42002233c84669e204faa027fd107f091a192ec9bb64bf307cd2c268c9a031010f1c3e761d6211f6847e464ba193192fc8c9a032a828f80c4006544323236791b3e86d04667819a419ac0cfb034a036980d0c069806d781a840d72053964c6214a00a52075c4487a49740c20091a1a7581715196c848c42dc01800184c044e03190c681161e89f602aac62e82e423aed13ae10c344a78265d12fe075c452b0c77924ba0bb7196d0a9f05a7a3cf847da325d92ca86321f8e819151b3c8ccf033a033ec1a0c0d670362836980db4065242dd014a80a72b0610663214781834090f4234c09a8200223ed3e76075864a2b1e340b740c5e188ea36791b3e86d04667819a419ac069403580359c0d3006b91c202275c163405c542488aa7d115e0b3b4278220f808291f86888924d2192e8652649447628200236990da8ab7546678335812b4067a033513b986cb836780c8a864442fa062583b123b198a3c461e243d83aed91d40eba649330889923e0b4e0eb106d44310c8dda47590889919a491f03ac2233c8f08788216af02ce08028b5a150e0e6dd921a8aba055d91a340adc8e274717236e81b8c06dc037d037fc6f241046080285c9456da389d0e2887164717236e80dbc06e106e301c980e6806f906ef839981bfe10dd023e232590c94c8f442e90178453ab23960802853142e4a175517bc04ce44cda13a8083825ba0c65088a8fcd239a0d28069904eb09fea4678ecfa346815b11c4e8e2e46dd037180df40dff23010cd686a348d246678367864de86bc46bda19a419ae069a069748d0834a01a6413ac13fa168e063291910cfa6120a33680be806d20c8b0531454f922951574056c4713a1c511c5c8dba036f037180db80e0f039301cd01c2e0dff04ed0702c63f2875c453d8584d89b048ab04f7a1158117c1e200eb10c974326230f80c580644630f865482e4b22750968397d42eaa2aec0e4c91660ad9053142e4b0e28133c8a7b2443122291576056c4713a1c511b7406de070781c981c2e09da02eaa31684f74100523008411585c0df68200a206808c21180437d237d91b7406de070b01c2013b413da0b9284fa23f2b2098906e84c223468e5f48fcc0ecf6432237e91bfec2a046dd037180e4c0e2e02eaa15b10ab80461062d42978298ac5c90a820542053b029ec09d4040142e4a2d1c90a48dba036e01c98082285d542308316a196c10050b928e160713839bc0adc8b5703ac321080baac2f54394a18b01b8c04f943712b3a8200a19310bac0c5a23b130cb556720cbb0230819516e0a10460b92c82d02e4a266d1bf48dba0393017550aa00c5a865304b41cbea17551576072646dd0389c8e0c100508fc853142e4a2df80ba40aba04c302a7c0ad88e27438a238b91b7406de06e301b700dcc06f1038701c640e48072c217e237ac1bfe42380292013391336854102a1029d812ce041163fb211c4109c08df02df01231161e8b0e45b702f6c0a08c522027a47e7823f2172516fc042a42832281d11340c7705ed827a809e8048c42df0161916dc458568d70c7a84450eba633b81d618fb7088a0800840c46672333c19be067a3c4305c9463d02d388e0c478d23e321748130c478f0298b1f1c8cc28dba070781c3809d80a07453b01339153f0a828f8610060802c78f23e0a20680aa31de20b92c7b942a811a350baa84c20393236ea330c14c5854047ad455d813080ad884ce4713a29d81b740e0f0387464b8200a14c50b928411436e236ed1b7c86e04371236e80dbc0dbf0370837181c4e0e1e039801cd80e14072902b6213b00baa855c02eb11c380a0a853a053b014f2352423188f0823ba0cf48cfa4667833681aee0da60369041308ef2c452115e14301c020e101700437d1466b0333c0da0435146d30ec38322c17258e848dba06f5037e81c4e17db02b621d710ab80aba23a911d840baa85d604b5026792c268a3b23b1231780b74e2968d24325e192e8e4e439421b780dc20e1e039801c2809d805056387218f10c420cbb090843518200a11f90a62864c429d029d814bc052e18c082679631c0654424621070106e0b6b124d0531470781c380e4c0e5f039a013b08e46473644c30133914ec281e0a6285c94326217550bac096a04cf229d80a0ac70e42ae031d80ad88654438a218180dbc0e56062b05e28298a17250c988dfb46ffa1b781b8c07380717015b10ab80aba02eaa17588e1c0505429d014f014bc0654462b2b39864ba316c0c788cbb0329281cd1b4c85f289b5053142e4a325d150c0a77029f015048d16896f04c3025fc0984318e03ae31a348d48c6d146dd0375c1c1e070e03930397c09d805d542eb025a82362099e46fda37fd0dbc0dc6072b038b80ad8855502ae11a980a0a8c5b031e318b919760c3e0329281cd0bc48da642f902ffc199e06c8185d040142e4a325d0c98861106fd0389c1c5e0e5e04cf215b1129e10cf04b5020dc0ab80eb742eaa28ec1c9c8728436f01b840dd80e1e039801c2809d846a60282a18f119760ca60329218201b4cab7542be2333c115e05b206b7850c02e2c11f9093211ca080285c9464ba19318540041144cf21b71219e0dba037c039bc12dc85d602f08ace40ca88cbb0329281cd1b4c85f2031844da8200b15042e4c11f9099c8dfa46ffa36e81b8c0dd7070781c3837988e2e02760281d09320a9f0200b0a810adc881a02d004728298b19cd0a82318135f539a9423f214c58cd88a7602970c6048225196d15740986054f815b11c4e8dba036e0383c0e1c46418c970531437c037e8099c899b4275096e8200a17258c4c464a42a881540082285d542610236c1c9c8728436f01b841c3c070a02760a07a320918e50e1c8e1e46dd01b780ddc0e2703791f3b8200a11f908f2046c046d815b90822b5231c4f463646dd01bb88df410051c1e04ec0503a130889842d6a05e436795746367e0b90864446cf2333c1aee0d7f082602f5c2e8c17250db886e246dd037181c4e07298be10cbb6a970a66229181d618c260eba42860283c1d9e8ebb45ad0a87205e5183c1d76850a18ab0ecf8298a17256c080ecf62c205f6c62e4c57703ae215040a840a76053d9177d0db88dbb46df21b891b7406de06df837180ddc0dea0713839bc1c3c0e5a039b01ca48bda05d542a802d5c2b74193115740986211c015b115b6899b432a215448bc2047a6290b73b823c813d0503c10058b668dba0377038581c4e45c7455d026180ad88adb44cda1544082288db023d213d0140e8e1e470fa1b780dc206f206e7b16582e4b17088aa8047a4875394a8200a17251176045c0208adcec157604c202b62266d0aa004f402eaa281d5f3a393a080285c9437301bc40e1c0719039201c980e5845a202eaa1758096811b104cdb14f10984612a0802847e42e4a2df80ba40aba04c3108e085f8899b44b38104511b60a0742152141909e8089a063b82f6c08f4848c42df0377916dc0586436f0e9451bd60578124d0dfa46fda37f96ac48dba036f01b840db806e6037881b901bbe1afa87ff04014298a172516fc17db18b92150414ec454604cda259c096809eb04f5016508a948aba22ab211b011b6041146dda1b780dd40e1e038d01c941cb4089e2291308e017b605be161f047a4a288a0783932393d0e528dba06df837181b8e06ee06f301b8a1ff4172572fa85d5446db1858200a1725130c04c2229fa15440aa0432e0b92c534062d05d582e4314d440e685d1462f016e8264a1af20be4e6360e4c8e4e4727a1ca51b7406de06df837181b8e06ee0713837381bcc06e218b6015b962ca11ea0a1d088a4f52266e16dc092642bc8cba82e4a193110ac04390de4a10e0086c1351436e236ed1b7c86e04371236e80dbc0dbf0370837180dd00dd6037c037e81c0c07110713838bc0e40072a039881c141c3c0e5a06f301c040e6c070a071f01ca40b4844f1450b814240a1c0eba625a8ebb8298b130914ec41f34b09a265889a289db190483b3d89820ebb626c011e111de91bd046301194849c050661232413018b60ccf06cf311d833d233dd89948ccf066b028fc244ae1021d7484ec2266a28ee265423bd118c0a0755c90c97433d233dd199e0cd606d301a846596194a88d5129a192e88cf0477a19e9199e0694034c8369813ac065242950319c4ff43b3d21ba29f142b5112b40baac238031c327e8326218a409680c8f42f1231b80c0c19520b928a9f211a0c82416360ecf42d2108cc1d76c47644ed912440baa85d6223f30904209884784477a46f408cb093a08fc85314326308e0130c0654426622dac0c58052405932118009e8048c4447014b80af88a07432e444c83262175809680c5a2211a1789752c860627750eba6236a1758848204784477a46f4115e0458868f05c942eaa25b954cc11f90a62864c44d302a7c84683209058d83b3d0b484233075db08bc09d831c22225b08e0130c065442930303c16d6057c42230123108c4052e05932281d196e0499150f05c942eaa433c0bac0c0e2211a30f82f14325d1934065521e7218500cac0c07030001964184c161303b123b191d6ec414442b06f25086c1351436e236ed1b7c86e246dd01b781b7e0dc606fd038180e0a070103949106064120ecf42d210904237a3114423c223bd1b3c84650667c246850b814241d74c22f1d77148e202190ff5880c8dfa46ff236e80dc211f8054f81b701bbe37be090e875884cf2133909620966075d3080c141e3aee62ca316c08f543e903ac30fd11bf48dfe46dd01b840db80ddf3e77099e42672657412cc096f03ae3080c1d768528029ca4ed869fc16908444840042e4219191b3c8ccf066701ac01ace0d7706bf81745178c0630058d02a7c0ad88555055d82f5d0b3c90cf042302679081884128541421e423a10891169c050e213610f0076350d45868c8cd602da017006f948a56869d437d047da1d891d768a9f21d090e90875a0eba451f018800a72c35142948335819fc06d80487a16d065b4276c872e8e274717236e81b8c06dc0393037fd8fcd07cd2c268528301705c8469fa1a85199e0cd606bb81b4086a2b26f461f90d082b622ae8157608cf1cbe90e28133c899b60f9a584d12de05280290392682e4a37e91bf6c2a046dd01b7808c20e0f03930385c13b405d5462d04f8a1a1010050a62864c43b122a7c86be8dfa46ffb0a811b740dc6040d0375c0e080e0f038701cd01c5c04ec032a308d014bc435e4274825fc0c2004e44503a113823945f6c11f68eba43ae228f80c404351466b033f80d4206d8029ca32d914ac538e1af406d008263114847da4975121e8ccf067f2df4519ac50de08ca40f669e634eb588a260986d7410050a628762454f90c8d134c4304425a031688652317244cda29ec0984432d4230810450db88dba0713908d218d413e5852e8e174910423486ffb0a811b8c04610717108d214bc584c1d6eb1724258837ed854086de023081114824c1001134c052021822175809680c5a216730904852e85b4022b011e111dc883e0232840f524ba8826020a0333c1a3e13660a62c2fc46dd037e862e48541053b029ee17ac17250c988726039601cd00baac2380ca90401423f217250c98861106e3838581c4e0e2f072f09a9d0ad88608055d02aec0baab97d07272393d0e5286de06df837180dec0de6039b01b880ca884114230820e909f2b98002220163809188af645bd8161024e410010802853143262175809680c5a212090a5d08ac04600230811e111dcaf97041f0231808ca393342dc10a8062e4899b42a08150814f604c20208ac0e50db88dbb46df236e80dbc0dbf070b0389c0dec073a039b027b90ad8849c432a214080b0a199208028dfa46ffa36e81b8c06dc071701045157615b20802c28346fd237ed1bfe8dba036f037180db80e3a037201c841cac0e2e058d82c990bc4856c42bd02aed439410050a62b17244cda29ec098404f9470b238691c368dba0370837180db80e3a03728395c0e440411458d820e90bc4857a164d05c842e4a193110ac1bc946dda36f90dc48ec6436f036fc1b8c0e5a039b01ca40ca8c233075db08e00baa85d62120811e1237a08ef423290919199e0d9e211d2100111f68d7a435f2335819b40cfe033642428200223ed199c0cfb1c4f040c82e4219e919f48ccf066d035dc0da405d14318326f855d03078130c063a0be10b4f55fb2a3d446784131502c23be0a6285c94b0983add7e5204b1052301348099889b644c325eca11130240de4c1d891d9e91f845ab403189a89086d16ae1d620ec4875860598ec69faf0fea48254857120f82168883e907e20802c20a0caea104584028aa6055d0ada82e4a1300113604ce4b26b080517b656c609840986276705c946fd237f91b7406e10393039980baa862859e905a40eb114c74caea154a087410e60f8c14c509d21d72168edb7a82668eae20c7907650b908c97464d02d98180c142405c7aacc073540d6f435c2333c0cd20d5606bb835680ae005d142ec0aea8200210050a628c9743262cda91ade86ba46678335c199c06b006b3835dc1b4c0d96058d041300ca4c0bf065d8f5dc832c41a203c723c1964124031027486f24835a040c420901045098004ce46fd237f91b7406e1039a039980ca88c4e59e90401441d81045154c3a4742aa82ce90b38846a062d85f703c2410e46f280f6b607a902b408f888fa44630117811740b3b5b9d95989a5d23069964c41310be805f206bd24079ccd4100170d48d6f435c21ae582be8ccf03348335808040cfb0352835580d600d6706bb836980db4068106ad033dc1634417345b303018301c8570457d337c8200223ed0b908c975ebb904e50ca484650487a2d9c10fe08ae0249214d40a64047854dd810540ba28bae15df0400464ba35bd0d7086ba4667819a419ae0cce03580359c1aee0da60673035681b5e0d96020622c68828806525ebb8233816749f3a4210019799b0c172116cc0c061598017450bb00baf0a13a2bbd69d60521088505c853a802ce90ba28ab745d71a0ba0970e911817eb98e45ab8768a0948db110efc8b5674890eae8251050e73dd40be1b6d9037915f4351f2070216886e0c40d70b09904200f128782602182a7c15b49aeb1f99b044d1bf4a9ea821d05c944cf2133912cc0bdf296d0dfa46ff236e80dc20726073326329bca102c881ea3a1d1805b040015b48a9f6ebb05c9607ca36e80ddc0dfa1b8ca2f7c26741b700e4c36d8481412168200a14c50b9285410d7d21bc50de48de658c08dbb91b7406de06df837e81bec0dbe07278702c099c842905ef84c59e87ad381baa5034d26a240d75a55ae94919beafa40ce1053143ac2dcf51234e8627a1e85a22067210e4168f02920a62878242751031d3792b20905a3878ea021c06d8713a38b91b740dc6036e01c981bfe702e7462c50681288439814b05315ab107cb45e9e047c486e8236c81608a767e2f26a74713a94f1a90cc604099c8986630906ee46efa36e80dc206dc0393037f8e05c1651d1ad023204dc14c56f2807e447afa1f8909d4148e1353a6be9a90c2d5db6f4325d0c1c8661032f012614e0c225e81069bc960473023c64123b3e169d01fa6412078e4826235dd1af48ccf066b035bc19fc06d405a3b881a0382168880fa31415c4d104c8287407a85ab0def81d9e904c42fa017c826fa8d7a54e0ac76419ac3481467f3412a035a1d610b489d0e0f12a6a70f15403e429a814c80eb0c04a2026a23ed0ec48ecf454f900c4748e8555092c3015d11fc0a3f028f0af582c26ca3211f685a402dc8debd199e0cfb03580359c121e8b1a6f510762476330074767c325d0be805f205a704df563b2065a690d0e274717236e81b8c06dc6db540324826235dd1af48ccf066b035bc19fc07585a5fa1438169cd04a80543b3e1c4e871646dd01b840e680e66086eb8568298b00090a82075842d20de640ec4bfab029caff147f8ec017076329a9d1c4e871646dd01b841cccdeaa0b9085b9092c235bd0d70abd60667819a41d76869406ab01ab80d30315404eb82b7c1d74a74f0457858790bb213c20a62bffd427481d610b48d1ea192e875843b12169064120a9f1bcc8feac0a728a4f1fe28ff1d12343fdc13538e91d1d8c855502dc8496157ac0d6f4667835580d5c06b006b38366815be0b1a02ce29d3c197e18d20a628e27438a21c550e2c8e2e46dd01b781b7e06e106e301c980e6807100389039981bfe36d8086e8b3d171402a1e11f6bfbc121f08fb4497814b0092c2ade424a035bd199e37d76fe30cfb433f2333c0cd20d6b06b781b18171e8b8e492c0b41016d4b1e31598030bd0caa34db0c1d0a170284b28c847da24e81276049e049f014d014de13511fcba3ab8121e8cfe466b035e8209807585b6f22d69881c3ab811f6890f5ccc04f2119f6867e467f233fd234a06090667819a419ac0cda0b0981b201b3c069a06bd01b580c32926618568e96c0eb0b50a13a903b3d6f36353a076323add0eb88762423e22c5c32ba88c606fd21bf91bfeb56206dd036fc1b8c0ebb46eb81c100e6807390389038b821ba3547056da2aec473c17c417f6109b58c801c991c9e8dba06df81bb81c4e0de61f900fccd7e9e893e0eb13f4d5d1907689b6d8fd210b4427361ba4368e85a3bf418fd908fb825882918132e897f026135b59ad909cd86d1c878a43c4a48d8162e0a9f05c7a2b5d73f4855c0667836994d9c1e390efc093e6db7123606d322e3d199ee7ea1174b0660b4afc8664126f260a62897f052d813310962397d42688307c4e3c17d9f7046be816ae16b358330d3f4350a333c19ac0d770368326f858b8fc411574063804c302b6d22cc6f320802914218c2210450de2855122cf08fb5f82224ec093c0e760757090f85c7ae1a41cec08fb5f7f223fdc40c100111f68531464ba2da91934388142280114408a408a7073d03b580ee20ee703bc01de80ef8076c43bf214547dccb79442d62a9c83b42eb850a120476431a02b1c2cf4f96914dc0a6f0533014d41cecfb5a192e8b6a432927e386b5c3ab811f68c975f388fb1916bc0b5f08242c79d1ade86ba46678335c1ace0d96188986189f49a1d780b908c975f34a46942492120105c7a2e396e9a3ead030ca18614d340658033009a3d179e3d040329215991b4c8ccf06a3ac1b847da17210d9086c943652333c0cd20cd6033a034680d240d7719a901a400d4806a802e8ab06c7aa4856645eb0e955179e04d04271224b9bc5cfa340ebc3d0f5a9c02e3d4dbc2e3a11f68c975389214640902064e1f3981861205c05c85f3ea333c1a9c056845e78c56c2e8c17211aee05d145e7815a11a9ebdc7033482e3d0d6c2daa0d90b1950d953e684301018651b2c8cd7035d041200ebc9d0e6f1af43e7cba86c846cb2333c19ae06ba082402e3d171c875e19a93d0f8a0e83b1c0ebcf43e78440ec703af017217a7684e5027302738139e053805338f8250b940ebe075b214c50c98be11423a0f61c0eb40eaf073b81d800ec80e760767a1d941d9c0eae075baf8807c5a07625ee525f657b6e86dc46df232980a4c0dba06df839bc0e6cdb52080099a942ab016e47b20be0e46b7a1530199e10bf46ab01ab8083c4186152c060109fb2f8387c343e0a171f0d6f435c2504d199e066905b3835581ab4057015d50eae073b0e1f83ac466a50aac06b94863056685b3141c864baf62919340655075f0100111f685c8473b0f78d16cc13da460302e3d1ade86b8435caf71d199e0669066b033380d600d77067301aa00ba28aae060b02f380acc917b454b8110911fe0b1a0206220f9e874f77110ac3d901edf83ad91d5e0e777b6f3dd61eeb83ad91cee0eaf7ba538767b7f0450073d01db17b9207585ec381d800ec80ecf43ad01d941d9c05ac6af73dbf4757387682e4235bd0d728ccf066b035dc0d5010260ba304741ec72eb85505c867c45570335c0d5215a20a6285c9432621d800ec80ecf43ad01d941d9c0762475ba1d7157b80758476327ba46ad404340beca1b711b768dbe4371236e80dbc0dbf06e301c440e54073a039b01ca421ba06544cbc814c0150eb91e0867a6898cd4a155990d4e1744d708b8e556f26bf9eb8a39d81d5cf61a543c14c60b908c975ebb82e3953820d6f42e8a333c155c06b006b383698163406524633059c864ba50c10b740b6703292c9285c7cf5387ad486c846cb2333c19ae06ba7a2905c8464baf57040e68652530b036990c2c8ccf05e78351c1a9c0566560d85689eaba333c1ade0d861d720b8e82e4235dc0db405d143053c88820021031153c05580acd0c975e9c0f5100c2c8605530b2361d197c0669035c0b8e864ba1b211b2c8ccf066b836980d740652465f0b8e9e7ca39d81d5cf4da0b90bbb6192f3d231e96a1b211b2c93fd46678335c4d5c26cd22d105c8430ca18614d340bce1e87a48040c040c071b820b8e82e42325d127611a849e4233f919fe865e05e70335819b4143f06bd01b58244e18660b908c9746bb836980db4f42a6db6da3a0b908d6706bb842542cf417450ca4860a02dd02e390a68331a0b908c9746a721aa1199e0cd606bb836980d9405d1583d8652864baf32119340eae02002325d799e893b049f039d82350a72009e4250fc19f6867e467f233fd0c328ccf03348335819b4065803000351c1a9c0d6f033c01ad00d8c066a0359035e80dac3b5742e222c680804355148412b08446b4f3356a7046a61cec36db13570da3924022e3e11f68c975e43a1b210d928d964667819a419ae0cfb06b3835dc1b4c06da06ad01ad80d7406525e530f2b0795e0b8e45c7a2da909009b36093c0b6a02dd05c4847da325d11fe0b6a02e22f2745c7c100111f6bc8e1e4e21148114e3893459da325d0cc0f226791a8400447da172110ec087a0c05215d9152c05d143050e24d0a6805c1198d3549791511a809fea9b345c74e24d0a6805ba198d0400447da325d0c328618473b0f161093c3c6a5ccc2507408a408a71e38a1af11af48669066b01ad00da8065243300b3b82e42d5250ba28da745e7819a40d68167a0b908c974757046a119f6867e4bcf0469468e80ccf03348e85d1ad60d6f03630172816d422b90c1d269a1e27a35dd1af48ccf066b034fc1ade06d447390400447da325d787c06524933046700cc20660030508ebd19ac0d6a1e1fa1148114e2cee6cbeda3a11f68da6436a21b55199e0cd6066b819e81a3e0d4706a7035ac1ade066a068f02e3d16d488ff02488c7ac6d1c860208da8ed5d09a03a554e250654429336d48200223ed0b90bb691de8a21d810f4048502430201809003bfa0322a36791b3e86d04368a333c0cd20cd6066b835dc0d8a0da6035201ad80d7206ca0354818650c30926618568d52476ae85ca03000183916d421a20b890c975df121b210d9286ca4667819a419ac0d7706d301a901ab406a80368019194eb485c8464ba1958195c0c3f057701745153ce9220b908c97430ca18610cbc0bce1dec219580c0011530c8d0c974329281cd1b4c941d03010333d0fdc1721192ebb920322a191977443bc41cf72193830248d3f43502ee603514100111f685c8464ba24ec775a845204538241c77680619430c219580bb4065e05e7207383642333c1aee0da613b7817217288325e0ebc0c9748d42e66027908cfb48d281978199e143f1a848619847da1721192e85ae05af0326c0b888d6f435c21ae9199e0669066b835dc0d980d96737708fb464ba36791b3e86d04368a333c0cd20cd6066b833ec1aee06c506d301a900d4206b9036501aa40c3286185db5aede50b5c0b5e0b89075e0200223ed0b90b54908d42c2b424cc045204538201c76ae85ca13b7860e8c0904121cf74139409cc09ce04e7814e014dc3b0a0763839d80ebc0eae03b0aeccd199e0da61d8aaed4c7670191a0b9085d1454f02f3c2b341721192ebb3d46b7a1ae10d748ccf03348335c1aee06cc06cb0ec3876848656061f8c66830b41721192e86524312a19788504325d171e8b8e4657032f8329436790da08ccf066b01b15d89c1721192e8d4e06b781b201b2e0d9e05c7a2e390c8a8646465f032b80ca486d4466b035e87636862102e8a419c0bd206164f66261682e42eb4c0c4aba4c02ed0507030b41915639a1b420d7206ca05c7a2e39294eebba0b908c974310018859404325d0ac43af846bba35e9199e0cd606b7836780da8104805c7a2e390c8a8646465f032b80ebc194a1d8e3adb46cf21b41199e0cd6035c839d80ebc0eae508905c8464ba32f80ca486581d268325d1934065803070616864ba32680cc0427a080088fb42288114811dc1da23dc611e20c8a8646462d830f81d7c075a07578eb3875b417210b94062e05e70e97dd4b41d901d9c076002e4217251cee3a9203b28eafd10ac2adf58c804d451cec075e74e305c85d2d8eae81d748621213b0401423f214c50eb88eb742588291875488a5b04bf8265d1bf48dfb46dd01b780db8070e070b8141909f28461023031838200a1725565809974caea2f680980109b480901c9908228dba02308385880d4325d0c4a86524fc70d978298a1448143e3a801d448ea190b908f6e5a7087be82e421d1169c21d1a74fa85c845e7017450c4206320f6d05c843b72d38476f423ed0b90ba5f0318017450c4205da03db2185918be3558447f143f875701d711d6e86dc43712c818659e8dba06e302f381bf4072902e8a17580c4205d5475d21304beb4325d195c065609fe86168378a379964260dba06df8c8383d5410010828082609ad12c50801064c439ab4658f24041307df42f3830b417210bb405dc160e061682f4856685fd8ada83b7228edbc84e8d108e83a1c1d1fa3ab9b83411f90a628eae1baaa12240914091a02500ddc46db8e8c2168ea6ce0eb08eae6db7050e743d270862073a255b83211401dac0771077381de00ef4077c03bf2993c775411f90a628eae1baaa1224091404a06f150b4773dd31ea6f4f047e473d012206e0cdd560940ddc60c0aaf33530b2361d0c14dc4a74188bee0a7121d041e9c076c713539ce1cf7214381436074103b601e05731c37486c0708fb42e42325d0ca4b486465f01240190cb78f0c4b0c9743640365c1b3c0619430c2165053668658030101b5140e2419e0b908c975ceb82e3d171ca1a21ceea333c0d900d9e030ca18610c8a8646432b02f380bb4b1a2192e8d7706d301949195c11884e850c9746b7a1ae957260ccf066b835dc1b4c0d96570705c8464ba326c20908f4e46b7a1ae10d7286ba450d8333c0cd20cd6066b835dc0d9806d006cb019190c32861842ed106795ff04008200a23e9247c86ee46efa15441b7406e1036e01c5808228abb15b704200b3d0afa37710b571a90823e9247c8adb4377236e80db807260200a1725154c05520208a2afc2eac2e3d633e2e3a23508cfb467f233fd199e0cd6066d01b201af406d671a5058a4e6d076245a3818c072f68dba06e381bb81bf40e16023d2236c72fa39510298ac5c914f6e52a080290d60b93047e4298a17250db806f103930175521360550025a0e59408f4846c18b6212310dc886e5452381b780dc20dfb070d394a8298a37791bbea7a8436f01b8414f60e1706ff01c5809f2899b42b6230f812de0555064322f5d1b3c8ccf1aff109b4727a1ca51b7e0dc606f301b898b64d7844cdc12a80c04098f4617226ec4d7418c04ee0194a162c1d860b908c1704df013780ba284aa04d7244a84c7c17210b740c1a0663230b918ccc556080088fb42e2a35bd0d708ccf03348333819f6068102062243d10fc124a71a014e6192e84a81c4e8670509a0052a19bb8652860f018d5b0142c58168cd68a104c221e16ece0fa11f6890f445781478720a38f644ab0255c229804c9489321a250d14852a0667819a424ba0ce60340af34864ba48ad10b60cce43352333c19ac06720340034fc0da808870249214e50b68de460994868a468b2345d0cd20cd6066b81a600d42067c159f04f0868b84ca867da33f9199e0cd60344819a82dcc922b605b049570990400464ba1325099488ef433d2333c199c0d0606d3019490a580539424c2670cf83c162871244f221a7e8ccf034a01a65905410010950098f4f63813290818882704130de4109ac89d7425c04d082e8a305c61741001192e84a8051d814e51a7e86a04350a333c0cd20cd6066701a400d3006cc068b013293d8e040c44138209813ce84d9432b018086234306814ae0539466325bd469fc18a8189c293a115c243e0a5004b8232505a4710d0d7746bd2333c19ac0d6f067f01b51c40ce18c64bcd52430cc10011aee86be4667833680cf406890336046f408f0a06e09951182450d0c9f10d7c9145245708fb464baa9dd4e0ce1d84d70b2cd02328a0c5171c8ccf059b3157847daaff5199c866a59bb2333c19ac0d6f067f01b5055bc2b18121f2ade278b0be605f504f504d1e207349f8b6059a9c09a69171c8b8f4364216e8a10c35bd0d728ccf066b033381aee06a8691137a9192d08fb5c21a295c14ac090f467f2b0e919ac066a245708fb5c21a1250121e8cfe58fba335811d4066a588d37af58cc8df281adc06b963f904005c130e0c5199e06a503580359c163437a8455badf150844052c6fe308fb46b5835bc6f5e85c5429602958092c0b6a5bf401839bf6c10010b908c9742e7017286fae8ccf0339019d80cf40685068f834bc1ad60d6f1bd7a23bd11dc85c54299029580a52082705b5232b80cb00886045b2dfb56fbc8bce05e7819a40d68d56e17dc104c4200235dd0d788d7b4667819a419ae0cdf033d01ad01acc08ef447722c68104e0b3a42100431868301ac01ace0d9a3b870c9746b781b200b8a8658185d06c646c72363d0cd20cd6066b81ac41ad406ce03421dc383340346c0d2a122b02680275c09b0c6820b9086b006b382c686f5085e916770c9746b5835bc1b3c05c5588a232b85b54325d0d4206b9029ca19682e2c10016f5e8ccf068301a94156e842227ad050e1d9f0400433b019e81a7e0d9e0477a23b90a728827045b228f813be207342fa0646864ba34fc1ad60d6f551b19f6192f2cf4462734ea85bb379a9b7ea7d4d157c055e03772377d36880dba037081be81bfc04c5099d05aa6a5b046516750d3f46a32333c19b40d76508905ac150e2653820e118082950652825404f0830102ee826cc2d184e869a6a68fc10020a62875a03b001d850eca0ece075baddf1141c0514028b03ad91d9ea6856ebf08ba047d21bb91bbc8dba036f01c981bd625eb16f48dd7c767c23ed234a090f5b6301d686eb8076003b0a1d941d9c08ba047d21bb91b74072612f583b3d6ebc36dc0ec505716e95374a0fc505314507028980a200ebb475d228ecc8ec1d69b9fc18650c040619430c2301c0c180c1640e7374b11f7046c140f370e286b0b471af1a9d0c24023463430ca1861508886d443010301d392c39dc1d5e07641b9c8761846d811b181cc1d800a628765075f03b386e580ecf428b0bd6808fcb4fd5070a42a8818c14c5168e27431b8d89cd869f0b5e35a8c01428236a0eb6475da1d7112fe356202748b064267428386db8d3e20802847c490b210a01b768561436f0e26885a0618822f02a984bd4164a0b908b8f5a70016d00c3286184b7a01808850cdbfdaaa4bd886df41721192e85d15039ab1706bbc215861dc9fc26ddc1afa0fa587d4d0ddc8dde46efa36e80dbc06e1036e01be41bfc07161b6c36e48378a3799291c0dba06df81be01bf40e2706df0393c133c84ce456d2b08c0aa40aa612dd0ecf550e34fd85a3a73682d236c48393037fc080285c942672af644cf419310ca88c4e5f310cce4335219b1199e0cd6066d01b200da806be030cad52430c434fd23fe1a8a6d82b5381390336a9aa50da65240211a505c7a2e390b6405b809248da680eca366c426303abc0eb40e77064ba1d8557b80ebe0767a2fec0b7433fe1a280194966c486d44667833580cf40d2f03640365c4d988696030ca18086744d21a57fa9c4a1d6e875a075781d801cee05315b46a13a81d6c87591b358d80c3ac417216c1a07591b25a17280eb0b54a1b422d47c92c4d97c6cd8a743030c218650c00367b46b7a333d3a6c325d171e8b8e42d90d2190cc02b1846d3a1b510cd20cd60363019a80c1cb36469590eb65a6f2286869ea8ccf066b034fc1ade06c8036a02e3d0c30b4c447390c9753892aff5199c86684335219b166ec8ccf03348335819b40d6f036401b180da806be05c721865615a85ce6c88364646678333869121d621ade06c86c8504c6075f36419b200b8f9b1e360b864ba18650c3086586c1505c846b7a1ae50d74a3135a8f8333c19ac0cd7032a833381aee0da60354036580ba2861853a102f18179e0c1703b281d900eb0b61415ee0d8541d9c07624767a1d851d8c875c458b89ba817f611f84a63a25995844aff42b442158629426a6076703b3d0ec2aa8a55bf047403acb603918a0b8f930b2325d1934066011898b8e82dd0b8e85ad2d739afcb5e3823f214c50c98853a0292814980918865445bd8664987aad7d80b583b3e0b908c9753a1818650c30b13905c7a2e395088a17d433002dd8199e0bb602ed085841b3c0c8642cd05668757839ddaf04140427b43af80ec8076003ad0d6446bae885618770d45d3f8414c56b5685140b0983b380a628765075ba1d891d74b5790523012c4117c0ecf5a7c214281d76b56204cba25fc098435bd047d223dd0a02c00a080286ee46ef236e80dbc06dc03800381c082284d2022284da864bad47c69c0145945c7a18650cb05bd21d9c0eb65a8c0d6506b440765075d21d8559383b3e192eb20f4667219a966ec8ccf066b035bc0d9006d405c7aac600c328658690d0531428b028987bdc14c56ad035871ac0228380a2c356747afa1f891fac9a1610ac30ee075b25f650eca0ece15450ecf9abf22859a81c3b381d6c87650b0983b3d0802847e4cd40d4e86ad426534f7b811f111f49979422f0393d08228dbf046b997d8d7d27ba475bc1431a7c414c5141c0516028a0d3e03d4c37e91bfc8dba037081b700de20ddf5ad308fb44978125059f41b211b2c8ccf066ba6a9842b0c3b956d4198030c417210c32861849330c2b44ed4183a463e367a0a1cd3e20b90a684192f047e4298a193114be0936049b82a1d09c8852604b7819510a008c5b0cc906ee58f6ac3482e42325d1ade86ba46678335c1aee0da606cb018654d0818623e961979161a011f111f48401423f2236808dc13863e790dba045b9bcd838b248eda7dc35bd0d748ccf066b835dc1b4c0d9624cd0a1b69f10b464e2505f155450a6f08d4233ed19fc8cff46678335819b406c806bd01b59a8442d1c6a0e325e6a0a3ada43f686560c8d118208ce01d891d9c264e1d6f05c8426528d808eec3b380eca995251f223ea19fca071230530f4589aa9ab89bdc19a81af4d372192e8d9e46cfa333c0cd20da606d7819490a40a1fe0c505362080285c942b722b6d154c0552055d02aec865c18848684365922da5172199c0d7708c134879a620d3181d9c075a075f01d800ec80ecf55ee01d891d8ca6ea058b847dd4e362ade1418a536156600ccf02eb347d860d85170617c286864f8a6ae4915a45188c142d380be405f405c7216e9039c1721192e8d6f435d2333c19ae0d7706d309af51b2c065242f30306855c2174669541d860b44c52a0b4805c8464ba2e390b7005ba032923699199e0d2f069f81b200c30861948d8a1768176e3489426301d941cee0ebe047da3abc0eb42bdc0a182d1400922091e029ca279c0a50d202690e3ada57fac5722456c3b669020b6a45c721ad90cd21ae242e448960eb433491d6d041e112d06c00364017e030cc1d9868d8161343ae23afc4e8646d6192e8cfb467fa333c19b406c8036b0cde832943afda31419311c4e871446dd01b780e680738065d065482ca29b395410d13919f68cfe4667833581ade0d7a05c7a4130192e961343ae21d8568a033eb429001961a0bc285c0a12d0ea192eb41c4533014d40a1c0a1702848d0d82c26875c43b0ad0e91ade8ccf06d301b680ca48c1a02dd0a6ed9c442e3d171c85b202dc3349832a8584d0eb887614767a301c67fc86b8435d219a419ae0daf06cb030bd56600c1b0b0f23b194dd405d60a13aaa2829b00b66156f89a9c3b14584d0eb8b3d046038148067f434121a062cff922dcacc226fa904c46bbaa705199e0d3f66ff161e59ff21ae10d748d7643348335c19b4069006cb0351853728c2f426f0539847da2e3d171c85b422d70cfb467f2333c19ac0d1f069f835bc0d900d7a029caac50185eab30026f0a6e4b0f41721192eb3d0467da19f919fc8cff4667819a419ac0cda069f835bc0d900d2606bd01b5856281e4803292306814ae0c2f59c4214e509a805e666f708fb42e42325d672c065246d32369d0da88ccf0334833580cf40d1f0697835bc0d900d970693019a80d2c0d7a05c7a2e3961deab1415fe816c80b70076159d58ce212c3c861202ec850c10920049109b308fb42e4217280bcc0c1719d10243d125c092f09c50400447da2478092208ee462302338119e040c44eb8cd25082813c60b908c1a052b8cd85670a338a19c4217900b740b8e466325bd46b7c7921228caff62c3c860213a18c2f847da41310be405f418ec8c66d4e0c23ed192e85b44cc305713c510a57137f04e6060d0618862f064584e72759864ba33390cd48ccf066b035bc0d9006d405c7a2e390c2c865857af0b8f53410b8e8200217210a8a05460acd0ecf45fd8761935726cd9969a283814dc0a66050d01438142e0509198f02e3d171c85b202dc0cd450be2cc7e16cc4f6e0eca0eb643ad039dc1d7c0eaf1991a15880a628760076701d901d9e8ebb475d2ccdc55bc05ba137504d2462a8862a03b121508192c8a9f553105315602016a00c722c0654f8856c456f0054214f5a1cc50e648dba036f039180e42062a15b7ab4a808c02c9e1d7e076143ac8aa0938949c6c30c417211ade86b9435d2333c19ac0cd7068d035dc1b4c06da035401b081b2c06184617a17c4175c330945cd8c9002fc41d640b90aa8202e8a2f180bcc076142e4a325d0eb40eaf03b001d941d9c0eb6473b83af80ec80ecf475d2cb5065ca865249a80ab7d180e0762436e21b8953e28eb746dd037180ad4072a0394ab31864ba3b3d1d768eba596a0194926a00c0703b12584c133e0eb758b92c5dc5670875c42a814c782dd29bb99030c9ac64f40761475f81d6596541194119cca2a14ae14e664f8cb220c0830be08008c9742ca0a8dc4d70846504670ca28171e8b8e5422216c80b740b37066784d240cf40d6b023c2c3bd24c00456067f22da95a080cd6065701859185e866a0322017c409ca040c422c03af80ec80eaf0200a14c56528881b020701d440ea8074243ab23a695f22051505ab02a7d678c1d680ec0076507670af701d9e8eb6537503ae962a83aee080088fb46b7a1ae5199e0cd60667033ec19ee11c4081905d143170652832a2313c647cc9b964f0a7061b3c9e7e643309cf1937248141aee8d7a4667833580cf40cfe61df104c0c8b04c604e784609876c1001649a8cfb467f2333c19ac067a06a3835381ade2c3e0335011e111deb24005c7a2e3964a82a8202b4a15a1083008470819040042e4210100b983249056724f0c54f4c8806480075964911f8e1adf0b364d7105c8591e0aa08171c856942b421859176cc8b6080085c842a28151856741721192eaa8202b4a15a10c30861644e702ed8645a0b8f5877a2b9c0cb0231119ed040046b7a1ae10d728ccf033483358199c06a4067b811e157f80418153d06a84354a335819ae06b9033e31fd88db06b9836821b4919ac0cda035c833e98fec3799291c8dbf0727909b9136320886fd036f81c9e109b381709d613f70b56347b0b1605f7b0ee836421b291b2c8ccf066b0335c19f60cf7035d0c3bc5c742da82e2c2d69500c209c45b413395846267a19f68cfe4667833580cf4066a09158478861721b2163321b2a1b74072632f32bfd24c104014d808c72c894417210fa8104848ba05d1864ba32680cc42bf8244b0cbf0b390c97492e819490c40287f634105c8464ba17451aee8d7a4667833581ade06d405c7a16d0573a194a19ac06b9508908de06efa1b841bfc04ce44cf21308130c318a08230400447da3ab81cec076603ac83ad91d8e0eba475f83b3d2098850c02fb035dd1af486be49a92333c19ac0cda033d033f80cd8093e05a7023bd08f08458045781031118e243e1f6c85f61f3f1ee1080108fb45b302d9c40e68b7a121f0bce0ba30ccf066b033382456b11a199e0cd60667035dc0d50c572213690c93793040142e4a1cd126c01cda080285c944b5010700baa90b208f5114262e70411446f848c8200a17250de28de646dd036fc1bf40dbe07278adec4cf417211aee10e9085805d18f96ac0782e4a2679099c91f2425a026188654100508fc846c046d812310822844423eb0401423f222ec08f2045c0208a12310984089a5fd126e808010d77484a2333c155e0d4e0ad10b5a546106020ba32d680de4847c956ee0dfa4ad8a36e818dc063817fa2cf498890c4c04e862712030cac500628427021f7d0b561d9f27080f1d2736189c82e395a0885ba05bb0ae083ac435bd62048ccf06bba742864bac3d119342742518413fd847da325d16bc0b5f082423c591ade86b9435d2333c19ac0cd706b3835dc0d5006d006cb01861623818660a1c19160b90a6e903ee2c44c0ba285da05ab01fa10a1c191a4dcc17226208904846b7a1ae50d748ccf066b0335c1aee06a806cb0186116ae26e90fb9271261eb0b571f7d05c8464ba35bd0d72920106678335846268da60368017680ca48c5e190d0b570ec30c975365248d843f6ab93463f2a4011f704c6047da325d5bf885a21869a2438145c074803b901e500f2a0f8e07cb01f301f36064e064f8b7695a908a0e050d828581f3c8f6e564e02d183e4c14c50eb230c045ad83a7c0ef20f3707cb81f580fca0fce08242b48d5bd09205428b028581eecac9c463d2ffd03b201d6861548a0e050d82868142cc2de0dbc36ee0eb08ebe073b83abc0ec00ecf476703ae90eca2c9c46cd05c849148c97830005d18200223ed0b90920518150c028121eb019583d0c2406126b04402e3224bc3f408cd60335034580d500d7a02652132546d67ec656948b7a183c05c682e42325d0ae217f3184487e351934c0d2080085c842e508d95199e0cce06ab015c060d88b7f18220ad290a5830510305061882b101d81836c172116fe304415a5251380a580618430cac078464c8bb709950ebe60bf05c64912ab80d180c0cd61340a3458099484c9420b012f0206418280c5c331a608c85710bf98c0dd16ec236542e32333c608806da15a5214b018cc060a198d05c8436421b293fac8ccf066b018280db40d160663217a8264c3b39821c183030c4c0f864bc39dc0ec48a9f02d2097b43ac432680cb0065a162d0438030cc1005204a11fa0b90a35b0fc6a14b016f41fcc02e8a7fcc232835de099484c944ab825588a64325d5f4c11db42652333c095406c811b2818610c32902e0603b00d8344a3459199e0cd61701a51e875ba325d5f4c11db42652333c095406c811b281861205c235b1039a1984fc842d1c7afc33ed19fe8ccf066d01b200dac0618572086198298a14f835f484f6535406f1847da23f812342f2e45070286c14340a1602842fee82e4a19310e4c073402eaa315c32a41d905fd68ed75f330eaf075f0bf9c3ac42aec215411f90a6285c9432623b3d5f9e85d4061d030ec0c3c075405d302e9c1ef487c45676022f85f048dba037881c380918852e0236050597cf81d801cee2fca07c32f5583b28be0d0a6285c943088bdf5117c2ca5031c818e05f1e2fb346dd01bb81c2c0e5b03988bd8111ec8a7e0503032595f0813e208fc85c9437881c98091885d54236023d91bbc9f2d436f02efc0e4284360d128d164667833581aee0da60365119c97c88be70767c1b7870f418a842b687b95f252f2f0f010c0f5e6f047e4298a19310a5c0a5e3c23062a5f070756431507458298a17250c22053e0d7d21bc54ce88dba070b0396c09f285e017fd0f775eb9061103770396c0e622f6742af053156b98b3b02f4e2f7446dd01cc40c9085425e910401423f214c50db806f103870b01d0918852e02360141942acbd86168c3efa08fc88f6447d211b0204847b21b7e1cda084c10460ddc0e16047b228184f7cbd255eae9afa46f32858933a499793dbcbd460f6c88be165282d183e0c993c2b5283860e6c8e6e46df837181b7c06f45ad30b460f75047e4298a19250c90abf7029e029f821ba848c535c81cd908d80dbf047b214150e1208be09d9064c486e8517832a4221c249417210c0a85d148620d86964707a0847da325d240a2e9b423a0bc6c0b8c849102da02d9c5cf82b4a430c219840c1405394fc821a8144c28de216fe05ba02002100508fc85c8464baad290a42235b45e308d95199e0cce0337019d019f60694034c834ec1b4c11db05a302d1c0b2a05b902cb02cb85d500618430ca18240bd00c1705ff830180cac04c94345234590cd20cd6034081a600d421fa045278296909f409ff44eb28df013ce849244a782558087c040c441d81095111e2ed61767a207c122c0917077d81dd94d0a3b6a0802847e4298a206c10f60e8750a60e868200abb1d0820079603ce03cf80f32a64e0f2104014298a172542a42eb6171a215200a9407d243e823e9d0f6487ac458b813a041c8921e15ef047e4298a19310b620fba47e321f811ece87ae454f82c5c09d020e4490f057c8364a1b291b2c8669066b0335c0d020d1603510132909928c97573f0652864bab95919ac066a033c81a201a2c06b206b5035e8099484c9573b818650d9086c946cb2333c0cd20cd7067d834ec1b4c068103510b9f00b8cae7d464d01485193caf5c64bc23ed16fe049102da02d9d5cfc10010b908bb702e8a17a846ca85e8025d012f012ee0ccf030c210311aac0da608ed81b25082c04190417819a40d020d5a06c38b97516fe8072192e85c64249214840ca4860545bbab9e867581a081a7c06a1036501b500c30861943048b80017fe2e41466781690168e0769078781e000f0c0f17039f2e3482e42325d0d122365026522edc5c6c8c9a0330819803fe68c9a192ea33e0ca5040042e42325d199c066e034a01a641aee12661702817190b700660032928cf90b280b4602d2016540b2c0b2e032c830180cac1fa045e3017a0182e0a4f052d2132509f409ff4345227590cd2237c034c0124913ce843e020b0253c0818883b0212a223d0a5423ed5622325e11f6922544979fa0864ba301c147e12120ca5040042e42b7cd094204a203ca03cd80990aca45b430c9756f20b7a05bd6864e064f83e791436b5225bca8a1b1d9f04464c39104843f42286c902cb18d698c14c55a002ddd4507014585a462dda5a630eaf16eaa16b169dc325d0c9c0c9f03c2a28696a44b74d1f5cb72e0802add042082dcb96e68b6fd0f90b72e0b9285d416e422d6c1f2cb4825b8a8f9b07e72d2096e121e541e6eb4825b788a2e07cbad2096de23e380facb4825a76847416d123a7c0fca104846b7a1ae50d74920546678335819ae0a160284035dc1a2c06a806cb03dd90f84861856b981f710ad2ad970ad12d905a410c974344a3459199e0cd6035c81b28171e8b8e554d861982002172121048bcf02120174517761322080088fb464ba28bc0a32074803e6024180c9c0c9f16a4228580a100f6e43df2b5cc0f92ad75436421b29199e0cd60667035dc0d5011b8084f840c830c2b59830ccb5a023d82a304818a1c991c9e8dba06df81bb81bcc1afa580f06e24d06a9f1845f0b2940f92ad5e4667835384dd291b82129040042e4233bc0d600d6706bb82c684dd28d4f435421aa90cd20cd6066d01a180d6c06b9034602e3d16d4902e0300acb082e4260491a7e86a143512333c19ac0cd706bb87e6c1a2c0d9611b105d196918b4810f0a8a1a0c09234fd0d428ccf066b0333962344814171e8b8e464ba9ab85694ac5c244b040142e4a1548154c05d54208a1580bfa43c5920908a1a240b0c97568ca2868240a0b8f45c729ab962f417214e860618430cab4111ade86b94902a333c19ac050803580359c1aee0da6068b0b2a8597e8b1a02e8a2dd93734325d171e8b8e432c1430847da12040904091a1631a283814340a16028403abc4e262cee0eb10726039a040c4875c2c9d589617ef0e41076407672ce88298a2a1835f493d50c91047e432622df8591c2cc6428d028d8146e07c8065383df91ede862a045f027bd1c2c870c470da36e81b7e0dc60387038e81c8e0722166402c6c4e24059142c921f29153e2dbe0c7208de0a0b076503b0039dc1d7488be165289c483b0c10010b908d6f435c24730199e0669067781ac01ace0d7706d301a1816342caa02e8a410d179c0bcf0201023582cf41721192e85ca03000b24432946b3964d41a251a2c8ccf066b036980d7206ca158c06188d67022f85460903143932393d1b740dbf03770379835f423ea192ea74315c3ac7c8200a11f90b9284a404a701d000f2c0f2743c9218a8117c04f8470b2385d1b7406de037883779624c10010b90a74302dd018610c328b8e460d02edc1ade86b94667833581a1c06b0068b02c6809909f3a4423097e82e429a3c0ba2861848948d77864ba4814171e8b8e42da09b3556948ccf033010538299081b40c30a0be0c33103143932393d1b740dbf03770379835f4047c447d29875070c40c5153e8a7235f4048c423608f68200233dc1a2c04784477a13290992882f3d9108fb433d035bc8fd4b0d4f9cc33ed199e0689026528200264c99d0d7d41bb9218e05c943772377d0de0991a46dd01b841b8c073406ff0399c21ba099e426729aa83254100521f617260800846a059b01031082a159a15fe159a08008415153d0401423f2426d16ae07264727a1ca51b740dbf06e301bb81bcc06e20d7d0123108f888fa446b91309002040182d40a7c5516c2fec0b50a8ba080088ef42cf2aff408402ade21c61002080088ef42b4a211cf3e4461829cc14c50b92864c430881bc50de48de6437a236e80dbc0dbf06e30396c0e620e1e0384839b821ba0648431502ef8189c04ec05ff2195117b40a5e0a090531475b21454767c2598096443e60b74194a080085c8464ba35bd0d7086ba46bb2333c0cd20cd7066d019d00d28069906bb836980db40686034c01b301b5e0d9606a3049995758125d032921484284e053942e8a61250a500c1602f201798180c12fb42252100808cc2b2524ad05c8464ba32680a540b770d05aa6ec175c587a2fe61e62199e0669034a01a6158cc81b51db415c0575c23ed192eab9305c722e3d4d948662024884131230a14e6192e8d6f435ca1ae9199e0cd6066b835dc0da00d960826019150cbc1862199e0cd6035ca24a93a10652864ba2d380a1c143f05c7aac510b6846b2099c89860261135a8b0705318398a9e98733436990da88ccf066b034bc0d2c4ffa0a6285c9431c86fc056c806494325218a00a8405d544c304ce8200a11f90a6285c94398a1cc91b7406de03788383c0e1c0e170246211c0381e850542610261809d8841142eaa18a854448461025b029ec27cc325d0ca48da6436a2333c19ac06c806bd0460846ca06195062a0738475a27dc29cc104508c2164a08c210460c0c517a0b928dfa46fda36e80dbc0726072b0a8d02eac1721185e8bc70c330b1a0b3d0dfa46fda36e80dbc0e0f070b82769521c325d115e051e029caac750cac0c0704af09e7864ba1949188c052a04eb84f2864ba2e3d171c85b4241d0b4e082609d09365412442424497623048d77435f2333c19b4067a03362b06838a252f8a6c4ac10347aaaba08008a1a073b0abe10b4811bd0e0a047882c4016240b140ec655240762847daab951ade86b946678335819f60d77067b8243d2304189f156d2ab7d08ca05a414f8823bd142e3aea55b2ab821d748ebb450baa3585d70c2f8d1e86f2475b42dd8b0bc627d56d4627c0b4813520f0308fb45f3846091aee86bc46bd235ed199e0669066b0335c0cf40d3f06b581ad01b360cfe036a03598121eaac00d1e82dd80b8a85a4555d2aad42c5017000b842ab7450b02868555ca9f11d7508fb5557814e50a5204940296018d016342cee5516325e23d81d62347a08fb48f601d6114342aa6154e8539864ba19680ca48b7a2c2f2a62154e22fbc3b0c23ed0b84497a092846f25522a9d20cb0489615f47b1a130c13320e62873246dd01b781c740721058d8b1f83b3039d80eb22a890ec305c5429ca19685b54aa0c298c2c580b4c2a66075701d781d7eaa0a0a2a66a211f68c974f24235dd1af4a9c14667833581ade0cfe036a02e3d16ec05ba24b30eb649a9217d80eb084014298a21b80868051403ad03b3d0eca0ebe0d1e841183ea01f71209091743c91093b024f024f8549e075903b3039d81d5c2a5446bd2335819fc0ec703af11a89528a4d491d7e79220f4a8f473c910beb05f382fbc1f760e97079783ba932ec2a7c0ab82b5a0994867c466b8d178298a2918096227ba11de9260024a890f83190233c0c8a88ef43692336867d41690119e9ae2119e23be0c52096b060705e28d7d29db8298aa8302e4ca7c4de4c10050a6285c955110a7b521ba8666039a252941b740dfa538b040142e4a1cc55392399a0a2c05140f53053142e4a2a180a821afa4378a37991b740dbf06fd01cc41c9e099e4267219294d54325a54028a860d7d21bc51bcc86f446dd036fc1b8c07310727a9cd94f40437453a829df02e4a1bb80e6229db464b237990de886290627836fc1b8c0e4f3e110dbe48a229d4864b24f54d7d432594d5629cc0b930dba039a10dd839a21cd91cdc8dba06df837180ddc0dbe037a29db86dd01bc40e4c29c30200a11f908f888fa445d8117090fc213c4cdc17250db886e246dd037180e62072913678c9683252325918de7c821b7406e10393037f8133c90fb099d06f046e326d186bba35e9199e0cd606b7833f8a0f41721178e4b1e0b908bae02ec89ae82ce22ced108e2ade080088fb42e429fb90be20bee02fa017c80bec282514a9224ec093c093e029b029bc52fc090f467da19f919fc8ccf0334833580ce40685068f81ab01b5c0678035a035e8530605d142a302a3c080a080f14c32170428608c07065b260580c40a5761674a768431908d682002172109420946020210ba8200223ed192e840a040b0114408a408a604538201c080c12360826235dd0d788ccf0334819c80d0a0d1f0697836b80d4c06b414ad82ced0b888c5e063d8194909e40c0705b30257c110c1366192e85b902dd01704156e065242cf2301c18f632da080088fb464baa2bc517ca92542050205808a2045204530229c100e0406091b04131171c8b8f4d75835dd0d7885ba0667819a40ca48685068f834bc1a7e06c8035301ad00d8c0c070290032b8156e0c2f42cf2183918fe053942790137812be9d66080085c8464ba9d0c518c28f705c722e3d35d60b7602dd016c82692065254898a305094209464eb3053142a203a580ee80f2e07c781f540fb20f9f47a3a3e990fa2851405ab82a7c4d4e8e27438a236e80dbc06f1071d01c8435f40b1b02c82117811744952080088fb42e42325d1ade86b846bb2333c0cd20cda0677833ec1ace06c506d783518518e854605478203c51a485b905bb016e8121e925d0329228fc180e0cb64617a31ec0c84060e42cf214e50a50235a11f68c9753b422ce918fe0c5e03190194911ac8520024a053983aca8c1868fa1a41199e0669035c2844847da17215170325e11f685c8464ba3bfc1e1c076802e8a48d81af48b8e45c7a335816ec05ba067f12598200223ed0b908c9742870a0b84e86287142a302a3c0ba0040504078a1f9199e0d67142221ae10d728669066b01a180d200daf0338033dc51128b7602dd040150ca48431051f8301c08f088af048d8257c26cc325d1674859c42328317818f61005432924974147e0c07196d0c97466f819e81ade0d9e05c722e3d0b740652465701911166e772a10741046080088fb42e42325d509e8ccf068f834fc1ade0d9e05c722e3d16ec05ba03292301c0a400cae02da030bd0a7286444487a18c80cfc8cfe4334833580d3c0d7a052d2413109bc04a14eb3040042e4233ec1aee104c4250825180808080e141faa108171c8b76506306b9466b019c0218c23ed4d7084650487a28fc506286b8435ca19a419ac0690067b81359123611e2171c8b8f42dd125d8200223ed0b90840a040b0114408a405d1540b08ee8200223ed0b90885613f88a00d5028281542050205808a2045203b42174508ec93c11aef0ebf5025093e09a8878883ac823ed0b9085d1491b035dd1af48b8e46678335826a48b76033d033f80a1c9ab211f685c843c0a1db01e3c0f47049f014380ba29236135c235dd1af484650667833580cf40cfe4d59047409a90627c3d2c325d4fba276413a181865180e06020329216e818bc0b8e435c21ae50cd20cd6036601b408324100111f68c9742050205808a2045204530229c100e0406091b09dfd14de0a1b0285014300a1c0b8e45c7a6bac1dbc876e43b4216e81ddc88be032921fb1180e0cae05b3018651dd686c84364a1b29199e0669066b034380d480670035401b40190c863002cd012f84f440eea442f856884f5050483772377d1b7406e1036e037f88f94158816ae0a9f0c7d02c5c1536043203f823f791fbe8fd747ff81fc51ffc07f243ff03f991ff60fe747fd01fd10ff80feb47fb83fb90ff407f943fc03fbc1fec07f607eda1fb91fd405011fb505c8464ba9dbc0ca48c07030ca1b210d948ccf066b035dc0da006454323218c0187e17460b740c5e0322a2ced33ae367a179c0bcf0b3d040042e421518151e1672192e8a6f08d4233ed199e06c806cf018650c8a8c07062f06528603927883c0a2d683d4c39ed16b41d560ed08b5a0efd075845ad0ecf890385c8860b015642c04325d0d4a06b006b3835dc1b4c0b1a0933019490b749b924e364ff60b908c97430ca18610cb00600032b02e3d0ba286b945e70335938e49c804e5c86c846cb24ff5199e0cd705b3a6a9864ba18650c3086011347a18280ca48da6436a2333c19ac0d9706cf035e8833c325d19340c060a12061983680c86836423659199e0cd7035d02e390b740b7624bb2708538002e3d27fa0d6f435ca1861199e0cd606bb81aa1374c16b016ac1e2208008468024c2108859f49bd14dd4a6de05c7235bd0d7286ba46678335819ae0d770354036584dd21862171e93fd06b7a1ae50c308ccf066b035dc0d5026e905ab076188db9082884f87cb82b442f3c179c1672192e865e030501671167688ce156f05c8464ba16e816ec21610a1f815a10ad28619430c22f3c176c06584d1f05c94c8d2313c0c527c221b4c89520cf41260286105c851252333c0d900d9e030ca18610c8c864542ed02f39347c8584166c15a2192e8da609d02295c32945118298c23bd40e0867a467ba2dd80b74857e11f68c974248015d134dc325d19348c2224c0243e189e52960bc258fa0d7448e61b74385a153e854e0b908c97430ca18610c140bcf0329215a10cb006a848b60b8f832c0b6a82e42325d0c3286184a0e830184d1e860a05e7819493f1c7b320b908c9742e8a81cd1aee8660277f05d5460702a9c0c50178a098c9a020c020c06232d0b67286119600c3305711116899390be20bef05f701d940eb40eaf0767a99d035f499ae0de28de6437a236e81b7e0dc603988393c1cdc99664cac8401423f214c5103c0454022a83bf90a2c1f1111ed090f432d024bc29cc993d329c17211f3e1034491505d18298a17250a2c7c560eb426510767a14c50a2c7ce60ec28ecf532005318298a8c5d1d8e236642b102a7c0ebc260c43ba03cb81f5e263f45a383ed90a2c6b3a0a62a6191315a2a1835f486f146f3236e81b7e0e2703988393c4c2e85c9481882b69192c864a4314017b82eac11f9168e0fb65070a7ce5206287264727a36e81b7e06ee06f3023e908f888ba214705314292822e9308c14c50a2c0b471f6d0c974329218151b4c8ccf1b0d05b6124d0a3e03100321d2182279e4bda893a08d4233ed19fc8cff46678335819b4068906b781b201af406d6030ca49984a768856075781d680a628765076322c5c495823f35070a7ce51576103151720ad78757a5e3860705d588189f1182e4a184415ae856e42f6040c4177c17fa4a6c8ccf066f819c80d0006890697834fc1ade0d860364036780c32861845ff894ed10ac075a0200210050b9085c943b2895f84738a3830302a369d0da886d5436b217280bac0bb702ed019a419ac0cd7066d0263d3d8e0cea034f035780d8c066a06ab833fc08188adf02090209c4b0a25a04d7d21bc51bcc8dba06df8389c1b7c0e4f0208a1755157e0ada4818a3f3847da962028a085c6447f0246809221254029ca279c137c0eba452d21839089408be04fd0160511f48c8702aa81bb91d9ea30f15b50b7f123686094763414c50a2c0510051303b3d1d76a3851d7508fb4298a325d0cb00600032c819580b8c85394497892b008008401447da17214a9205d146bd21af919ac0cda067f019b0121ea39a44a781050110e04304249220ec08ac2554047d21bb91bbc8dba036f01b700dc804114222883a8200a14c50a7c05410d7d21bc51bcc8dba06df838181b7c90d60b908c1602f402f381d8c9edd0643810c11d9e883b10b4283851c4e90ab35f505c851b28132946b60bb7463b06740677833ec1a1c0694069d81a941aac06ae03580359c1aee0d7f06cd0369815be0b1a03ad09308240a0765126189475359c8fce3f408ebe192e876512618937d1934235b527d094240b8c8658032d018650d948d96466b0335c1a2c06a20264a812029cc941519ac06ca093324c482e4234580992a46d02f4012f017ac04ba0763216090b78112a0a62853e02a086be90de28de646dd036fc1b8e06ee07030389c0e400dbe038f0393c4866a445522802dfc1b2c8ec6466b865b90d44052110368539864ba1949499a9afa4378a37991b740dbf06e38389c1b7c0e4f02dd091401d8c926651db214c9036c23ed479a0618526281719476c944e4248a06d85bb891b4763492b0298c325d10ac2408464d014c50b908c9743b28918449440619430c249980c000658076321745179c05e805e7892ad48da851647e7040042e321ae519ac0670068b07b740860883e167f047e4298a325d0d9286ca46cb219a419ac0cd7036801a880d74247d02e3216c8195c065a02da049750a72892702948275c1d769f64028803ae9117c08fa4377237791b7406de0378837ac0918844622e3053142e422dfc48dc85160288028981d9e8ebb475d228f80c4018424643a180086849145162e0b470200a23ed1d9e8b761070a243d10340abb048d0495056bc14c50a801afa4378a37991b740dbf06e381bb81c4e072006df01c781c9e24335228016e4763410050b928b17056ba15b915740abb02eaa10450bc0044521a5040142e4217250c32926605ff818001d8c85d1458b82f1815ae856e42eaa2aec0bc00411422289ba82e42325d483e0619430c249980cac0600032c03b190ba285c6458b82f380d72856e466b040c40da00c871d9f0c974364a36590cd20cd7035101ae80b8c85b20657019680b68125d429ca14a413ae0ebb4fb203ae9117c08f742c82237858dc14c5192e864c4329232ec0eca23f24543014f835f486f1437a236e81b8c0e6f073701951181e0b6b065d23138168e3b3e479a06184365233580ce00d160368016e80800853142e42325d476c852a065f814b014ae0ebb428808f510828098e0218220ec084020e105eb83b3d0ba28bba190f05c844c7a7b1c12fc88d63cdf055c058b8ad782e42325d0c1406610306019781834066002e8a8ebd19ac06d011db018650bb40bb7064381d940a62875c476323b3d0a2c8ea611f68d964a272335c0d4406ba11be8539847da1a841adc06b9029ca7ec82e3434580da0098f4f638321c12de0ab70767a2cfd41c288c6044d82aec8aec325d4706194a080088fb42e421a000d120d3f06b78263d3d8e053942e3217a00818892f02e8a209c104c0d7a42490335819fc243e190e84fc13cd08fb464ba19840cc005394a28212442e34100108b2040c42260425847da1721192e8619430c22edc418a84ca4330019841a2c85c6466b1fb485eb012f008188761420c902c85a3076182e421a240d9004c942f4061882e4246a127908cfb42f42159864ba32680c9c233e030ca1b210d9286ca4667819a419ac0cce067d834381a760d56035701ac01ace0d7706cd036980d020d1608d40132909929fb14299204a82e42325d0c000659032c017451aee86bc46bd21af9199e0669066b033680d000689069f81a7819fc066c026521325235020350a730c974f6d08c750c0a98120305036193f1c194a168c1f720b9085d14feb035dd0c328ccf42d30ec7113803afd187485f45c741ae13db01aea0cd20d870c0b10c720630c975164232680c9c22e3117ea23ed192e8658032d018651b2c943f466b81a880d741f5d0a73040042e422e3d27fa0d6f435ca48150c3286184667833580c000cce03580359c1aee0d1602e8a2c680bd00bce05e787b740818883e0b3d10c71c4f040042e4224ec279091a84a1f833ed0cfc8cfe430ca333c0cd20cd6030001a240d68066a0359035e80ba28b1a02f402f38179e059e4f6e84edc264c325d0ebc22b8424f04f2123508cfb467fa333c19b40d6b06b781b5816d40652433005c4847da1721192ea299466781a241a7e0d6b06b7836180d900b8f45c7218650c308b6a4302a1980092205ca05db819490a72898f46d3a26f80cd206c6417f0b274393236e8390423ed192e86a503580359c1aee0da6058d019494502a25405c721ae10d748d7643348335c19b406b606cb0351816d486184248921282e42325d171e93fd035ca18650c309266066b019800cbc060a068b01745176e1ec7055b859c91210884444d6875e43ed1eea080108fb464ba2e3d171ca26042408193830248b6a4350219a435b423ed192ea24c46678369844a88c9a032c0196824ba8619449790e0847da325d0ca49225433001988092210e00c3105c850da8c9786d3023ed192e8b8f45c7286880ca4a1a624bb040042e42325d0a8a054603e302e5c0acc8d4e46a7a1aa1199e0669066b033ec1b0e06b90365046a00c3294b8171f040042e4216880b580b5710c7088610a8a054603e301f501f6c8f9f42b3235390d508ccf066b033ec0d7211a8431908fb464ba883d0b5c0b5e03ee21711240a885e43030400464ba87511276049e10f0a87d90c9c0f9e50fda333c199c0d7710ff046e00818885e213f06a8483d03358fb2c17211b0c06c806cf0510030cc1721235093c8467da33f9199e0cd603448351c1a9c06c80335035e82dd6861945db817450bd00bcf0f6e82a782b34325d0f920fbe481a24f2119f68cff4667833680d900d9e036b0483430cc1721192ea1c203e483ef9431886b8435ca1ae90cd20cd6066b8361c0da00d960323218650cac48e2433621bc442f04814171ea19d171d05c8464ba8604171e8b8e50d52333c0d120d860364018650c3086580302a1980176e0652491d16eb8200233380818885a433b092f065707e8122de191a192e8660065f01861230e19160b740b7642e105c8464ba1938372e9812469fa1a853db48ccf066b02edc199c0d162dd70bef05f70fbe82e422e3d171c85ba05bb085f5287e125d430ca333c0bb485d608008d6f4902a333d0ba4325d0b740b76092ea50fc199e061946c314b886cf0646842d115e8330060e85b52333c6b5c325d287e125d430ca333c0cb020c506c306059070a2c5c153e1ace0d7d245942b74434c818c35390d508ccf066b049740d722e3e142c05080f6d0ccf034484c985ff06498200a11f1106c23da162e15ba08fc85314326214700f628f5748f6a13a10a0c14c5420ea13f453f829e80a2c0f5f47b5a26e941c88dba1c0d2136509e01d95092414c51f8e87e147b521f7942603d7a0a6287e247afa1f911ed68fbe427402c5c153e20e45087a36e80dbc06ee0713836ec0de411ec243b04014298a172541ca0f5a47dba3d9909d020e446dd01c80421e86de06dd838ec1c9c0411458d8175508bc055442110df60382a0e282e4a38ec1c9c0b1b02eaa18a02c9411f90a628f0643c1213a041c88dba0703026e90a7c20f10272213111bec8df7437e21b781b7e06e10379037b81bb6839e08fc87054383238390dbc0dbf037081bc81bb40def02462239824e4835d070c1be80e0804c409c904014d6707ce5206287264394a36e81b8c06ee037111318298a14f80a821afa4378a1bc91bce8dba036f01b841c0c0df6038281c08137404c40268827183d541721176e0600026527e6d199e1a260b72183a080085c8464ba1960416884a1079d813290ca49f8e0d130c975056813250d128ccf06d301d983294100111f685c8464ba17a0137c208a026521a250d148ccf0334833ec1a1c0d1a06ab01ab80d8a0da603480361c0c1c865245cb082382070852904978125812fc8424410f08fb45b3812403ed618160b908bb703b3207382c0a15c856fc100108188cce4667819e88e04100119f6867e467f2333c0cd20cd6033d01a780cd419670206220bc8e041721235a325e19ac35ea11de9e2b171d082f0819040042e421b210d9286ca46cb2333c0cd20cd6066b8333819de0cfb0687034ec1aac06ae03580359c1aee0d9a06d301a0419ee0d16035d01329099290480250880981cec202c43b303ab8406a8b7f0200223ed0b908c9743292497516cc0a5602948125809280adf058d080d90b94097e421201604ffd479c42e44100111f685c644978243d32ce040c441781058249423ed171c8b8f449781d981d5c4976192e8c9e065f819880a580a57029502e39401c201702e4280440ba28bd6025e20128200223ed08a204520475876882d21ffc8200217210b94802e080084741003825f9080c042404231ffb82e422f580978800608f8912f046d84118200223ed3ff8845204538b3f846b02c6859fc23ed14b4892f0fafa2c68168e0634167f0400447da17210942120502e8a17191aee86bc46bd21af916ce0ccf03348335819b40689069b834fc1a0e0cfe0336013250a72890f4ce181031084208460931040042e421b210d948ccf066b035dc1a2c05d1425084ca847da17210c020619436421b250d948d964667819a419ac0cd706ab01a701ab40d160351015c00994853945dd8255c0aec891f0a4506a1029ca12445b5423ed0b908c9742e8a48140c000619436423659199e0cd7067d81a880a72865a0290845ac2e34325d0d4206ca029ca196430cc1721192e8d7706d30194930249c2b4350a2edc19ac0d16099505c848629f5c86678da682e42325d240a10480fba817450c0206194e1581b210d9286ca4667819a419ac0d5606d3035681a2c057003292132916cc0bbb15d50c9746bba35e9199e0cd6069f81b200da81812093f86198265213591a2c84d0466b013780d94186208008cee034c1efa8254028ec278c23ed3e0c092f171d0689069f836180d9004ca429ca186509aa18160a5227fa0802847e447d211f108bc08ba046d011b8812c100508fc87264727a1ca51b740dbf06e301bb81bcc06e2047d211f111b4046e0f90848c854f921d8df98b8e8200a11f90b929a3d0f88823e908f8845e045d0104511ae7c7e155e10320b9286ee4378236e81b8c0726039a0399c21ba064a48ac818e02eac22dc208c18a42eac12310de28de6437a236e81b7e0dc603988393c1cdc10dd064b218a0189c7c220b9286ee4378264691b740dc60314031380e4c1a400bab042108190d6f435ca1ae9199e0cd6066b81b141a2c0d960264a1861137c183a09e284f24417845a82e4a22e811f486ee4378265e11b740dc60314031380e4c05d54cbc9a40842d16e786f3236fc1b7c0e4f0bec865e4a47410010828257a09e284f24417895e885910318200213250828263e0d4086a243348335c1b0e0d960302861987272393d0dbc0dbf038281c0409a2271e1a9c0d6f02b322b9c5c7c2118206445a82004791d1276049e029b07ab40c3286c84667833ec3d768752302f04004f5ba1020081279f63d66876a03ca03cd88d4410013cfa8ee603e301014101e40160ebc040042e427a39102e04a104a3039f80ed40f36079d810100b9811a8467da333c0ce40d1f06a381ab01ade06c804d7030bd0884060c09a482bb915de857e0f3c05c48200279fd0e920ee603ea01f60080a080f0802a333c0d5806c80c0b230bd0c184d260ecc79f6199e33ee0ebc79ee152e10323cd28b8607639e7782b2054e8f37018650d92866906ad06028f2b417450bd40bd6167f1e564200223ed10ee087a3cc11e61447da1721192e85ae05af016c03c0417121cec795a0b90980a43562356d30488ccf066b82ebc3a4a86d9196d0eae047da243d19f68cfe467fa5e81199e0cd6066d01b201b5c0d7a036b13aa8a5d05c88200223ed37709c240f1421028102c045102290241c09081e2f429a816903c5405c845c7a1ae130929a0b48b9a19a4175e0daf196d1e2a02d2023b9171e916c19ef0b660d059258847da783d09000481024102d9c0eb2787e086211e2119e23ba3c1617f34f0da17c48b9c17212fe699620c24a682d22e685d805d782fac0a4260ea091895db0ca91d1a0f0521f180fa81c4424b108fb42e42325d3bf885ae02d803cd820909173435c261250cd205d806ad0aea8200223ed0b908c974ee021284128c0e7e03ca01010101c05cc02e705fcd1ade86b8435ca1ae934168ccf03348335819ae0c9a05b3033ec1a0c06b006b38366819cc06900352035680ce00cf703610365826a0890f493c018650b781dc20ee483cfd169c050e02fb01194086223be18f405f842d30656815dc8afe058d143b85f781108cadc23ed192e9d484517028bc0a300519074701d200ee4079507c703e580f980f9b0ea883e793b540f46450d070ad218870a23b488509029ca351919b40d7624b107be4ecf076711aee8ccf06b7925882f8845cc92c476640f608c1b3b230531452d813a412fe1d8103e4a16983b1a0c2f46cb2335c0d7449620b908c1602e8a2fa8283a8a9608b981b29171c8cd6057f81aa02b34100508fc853142e42172524b086b8435d235d93092917343348335c19b405d602ec81a401b2c0d4604d7030bd30248f5643048285c1edc84b10523013311bf486fe46dd036fc0db80704038701c980e6807120de4813910baa90dd0543a18e009340506442714668287014e5385086a246678335c1aee0d9608260619847da1721192e9d2a0cb105fcd1ade86b84c24a45cd34168ccf0334817280bb00baf02f882fac19340b66067d834181ab4183a49a82243d15d48532094802bf8a19c100111f68876043d0747c92c4325d0d5c0da603292183016ee2c1a0b9098494d05a172816cc4e66080088fb4298a28383a0084080204821dc10f404850243074280e82851503aaa6bb4e81c741516cc180a46ad25fdcc1246be0230469ea169c0b8f45b31b988298a730439921c284667833ec1a0c0d0e034c835dc1b341cef0e75a1e500f7c9c2b050f8f468298a3cd80f848511395508fb4298a243d0b7817f3435c21ae90cd20cd706d7836580c328c2f460d81830182c1a0b45b3073551e4c8511050f99588298a6125209811820a13a18d0147c1ccc428a96288298a53890a243dee0a6287c603ea03dfd38881703428882d387db47210397487c603ea03ed938880b4e2e071c2846678333819f60d06068701a500d320d770e47070b439541ca447cf26049209843de11f68c9742d701fa12090937d22e708fb4487a16f00a520464024c2112408901c9905c722d38c92417211aec9849466d017281a8c097b0d05a14e513f68a3e13ad0400447da17210944094703ca03cd8121e8529023209fb8200223ed0a6285150513871c1102e0794079b01e45385097f34667835d934168cfb066d028f8121e8d46323b1c660e14270fd199e05f10667035dc385a0f4e07a3195e820021721192e854502a302a380f8c07d402028203c0f709c440b81a712516cc0b7f0d852183026928652429483699199e0672069f81ab00a728576451d84428c0b217190d5885bc06679005835c2682d0cd20b6606ad181682e4270a1199e0cce06bb870b41e9c0f4603d0a5fcd32c41a0b4c24a45cd16cc0a3e031101760c1d448ac3852981248c110f789029c25869f835bc302410482fe705c8464ba2e78173e0c36061b818700ca0065103a903bdc172c0b9a064f06f1833dc704e115c103211f69bd6447f02d9ce01c14c50c72052e023805068200a14c50b9284e904cf21339098204c026b505b902d20496127fa0d6f435ca1865199e0cd606b381b08167685f844678286837e23e1e1ade99d7167704fa37d5047e4298a14f014bc052e0aec848c847da169024b093fd06b7a1ae51aec8c2f46678335819b40c1b0667034ec19ee0d46052d048ac0a72848e08f1125846b7a333c19f60d67081c216f00b480465167706f109190e0f0387013b02824100508700436082308fb45a7014380c888d9e43682333c19ac0cfb035c82e39171e85bc05b3890f847da1721192e999842d7016c816cc0b670dbd06e910c340c36061b83c6937501a0a36eb05314c90a145036361ea2080085314dbf06e0937068516028a01440372e1b95420481d5535f06c1e1f3c9ae91e8d040042e42682c35f01b8a42a302a381dcc0fb647a3a2fb8d01c10012fe69924420503b79209816fc2e031a0a362f0768073d81e141e1c683a1d4c077c07cd81f64d0741d400ef407cc07d781fa4d0741721192e9b17461b030dc0c380752075383bdc1df4079e03e701f681f9e0fbb45ab86c90366c07ea4d8d81ea135d68d6f435ca1ae9199e0cd6066b833ec1ace06d006cb040e10c328c2f42de017c4183607b445a382ced0c8888c60234814301f0e87bc4beda22f8bf8410050ddc8ddf4b3ba36e80dc20552036e037f80e2c0ada44cf22af812d4104608fc9aaa42f8840c50c3287264727a1b211b740dbf066781bb81bcc0cfb0d7d040e111f48927208911ec421c81b890f508dc6039486c6c0fd49031347b0bee050d81865230e321e35ac1b1248270682c16ae6c4235c81af1361b0e9707cf83ba8bf9c682c36109aeb1f6d0c2f493c85808d7599248200223ed08100877043d04130d3d41b711b7c8dba06df81bb81bcc1128423f24860298c325d1aee8d7a4667833580d9006d4304f079403e303e7935d6984942fa117382dc82d1c5c742fb8143606194c09243786cb46b7d145c0f8e07cb06b483e4c684435b21ab7474f01de00faa683a1d1e077107c79a0e873f83b580f2a0f2e341d1ab743a401dc8359691ec437126834d1ec6aa90be2103145fd818650e4c872947a3236591b740dc6066b81bb80dc406a20c0921650142c1a6a43150f6e8d1d86a1835521ab00d5703e7c1dd4683a1cf40e96341d1a0b0d55211400ee85fce33da69c60be20619436423659199e0cd706d301ae8350e0b8e42ca06a3c35340f9f077517d58818a1c991c9e872946dd036fc1b8c06ee039b01b882d466a361cf40e962fab0c974326269a9189c0654465d86528a1b0c978200223ed08100409021d021dc10f4073c074ba69e533da85f10cd9861982dc869c50be206194b80a1b210c180ccf335d1a3d0d2e0646834d48dc60733839b8875c100508fc8531437a038fc0e440b1b058fa1645154c08ba0208a1231127e492a08fc853142e4a18a0189c14d80d26017550e4c8e4f46dd036fc0ddc0e3606f304864d21469011b8c071c071f81c8816361a424a65a1178154c16420c220b7e2fcf064c4733839b8a67414c53436172634720e76345305c94228039e81dd491ec436e236f90dc48dba06df837180e620736039484374206266720800853142e421725341617f342a302a381d2c077407cfa680d23d885f1036e21b892fcc90f246dd037180cca0635039881ca4a40c15100e940ee70d0597f386e301ca4818c66e464bc10010b9099f342a302a380f8c07d833f708fb464ba18652f4006c84487a333c0b7867da192e85b90cd4a35bd199e06ae06d305bb02c041721192e99bf461b818700b7267720a6285c94ceb224fc11b4197c423e218a0189c06ee4378252941b740dc602eaa1cd01cce54da168c05560cd4a16711ade8ccf1acf047e4298a1725339086280627058c8294a048c42eaa128011740c6f08a908fa823f214c532f88a860250191c8254825582914283c147614e6192e99ad473f01da80f2817f346b7a1ae9199e0cd706d303658c13c1b212e028ccf030602ddc0d5c2c1a33548bea0c2499a988b982d1891bc17250db88dbe4371236e81b7e0dc6039881cd80e5210dd0cbc819292fcc8c96431a94808cae26639302c8d5a433481ae00d920b8f430ca1594cc6c1d64cc2410010b90854502a3060591ab4866906a782d1856741d98303405c8430ca507432e48be6218b0de60919191a0cb2a11b823e440a82e4c17250ddc991a46dd017f00bf44d620d580d6f0beea15905c7c23ed0d908d9646678335c19f606ba23090976025c8a5a8200a4e18323444c632be18492fe7188a15dd0bea08b997f38826939083ac995682a70aef847da23f822143cfd17dc3c7a0a62981b42f886260323c994b4787214580a280fb645f70f478298a64bc328a1942478d214503d4414c51cf685140e8305314c9c214580a2807a947a703d180ed81562491b16e58298a1da00f028785078b014542dca878e42fa18498298a2fb817d619210c24841203248851603b4039ec0f0a5b961f3c075503bf17f38298a3c690a2c1faa0ecc644e0a5214e6192c93d5091906ee4378236e81b8c0734073390eb8254164e8c7da17c817dc05f40c25a10010b90854503a483b980f8c07d40c0b21ab11ab48ccf033481ae00d9205c645c7a30bd16ee06412a6918f8258d0768421c876c8200223ed0b908c9746b7a1ae10d748d764667819a419ae0cda067d834180d600d6706cd0369819cc0d5a06d7836581a8c180a0c0b030bd30241849460d81830182c05d605f58176015d48aef456f02bf80afc0afb021f01949284e8a3a029901484147c052002212201c317e890f42d1012611634059c423486348200223ed100e090f424c2231808d2075843b0a627c314e18b203b298a08200a17250a90054903d221ec90f808ada4beda38b91b8c37fe080285c94252012981e3e879049aa96118767189e821c8eb6875b24d541d74875c445f059dc47bc10010b908a0e029a86225100c0807020281d9830968a9a05f582ebc0ebc60ea22f81b26304a86690334019f80d200d5a06d3836bc3014181603b301001080288fb42e42325d309685d602fa02fac0bb00baf02ec82ba9196c0ade096321ae919ae0d960617a306c0c1806524517014640e90077003b901e541f1c0f9603e603e6c0902090603e4a1e151e8c8f9e43d8226b80818843909aa82d58203a883b0b2384e4108228aa6300d1849258d08bb082305c846b7a1ae9199e0cd706bb83658c0ec325d0d9086c94667819a41b4c0daf065b06528c1a02ba91ab48669035c04120b5f4325d15bc13ae4b72a333c0d7086ba46d3019a419ae0daf06cb032d82dd830be218841320d704b1a0b9086ac46ad2333c0cd20d77036481745182c30be0c328d96466b81ae896343bdc81c410010b90854505470aea847da325d145e05180a7304004575220b85774148029cc100111f68876043d0aee830882df81bf486fe46ff237fd1b740dbf0370837180de20e3706ef838b80b18487617d6066903648619823885a18b81a5f550eb25b96205023de1b740e3a039a02c6c21ba0591464b24d58390c163056dc19310db88dbe46dd036fc0e620736032a24374b07c4b60617c56c40a6284e92c9f04014437010d0208c12c426645d9c2f4017d103ac9797864ba29980eb211640bb1a428914360a16036421b25199e0669068301ab81b4c06da06bf01b302f7a145d0ca50400447da1721192e8c9a030602ddc198c85c645b38311c121e97060206231980b320b2f02e8a126126360a9a025605de837721bc11b740dc6039a0399c21ba192219f69765064ba33ed19fe8ccf066d01b200dac5bb611f685c848b205d8d214486c84667833ec1a0c0d0e035701b682ef805d1460b05e14121e8b67258d05c842de0171916cc1701429605c18198c85ea223508fb42e4217282ed4090f42de0171916cc17014306014b02e0c0cc6488d2319c0b32097e4224849885b38171916ee5d8a1aee96f446678301886c45d7028ba5c060800883e041f8138013fe296a080088fb42e42325d1934060c05bb85bd00c3085c6436421b250d948d9645b38333c0cd20cd6066b833ec1a0c06ae036d0336c0d380d7e0366019c01a6c06a20487a14b0198c9706020625cd10c02057202e8a17a42c045cc824b05cba0b90862e02e8a2a68b86410010b909724420c8319c18cc05d14257028782e1e14e62e3605394633017210ba28a9a02ef25c3d13be5c520b908c6602e8a2a680bbc8c4744ef02d18165e058045730219820d4311c0a44895b0bbd0640031f014e50bbc84ae04ad8522820021120288e2c1e171c8b77277b0c974b7a01949214491291b4d060c05bb814a818be0618466321b21199e1b6a192e8d7746bd2333c19ac06c8036a018610c18194a080084ca44c7a20fc10bc10322456132a08008c9742f884c582d7c918245f382fac1aee8d7a4667833581a3e0d47035601b200d1c06d40b65054bd0c180612032922d98275c12d8498e0aee864ba1810185e8c1b0306013400ca48b6602900171909b084412521161643048306c0c180c16030904ef50b4416b20767a1d68b4f422e847d41001192e904c46bba35e9199e0cd6035601b500ca48b66097b24eb825b0882e271b0401423f2115008aa08f70ed3053142e42325d18f4161e42eb017600bb20baf0a9a2333c19be0d1f035604b6116cc134945bf81949124e0da7436a21b550cd20cd6066b833781a0e0d0f035a019a80d640d1e058d013402a96851503b003abcb37417250ddc8ddf46dd01b840e4c0dfe02eaa1304267458640eca04004200a11f90a62875c4767039dc1d7c076402748591c24b007584b1e81031082416330208a3add0980148e02672593509188dfe4427012800dc20ddf08f9097f099d0a3b135d05314267251fd1bfc86660627137082e4a1b710dc490f246dd037181bf40729026722f782eac10010804044802ad011a010ce0425459fa126113f425ea088026be0b9286f146f321bd11b740dbf06e301cc41c9e0e6e2a6f04004298a28380a2207a24294811900a0084984210897b82e4217450bf08d77466786c0875b249609a9416905c7458240b8c85bc2a05053142750eb784cf2482426d4313864b41c99294a8dba033301cc432541721192e8b660ac6854bc209815f209df2194916fe0da646d3a1b592b228ccf0334833680d900d5e067f830bd175c12702637040042e422ddc171c934542d1014b02b22844902240565d199e0cce036d01031198c8412062d817900ba285d6075ba5744ab1c39b91b8c1bd20c9886f1437a236e81b8c0731073704f0864744d542b9c85a426a515cc03b015c08200a14c50b9284a4025281e580f380f3a079f01e81133485152b63047e4298a39dc2b5e8916048b83bd81df60efe476da14542b6204ce44bf8319c76fc37e928c437fa0a629566428a8569c0ec80ebe2b5108db08f907652b3d05c94326230e826dc8f6a4324a13001ccc9027099d04014879010450eb894c7426014c3863387c582e421b000d900c2f45d7015c8998451d924fc06c8466792c3864ba1810185e86c84a2e2333c16fe0da609a2a19490a58040042e421810185e86c84364a1b29199e0669066b0333819f60d06068d01ab80db40690036104a99198c844902240179009a0040c4995211000bb226be134c152f08260ecf8a80955082e42325d29c48d7746bd2333c19ac0d470356035bc0da815524a97a1830182c06122a8107e245f707a68a90a1830182c061203b121721192e94b746bba35e9199e0cd606a381ab01ade06d4032922d980b8c92d849d704a410bb00aee443f854e82eaa437418de192a192e8da6096b0194916cc4bda1aee86bc46bd2333c0cd20cd60364054151a0e0d5e06db033f80da81510185f14b746bba1af11af48ccf0334833581ade06c80683835781b6c0cfe036a030bd2a0a94da447da325d180c065245bb84a990b8c8b67098da243d0a58529a29ca8b8e45bb93be82dc934582e42325d12760534029b046a119f6867e467f233fd199e0669066b033680d900dae06db035e80dac118203d324ea9180c06010309019490ba28b77258f0d6f0a700b8f82da090f8826046083d4c1721192e8d860364030bd175c52e20b9094ab192f05c943262389d0e2c8dba037081c980e680e6602eaa195121ba06350c95040142e4a2afc0bdc43ce0b9285d549d9a520c3934526d099c90dd46fd236e839a430380dbc0aa7031410f485f502f982e8c1960302c460875b410050b9285d549d9a1c991b740dfa07138133908520a9f15b50d860364030bd175c524a16ee527a165e331a0c9887264727a36e81b7e0731039b149185c722e3d0b7849760802864a4879039990dc20dfe04cf21339096443e225f8181621ba0654431b064a82e4a1bc51bcc942e46dd036fc1bf40e4f04cf2133912cc42721b7404c0216d0c96431405d58298a1931099c8dfa46dd01c100e6804e44298065482e42325d185e934545d7015c80ba2927142f2035791abe8669066b8369c1b6e12770ca51390444fa37e91b741ba61b7406e1039a0399887642dac65d42d9896342e3916ee05bc287f126646d321b59199e0cda06b7833fc235048de28781bba1ad60d6f289106c946cb219a419ae06b6035d02da82e34211c24c41c391c3c8dba036f01c440e6a4386216618160d9093fd4667925d86dd070e823281261167685290c690d7a20990b770ca5090f42de0b8e82328498860d0295c270c23ed2480325e080286f146f3236e81b7e0dfa06df136182e42180027441866192e86c849fea333c16cc0da60ca511a8171d060127930c974273014e0171c86600307219490d8c86691b4f040042e4235bd0d7086b94667819a419ac0d5606bb833981ab406a802b8017450c020bea054b015d90ad28826088509d709e106c846cb2333c19ae0cfb035d046a05c7c4fc4171c8b8f45b382d989f4c17211ade86ba46678335c1aee0d9609ee85d1847da1721192e9225466781b2027ba05d146bd2335819fc06d424430bea0300861685b3922585b303018171e916e0c2d0468093113570de305c845b303018171e8d6f435d2333c19ae0d7706cb0174517d418660a7011a849e0061885c722e3d0b744d26189c1952199e19ea225233ee22002e3a26a00b8e45c7a16f09a4c32ec32a423b908f0883e08190ccf068d01a489d0c1725219e05d544cf242d4393435bc0d9005c642bf0c2f82e42325d185e860c060b01949269205d145d78cb684cf89bf864ba34680d240da604cf81949183426fe0b908d6f435c2333c0cd20d7706ad017450c022bba133c84ce426090cf8826217d01aee8ccf06a381ab00a9c2baa0db88dbe4371236e81b7e0dc6039881cd80e524de620988b4e06bba44005c7c17250c9890f2486e831bc0c6c0c9642eaa189832a432590dc2399a080285c94326230e818760f5e4324a1cc51ccc8dba037081b701bfc11b908230dba06df837e81b7c0e4f04cf2104512d417560e4c17561b741cc60dbc1cca0a6284e9027507aa83b0a10e43ac4325d1ade86ba46678335c1b4c0d96250108fb464ba2d9816ce48be11f685c842e322d9c121e8cfb433f233f9199e0669066b01b000d900d5e06bd030bd20980bae02b9017e10bca16020b90932a42f284c8d0b0092910cfd05c842e8a17e10d788c7e0334836d8663417210bca05e4098da33191abe8cd71b6f082e0a9d08fb45b3815c8121e892e0b0105c845f302fa80ba28d77435e235e9199e0669066b035bc0d900d5e036a04c150c18061225cd0c974617a30180ca48b7702e3215c8171c8ac60b010658258d0d6f435d2333c19ae0d96252b0c9742e3216f00afc0aee4356235691ab68ccf03348335c19f60da6036081b6424ec194a0b908c9745f5017451aee8d7a4667833580d5806d4032922d98171e856402e3215f8575423ed192e8cfb06d30194916cc05c642de015f8121e8aea448f8356d196c8cd70db305e4198d05b90b8d0867420108668200223ed0b908c97467d834180d5c0d7706d304a74185e86c9433481a040d480d5a09530194916cc05c645c7a2bbd0b78056402ec0243d0a420492420c054e847da2ddc171c85c64583a2d9c121e852c02cc049882e42325d175c0c0602e8a19490bca0b77160f0d560357035dc15be49c60cd2357a11f685c8464ba16f00afc090f467f233fd19ac0cda06bd01b580ba2865242ec02d98575430bd180c194a0b8c85740573030bd160c92570d910520135d052c198d08fb4487a49740a42126f171f126a0b9105e50ba305c84309032d90c820baf0bf105824617a1794175c17460b908c97430c21865182c060c244f08fb45c7a247823c423ed192e8cfb06d3046fc487c169091bc333c357427584ffc2a7c56bc100508fc8e27438b236e80dc206dc03788377c2148104611ae11f2199c866a43362333c19ac0cda036401b500d7c467216ec05ba245f056e447d21c590dc2377e235419aa244a2e3a0bb418160b722e3a1ade86ba46678335c1aee0da606cb12118487a194919fe8cda0dad111c0801101e1af50c17060d017450c00194a11f68c97467d8369823b8243e0dbc1c52214610461b7438be08fc853145ab82b5d242c893f0250048c8200a11f111f48428226106610a73104c23390cd6036a0652833006528323219150cac065e0ca50e07436f0dfb82f28179059f435bd199e0d7708c111e986b7a1ae9199e0cd706bb836981b2c467211de8495171d0bfb054f82d582b74154412ce08bf1075040144cf2133912ce04c2082311bb0a6304014437810d4208c17210d7286ba466b0335c1a2c0d960264a13290c32861842f402edc2e8c2de8329410010b908cce06bb83698233886ca466b03458099484c94254812a8081884bc0ba30d6f435d2333c19ae0d7706d30365823044672121e88ae08f110b111f50a9f0ad905a408f105b40ca50b5708f908ce02d208ef826e229ec4dbc12c84cf42168155e15a2218c15a20c32861843010301c0b908c97460b830680ba2865246bd2335836a42d985c7c23ed1276049e121f0cfb467f233fd199e0cd6066d01b201af406d602e42325d0c32861843010301c0ba2860a0ca50ccf034484ca851d812a00a728d3f4350a333c19ac0d77068b046084c7c191922de1b2a199e34fe218834fe0b8c85bc121f05c845f391328298a2679133684e9098b06691ab50d6f435c2333c0cd20d5606ad015c0577444006bbc35bd21fe1aea0a628a47124d0cd60da10d96466b86ba866b06b985bb090f84c7a20fc26541ae85c7415b91b74389e21b240c6199c866c4667833680d9006be21450cce0819047c421521bb91b741b9a0c9890dd064b219290c4c0c6e0ca910c51b3d06ee4378236e81b8c0734073390ec82002172112ee097602e8a10310d7c8cda0cd90dbf039b10dd82e4a1b89227a0dc6039485d5832621b711b7c90f246dd036fc18dc0731039b019510c4c325a17d6174611f4845e0823047e423e223e908d808b7091910d70d150ccf0d9108de02d4847c8200224f80a728d3f4350a333c19ac0cce068b0132510ae085b0819111204c7a1a251a2c8ccf066b035dc0d94428a080091090851235dd0d7c8ccf066d01a240cd8440a080086c843652333c19ac0cce068b0103108281326199e35be199e0cd706bb83658851412d012ce05d544c3841183512186519ae365a1cac178a082286dc46df236e81b7e0731039b043743254437464b412d02eac17210d240d7702e8a2f1c0bcc26fe0858042e081910dd150f0d96429ca335c351414c50c9886660332865488110e4f836406198334869084b3812d0865c2f38307436fc727c117841d4367885bc18c42e8c10050b9284b204b3010450baa86e246e3072986dd0726866b06a882e8a333c6bbc191909e28d9f4334869882002103110be8cce46678cdf826b226b90c08221a0c6419161bf4133a1b7437ea0cd21b260bb4191a0e4c8dba0ddd0c17030c226fd0d908ccf0d250dba0de307264727a36e81b7e06ee06f3011f111ae123220a41722182c17460bb4185a213017220c0a185a0c601746130e17560b928bfa05fb05d582b4a15a10a980aae0ba3040046bba1af9199e0cda068f835381b0c06c80336015a50c32840c420c82a5c0a98082e026b06058200217210ad28568483002f3c0818854c0ba305c846a7a1aa10d528669066b0335c0d6c06cc035c81b280da206194833a17680c02064645b5029bc5c7c17210ba28bce0322a32190a18189615be16060b908cce43362333c19b40d4e036401af80ad08618430ca2f3c176c17460d9018620c308619460b018042e8c2d5c3e4c1300267417210be405f40ba306e4107508fb464ba16b816bc171a117412320b9085d142f40132109928a1609610400447da1d781d7e0ec7204308fb464ba19400ca2243e11f687dc03e4890f82e4a2fdc0bf217560b1406040c330b1605f78acf82fe017e82eac377d0dc237fa155c15a20822848c46df236fc6f341031121e866a466b0cfe847da3d581eb6243e0b9284f9427b22ef813b485d5438521b84394417250db886e04371236e80dc20dc6070b01c280e5209da02eaa2ef84f74100111f68cce067d810310fa8243e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17634 21729 == pos 8 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17634 21729 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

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
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b42 b43 b48 b53 b56 b64 b72 b106
