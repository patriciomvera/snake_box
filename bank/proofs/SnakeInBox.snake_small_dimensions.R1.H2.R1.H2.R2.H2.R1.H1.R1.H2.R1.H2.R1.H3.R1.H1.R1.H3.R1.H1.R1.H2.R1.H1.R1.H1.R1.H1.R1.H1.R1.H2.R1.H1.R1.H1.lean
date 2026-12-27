import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 4496351235)))) (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 92918464454791)))))) (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 118482109704489460334379140))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452418818180) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221748859011) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 95118293049477))) (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 25840603750407))))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 120295719893927177397289094) (leaf 79724190736521)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114908697043081))) (.fork (leaf 114910844559501) (.fork (leaf 114910844559497) (leaf 120900256599719085723451528))))) (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980840614172431630340)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 117110136316053) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 122109330011296305306026116) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 30238650327047) (.fork (leaf 47830836371463) (leaf 47832447049751)))))) (.fork (.fork (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 100615582834823) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (leaf 31337759285257) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119309428007063)))) (.fork (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 119309428007049))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515)))) (.fork (.fork (leaf 10671579283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845)))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 1318945))) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 106113677893777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))))) (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88859811084653856798556166)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (.fork (leaf 26940786663461) (leaf 57727112241189))) (.fork (leaf 57727112241161) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))))) (.fork (.fork (.fork (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 33538124849165))) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884133) (leaf 130303739076749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 131404458746027))) (.fork (leaf 131403384971407) (.fork (leaf 105015105872015) (leaf 131403384938639)))) (.fork (.fork (leaf 131404458745999) (.fork (leaf 129968307114532419996565670) (leaf 1450033))) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737)))))) (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905)))) (.fork (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702859460773))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841255)) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135801968418983)))) (.fork (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 135802505322647))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 35737953443865) (.fork (leaf 106115288719541) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 125908377182341) (.fork (leaf 136616439954784637960077444) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 56630687883271))) (.fork (leaf 98531217785703672605851654) (.fork (leaf 127007486173319) (leaf 137220976660575446774595718))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 57729796874311)))) (.fork (.fork (leaf 44535120453641) (.fork (leaf 57729259986953) (leaf 57729796874309))) (.fork (leaf 44535120437257) (.fork (leaf 57729259970569) (leaf 57729796874249))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (leaf 51132458688525) (.fork (leaf 51132727140421) (leaf 59928820162629))) (.fork (leaf 44535388872717) (.fork (leaf 51132727140365) (leaf 59928551661581))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 1695823) (.fork (leaf 44535523139655) (leaf 52232238784587))) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131406606491847) (leaf 131405532684431)))) (.fork (.fork (leaf 131406606491791) (.fork (leaf 139639713815582235803861190) (leaf 1712209))) (.fork (leaf 44535523156041) (.fork (leaf 101553901350691461298454544) (leaf 132506252353743))))) (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 51132995624981)))))) (.fork (.fork (.fork (.fork (leaf 64327135158341) (leaf 46734814781461)) (.fork (leaf 64327135158293) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))) (.fork (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))) (.fork (leaf 65427317907539) (.fork (leaf 65426781003847) (leaf 47834326425623)))) (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 1777753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 142661511833270045606740120))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 1810525) (leaf 68725718556749)))))) (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470702081848601379020))) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))))) (.fork (.fork (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664121374))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113))) (.fork (leaf 123709890961617) (.fork (leaf 141302345441489) (leaf 145080544100153216969932960)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))))) (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 57731139264549) (.fork (leaf 59930162520101) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 57731273269289) (leaf 57731139051561)))))) (.fork (.fork (.fork (.fork (leaf 108807751488355205487820872) (leaf 108807751488355205487820840)) (.fork (leaf 108807751488355205487591464) (.fork (leaf 108807751488355205353373736) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 147497805479605312215908520))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826438291503) (leaf 61029808201775))) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))))) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 140203773452495) (leaf 149311194236051052899713198))) (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 132507192107217))))) (.fork (.fork (.fork (leaf 132507057856721) (.fork (leaf 132507057660081) (leaf 132506789224625))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))))) (.fork (.fork (.fork (leaf 112434528969722038816768052) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423)))))) (.fork (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672183)) (.fork (leaf 136905775440055) (.fork (leaf 151729562420147570182111414) (leaf 136905775554793)))) (.fork (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 136905775325369))) (.fork (leaf 136905641238745) (.fork (leaf 136905641107641) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8389615723))) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))) (.fork (.fork (.fork (leaf 17114816747) (.fork (leaf 16846315755) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825015))) (.fork (leaf 70927023825007) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358904001) (leaf 141304358772929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4309255))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4325663) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4309295) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151)))))) (.fork (.fork (.fork (.fork (leaf 4325687) (leaf 4358455)) (.fork (leaf 4243773) (.fork (leaf 4292929) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227409))) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4276563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4342103) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4260191) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4309353))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211067) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4596271))) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4424073)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (.fork (leaf 4538767) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4424093)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4571565) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4522431))))) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4424153) (leaf 4522457))))) (.fork (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))))) (.fork (.fork (.fork (leaf 4588013) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4555247) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565)))))) (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040))))))) (.fork (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 1531915) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 1794059) (leaf 1794187)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))) (.fork (.fork (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))))) (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (.fork (leaf 13825064979) (leaf 13825630286))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 10201292824)))))) (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))))) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))))) (.fork (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 95669054717996)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 113261241024556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 11677425710))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286))))) (.fork (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 131953073193006))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 12080341044)))))) (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206))))) (.fork (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))))) (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))))) (.fork (.fork (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 14227824724) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29d10ae18270c5a52171b191482bac3b36202904044b4a65c520809130485e6c3ed615eb0ba382d1c67a12e298fa88e2241892176b1bb88302264530c010e8d85c6c3ed60aeb0bb58766c108215310604480a63a420c009fe4c5e545f930b0d0faa822d24f9315c313688270a579308830aae4cf262f2a16be91e4c20043a9608cb0a9982acc12661e0b0f8087a847d930ae905cc4bb263a36310919c449b26118e39009d64cc12446922e0915c482ffc2ffe1f7f047f898243ed617471c808ce245be21f510bad831243dd60b9b05f848d263c3a0bff0bff88224720229890fbf823fc671238890bb5827ac3ed615eb0aad8281c4fa209590f2c8570c13861ddd0b5e8557260931e8705c38b1c43ed615eb0bb58226c71112b8994c48f42267131d1b0b8d8f6263ed60aeb0bfd82d6c5be13989845683022531320891c808a2243ed6176b1c4485c6c3e360aeb0f758766c3bf608ad1a44c30242c920a1c9c44ccc24180128898e8d87bec71412089860085d1c118e1f6b05758746c39d633098fa88748444813d0984568202413361f6b0ba38e404421131099bd08e4024213080916188766a5c1317fb1b04c7dac4c131d1b04cd881c254130a070af5827ac7c813c098ec88210258130a09049985ccc2a661f33061587dcc3a9a086d04444dfc618020c750f2c825642b861e8305348cdc25be327d10f2c8e10412b139f19f68857ea53e31d1b0b8d887c63ed60aeb0bb585fec16b63af18600878743cb209590a8c824642aba156904204e3c63ba216f09478c5a8461e315b10578483c63cb23c4104ac4bdc63e6614aa9bb8c7dac133527718b0c8799276e31f1515b8c774c13d9337185908210246e315190aae4f5c63ea21d9b057585c6a4ae30bff10b8879e42af21cce90b8c2ffc3ffe089704bc8279a4ce315c304e18240c13061cf5050687ed258e3158705c382bac2bd61d9b044d881c67e220bf09fd8c587413c61d330e5982ccc1566092b0555827343f861c9c9ad8c26946d6125b1840085874116a14b50fde876843d4224609b58c5f343c56152b0a9982acc3a960c4b045a852d4153208849c58c7d44163630b18a758216c3a913f3185ae872725e6309d30adc4dcc6111627318a998202a76631ef5045a87b2c16660b4a9e98c30043a36171b0f8d87dac15d61eeb054d8766c3bf60a1d0b2488e442fe12a318bac820e264631e710bf8488c62b6a17bb1618c2bac2e3615fb1fe04e0c6183a28318afd877ec15d61eeb0ecd87c6c682127d18f0e855f429fa155c99e8c787471a215e29ee8c7a4c5ba31f030aae4d7463d2625d18ae987c5273a31e110fa84a7467aa21e1c98e8c7ba4144121d18a99878aa7da30aeb0ecd4bb463f2609dd0f4149b463c3a15e30e8d85c6c3ed60aeb0ba38551c138a38d19ba885574397a08430a718bd463f261e929ba8c78742bc609dd0f818538c46a30ad30f494f5463efa222096a8c2af42e420c3492a8c30043c3a09c30eda82af42e420841061a8958411d53a518af88a94614921f149928c7ce472420b0a9e28c746c3d7634519c2887d4248a3172105da4e14618021e1d063a82b0416aa2f918aee85b742b8527918bda82ed42bba0abd0aae48e463a421e709ec8c30043c3a17ff04ca876543abe389105cf85e5418be152d060e827ec3bf614eb0f7582dec3e361f5106248cf8271231f2d0ada830747bc217ba9f88c31243ea12f118bff87f7c138a17950b5f82cb474221f6b04bd8763416620c090acd8766c29d60aeb05bd85c6c6542174c9d08c266c54230b3106044c8462ff61f6b0e8d8266c68231f510624830227023152d060e87bec13f61f6b0a75825ec16f61d8d05988cf863cda174c91f0c551c7bc30aeb0afd4b7862bc62ae10b898e58415a609c50f7e852b42f6a16e30fdd87bac3a8d2ae18af1827143dfa14ad0bda8570c17761fbb0fb587bac2e8e1d470f4987e4c3dc527618a9982c2a76c317fb040387dac15d61efb1790820726ac31ea10f804958629d61dba9cb0c787418ea1ec304e18b90415ba17fb0fb58746c160e1f510a8887a0a78c31ec304e182b743d0524618f808727450c31cb3055982aaa40c31d590b6c4fe862bc63bc115504de863ed6174693d0c32242a921f1505328594247430a410ea64f6861772173896d0c57a43e0135a1850487c7c10fe088894d0c78742bc60a030b0187b0a5d430b870af58252411361f509550c746c654309490fa848a8614120bff0e4f859fc111124a18f368287271431f5104568bf0261430c010bd08798410812f218af18231c49812721850e8570c1386332185298274c3d253d218ee987c525a431f8305064d4862d521ed89290c2bac16b539218a998222a52430a0905f78797c11113e218fa3853ac15f609c904f64e88613962a218a998752a64431f550ffa488863cfa155c9e10c72cc3e012c21850487ffc3fce151704444a0862ff61f6b0e8d8ff063ea22fc184a4828726f831f95046a8cf0277831f6b15e0c5d1c3d2533c1850485874738208890fdf825fc393939c18b0e85c7c2d3e1c9c90e0c7874758208350621822f413853ac1863a821d4718222c18af1820742a1a16431260c25b43d2538c18af182bb43d260aa504b68287413e21e510ea44ed0614121e9f0abf8222246830a0905ef8207c1111354185048287c2a7e088894a0c28243bde0a5f04444f90654821f509720c787411fa097d0aae4e906161a1cb49520c30042f2222418f088210278830c010fa882c84398208409c20c30043c3a176b0bfd8d60410821cc10ab487d442aba089b0b5e8f6062bd60b8704e14d60616420c0092c0c30043c3a09190a8c821042aba2e8184f5857ac140d26818fb58746a75030c01045d82aec3ed61eeb0bb587c6c3ea20b9104888210261030801050482ffc393e14df0b3f8ec063e0208891980c5ccc46031f330fb94f406141217ff0e8f82efc111139018af182ffc2ffe22010fbf823fc39fe0b1f0bdf85f4c10661e929100c578c17fe1fd30619878cc3bfe0a9f0f3f85bfc3d25) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d49041c85d6429722fa491eac2004180217ff0bfd8201c140e1f6b0575857ac2db61cdb04f5884942c421fdf0420831043e8208390bac83144167e0b0d1daa883567caa1f01046a824cc544216b49daac25946d321d4b18ca87d2a7aab1f2b0a55854cc3e661e730fb982bc415623d009f2ac20042c3a3f650f80824cc3966153305598752c155638d89a2ac58742ffe15e9057487274115e1f2b04a1854cc167e1d4b124a4ae5610022da504b248e5612ca1fb90e548a2542f32080b0b058c6562a6614b305b9875cc4c49369584b285ffc3fc215110617858943f721ca91eb485e62492b0b0d1b4c4e256294a1e38944ac25942c4a1fb90e548e5925e2b08010600825942c3a17ff0bfd8281c3ed615eb0e8d827ac3ea21fe10a8887844185e08410b1287ee4395215c105c88e594115e09a10f80824cc3966153305598202c16160aab04cc82f642dd21d030e4e4cf96100216a10ad087c025bcb15e31dcc8790c3d2539e593c88787253cb0c0104fe87b145f8a09c30ae18bb243ea21e11042082c843cb2155b0bad87dac3dd617fb0ba38751c67a13f6584b287f4410aa1eb50ea587d2c2a6614b31eb2c2dcc3ae63d0112b2c2f242de139658400825942f32080b06058582c2a660b330a59824cc16e6168b0ec5875cc3e023d010fe882f2429f21f710b5882de25f4b080104b285ffc7d4a0c2f0fdc872a42f322da584058582c2a6614b3049982dcc3ae636249f52c78742bc60bff0bff820e43c721759045c82ae414a60883049c831443d26155d059f8554c107a08630ede82c3417a6175505b685ad43a96153304e587eac5a4129258ec682332624b16210b7048496180208610ab0821026c4b1f011312cf404744b0ab11512c2f2415e1322584b98889616661d8a9e12c30043f420961042049096138a20250f438e8e46091202597e28c28441512fc58bb5873ac13d61f6b0575857ac3c8e08c705038e2a26b8b1511041c497162bc62ec50ed68575c143a09c519fc4bb162bc630c51ffc8c2842ed61ceb0fb582bac3df61e87060e82874534236389862c30042da21ed1061b8ed14138a1ff09da2c8ee42bc52b4586008afe4730a16d10f68827442b121d89061b85a0413120a570fa287fc413361d9b0fb582bac2c36093b0ba3872ec2bf61587060e82874570a15e30bc287c542da61e530f494ae162bc61dd30bd287a4c2ca20a53048687b0a730b0c010af189014760a08250612875bc3e8a1f15045d872ec15761f6b057587bac2ed61d9b0f8d8c2843ea20c090404853044e0b0a7104204ec167ff208e10bd08c2842ed608eb0e7587dac29d60aeb0fcd822ec3df61e870f0d876ec3cf60a7b046382874534221c1163c8bc82480b15e30ed6853bc143a1f4519fc4ffe644723bb9050e87d1477f30949177c4afe63c0a2af899fcc30043df615fb0efd87dac15d61eeb0bb58766c3e3630a1103c4bbe67ae234889b7cc578c3ca6085304024abe6180223790b6887b442b121d89061b827143fe2099b0ecd85e6c3ed60aeb0af585fec2e8e1587125448de62bc63bb9185085dac39d609eb0fb582bac2bd608bb0f7d87a1c3c8e08c705038307453420bad1a3c4b1e6138a27a09a3cc2714715238798af182094184a1f14903cc302410121f510a6089ee63a4208409ddcc322441712bb98fb08e862677316b90b2848ee613361d9b0fb582bac2e8e15fb0ac389c84183921b98f0e831d45f221d549b5cc787418ea0a1d04fd853ac13760b7b0fa685d3449730bdd0eaa4e2e615d62f20945ccba8453423fa0905cc88e47e730a1d04a48c8e26e730c01053082d8410812b398af185dac39d609eb0fb582bac2bd61efb0f438281c183a0a1d17208d8e65e4209d304e14e8e63ed6176b18504c8e67a621f50911cc7bec2bf61dfb0fb582bac3dd6176b0ecd87c6c614238891f8885fc24fb316250fdc872a42f32080b0605854cc1666090b0b858a7663ab21ed898ecc587410160c0b0a9982ccc3e561ecb0e4e87e543de922d98f0e852f42e312cd98f5a8da6410aa1f009c6cc7ad451b31f950e4e4c36629d60afb04f64fd661442395904054dd6613521c9c93acc8c0429553b59844d857ac170d33598f7487a8429aa369905108752c72b3153304d94a5662daa1c9c98acc20042c3a1ee904f4891826cb3153304994996610160c0b0a9982ccc1216170b10304b16670b21f009a2cc20443a8124599d108283270b30a090f548b6643b4208110ecc8de661112279994748202a77331e1d04e18570c14862dd09ecccb90417692d998f54821543b421d99198c8750263330b330f59486663e023e99842a876843d6936998f5089a6629aa16b49d4cc2004161a1f5517e48fda42d692c9985758201a693309c3124cc570c71330c83044187a4c1086155c9f8cc73a43d4a1f389b8cc9cc42f1527198fb587bea76331d410bcc8cc6667521eb2918cc2dcc11113d1984fd857ec3bf614eb057587bac137617bb0f8d8761c68a217b4930cc7dac2ed53a198af187ffc104a0c250acf8205c149e16c51c0cc7c54503308bb1ec4872ea40331de904424ffa64fa2376897f4c2bac2b0d37e98e54826624fd3090d04e14efa63dd2087105104cfa61002080b0f05854cc1566093304658a5a43e0131e98b628eb2243d3168904e2885a25dd325b10e4e8752c2a661f2a9574c7ccc65d31f73044448ba63c3a15e3063a827b42e2609d31e304a3a62a660b729874c782c156608ca9fb4c21546ac12f6995d482f626ed31e1d0af18570c13860c430b218f7427ad30bd916b4caea4181535698ed087aa414621d4094b4c7a8415aa0ab490b4c22b473513e698fb5873ec13d936698a8685c8414a20835053287af417a53c698f0e8578c4fa215c304e18310c2aba1f030eee87a4c12b217470fb58556a57530b330b854cea616660c0a91d4c9f443cb23af113b84d6a65e42154912e84e6a62ffe1fff0e7f82c5c3ea2304913048b82418921f6b05f885d1c2f3639010af5892a6168e38a994e88570c67a209c29054cc8447e53) (ReplayFast.packedGroup 6 0x154714e885b8a44c70843043185b0c2dc6158705758551a50c715e314e885b8c7f470ad30b614be8e2bc615110a5282cc4634630a106048266c2b361f6b0a7585d1c10b62aa298d1c578c2ed61ceb0fb582bac3f3608c71551c75242ada1e929151c5b6c3db61f6b0a7585dac2b362c229451c5ffc145a3723063b4fc8e2f3615eb05a34dc8e2bc615110a52890945b8630230fb58266c14b616db0bc38791c6846389506418230c3d261ee304638568c15d60b310e758b08e61420c089a11c30043ed21f410b6083022604715e30bff8236c2ff6174714e887a4c190626c30f718728c44852dc38af18220c3efa38c30fb58236c2e8e1e930a5187b8c4d8709470aa3853ac15d61edb0ac3858e42d860ab90bac4e30e3c3a16db0f238e2542fba1ee297a1c5ee439d20b9893a1c25942c3a16250fdc872a4785a3c43132c8782c18221f7505598d10c11961c9d046a8e9024c871ea9042a8750254871ee30b518890e105a16be9e21c9f6412c92c439b2c87c02688708010f9582aac2a660ab30ea5872cc748214d50f8049e0e14ca1e929dc1c5ffc5f9a0c7706148f5743a1a0c8d0f4682cfc3fbe30dd1e16830bc4dba2e2d0ea582d2c2a660b3305b98272c3e560a6b0bd987b2c3d560a090b0e878742ffe0c8905c485444294a088915fe8c2843cc2176b0e75827ac3ed60aeb0af58296c2db608bb0f438736c118e0a071c808fcf43c7216390a5487da42eb21d990eae87b74393a16c304f4872e470392bfd8b0e85ffc146628fd15de8260c3e863a0d0e4e8fdd411aa08af0f218278c2bc61711055c828342c7214ed0b6d82c4c3ed6099315e04a3f610020c010b0e87ffc2ff61ffb050387dac29d615eb05f587e6c2db608bb0f0d827ac4bba1f010b0885704108216510a98875242f5a207d048187bd4172a1f9504e087274295215e90ecc481f62ffe1e390b1c852a4297238bd0ecc4aef6100217ff145e87a1c130e1d870fb5853ac3dd6176b046d85d1c3db60abb1f9e878e42c7214a90bac897743b3214b90f808e2f63dd2381c945ecf8f47e7a35dc905ec2bac39753f3d8b0e8787413c615e304818220c1906155d0f49820f42aa61c9d0589826a43f2a15230e6e4f8f610020c010b0e878743ffe1747046387dac15d61f9b0e75897743e0216110ae0821042a621d490bd68d774120608830f7a855743f2a083d0e4e4d77653a216c292eec300412ca17ff062087aa41082179905c88e0324dbb161d0499872cc2a660ab30ea582aac69bb1eb50b5a87e5411aa1c9c986ec202c3c1615330559824cc11962e2c9daec300418921e11138282fc27abb301d132e8545472021747046387dac15d61ceb18508d97641122608932ec909460ba239d1a9a87a1c170e1f6b0af585dac113630a119ce4c1762ff60a07139687dac2bd617a10e8d827ac673b388910f448e766c3a319d05c38c1242bd61ef1044d887a2633b1e1d0af185ffc7c3a1f510e8d82c6c3ed614eb0ba387b6c5e3a0c2f124c878742e7a17430aae87b7471292f1d8400825942c4a1fb90e548f0b410160c0b0a9982ccc1266170b0f80830445c3a0bd89f0ecda545c3b090314964d87661421df10bb5873ac3ed60aeb0f438791c118e38a8920ec21543d69381d8e7787d143e29301d8ae08fdb44e5a35ed185085dac39d61f6b057587a1c118e39011a9a4d7b653da1f6b14e88f3b253db0c010e8d87a1c3ea21e111b4a8210412061ceb0f6182bac4d913ced860085dac2e8e08411c808784413863b590fa84fdb62c3a17ff04c182e244e5a306d1e168c4b4741a0c2f04578544412860b3f14e88ea34393a1f2b0a998752c492a1fdf047087d443a36089b0fb5857ac2e8e0b8715864c1b6141209650b0e878742ffe080b0a99826cc16e6088b0f9582224595a155d0eae872742bd232ad059f8250c115e17b90ad287c443e7132ad844885754795b17b105104b2b612ca17ff05218310c115e0b3f0bdc82ba4192215a50f9c49cb6180217fb050387dac2bd61d1b04f582104614239d09c96c76941625292d94e88570a625b09650bdc8fb227c5b09110fa84b8b6100217ff0e86832343d1a0b3f166c87f7a785b09650fdc872a42f31242d85048259429562e8d1e26480b62e8e1f6b0b6d4bf36100209650b0e85ffc17121fc911ca830bc2a2214a5123a8eed46fea330d0fef8b904471a3c4d17268e834393a2f4d0f80824cc2e6615330f99879cc3ee63d011066c2f243d620af097a6c25943d521fd10bcc876642bca14e504f485bc43ce609731ca6c54cc1666168b0ec58f93616f214f89726c25941016160b15ca854cc29661fd11eb24f136100209650f95852ac155615330f9982acc3ce61f730e598f4043e020bc90fe885bc2471b08010504825942c3a0a0115ca8e834751a1c9d0a558ba367aaa1f3305e48cba2751b1e1d0bff820f42bd23f750aae87664115e08830a548e2542db61edb0fb5853ac2e8e09871586ce4045bc9330d8400825942ffe280d05008ae54741a345505cc85ee4115e0943059f82c3476a93a0d84b2878742ffe1d5d04d4855742f320a431c06c5ee4115d280d8f0e8c9d44fea155d0eae89dd26feb23d5178a49fd6100209650bff88bd42a66093305b987c047a021fd11fb282f24161a16f1059f875cc128614b304578582c7ee922f58bff8202c3a963f7504578250c167e0b0d046a85ad27eeb09650bdc85ba4173127758400825942c3a17ff1f2a87274161a1f2b055582cfc2a660ab304a18202c396608af0f8085ee43d521798993ac5ffc107a0c431f2a82c34167d2475840085ffc3a1a0c8d0f4682cfc3fbe3b551fb288352776b0c010f0e85ffc766a39010ba38231c298e1f6b057587bac3a3616db0e758201c15b61f511092858843fbe08410fa08e254107208830bac8557418a2083d059f82c3476aa3e549d9ac94d45e2a1f51044d857ac170e353594e88270a4a6b0c010bff88f5453a209c30f438261c3ed614eb0bb58236c3c0e17470f638216c3db621250fef85c442c420841062085d043e82))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e1b05ed854ec39b608c7041d827ac50b61e771f2d8cb6c3ea21d0d0446822fc67363ebb0f8a87c94294a15490552859bc2ef208e905ac87a4c11020c410b2887c04610215b9049982f2415a609d30a9982e143fda1e730f77824b42d6209bf10ddc30c429e13ebb8af187f946a76333b179d8738c59761e6d04298568a59770c010af1875243fda16c10ee9852c439461e92979dc3004125a0bed0ea485b042961333b8600879a410821d21109d4d4ee2bc61ed30f318bc8412a61e92909dc2ffc77b61ce3049682fb4137e1d490bca8bf242ba209f90ea587d2c3f0a15330a5987bbc12661d730ed88cf9439e13bdb840082ffc3c460bf904d187524137e17ad0bca8bf243a960b4b0a9982ccc12660a2b0f80820c43a9932db86008730418921e490a88825243e2a08e917ad82d8c3cc6335a97adc578c100a09530fbc8ad6e10ca1e9299adc578c3fda1ce30ee982a8c3d25255b8af182194150a1e930551820127cb709650af182ffc3a8a09450b3787bbc3e4a1f1504328bc843d260aa304a94a16e115a369a982dc7cac1556153305598752c3966329a9dcdc53ac3e8d2b9b95c583002673709650a6a85a842d6a1d4b0fa5854cc29660b730eb98e89445412e9b85be855726d370c010604820242d8227b8994dc20043e0233e5120e4b26e2a2216389a4dc78747ed6261b0ea88f0943f42176b0475873ac13d63e730fb5853ac15d615eb0b6d876ec120e1cdb050385d642aba08390fcc87f543b79261b957585b0c403609590aad8756c78e61f6b0a758236c3db617591ae24806e18020c751ef58220414d21e83058387dac2c3616509ef5c300477160c010f0e879642ab61f6b0bb585fec3c0e08410aae85c843b792aeb8f0e87a1c2b0e1f6b05758586c2ff60b5b0aae879643a3216509fb5c7874153a2a6b12b5825643bba17dd0b618561c15d6356b8aa38538a4ad71e1d05ad85d6c15d61eeb0ac38751c2d8609dd0a714e9ae2966084a9535c7874784a1fa10bb5823ac3ed614eb0aad87a1c12b616c30f8c8777414b137ab847c827f45d553bab8600825443b221f91042085d6414d20a3892d5c300417e21d210b28856e414321e709755caaac6b163d0a9355c75cc29661f4a9555c97cc40561f150aa8878742bc625cb1d9587dac2ab61e870f23825643bba17dd1ae54ecae3c3a176b04bd890ac3ab60b5b0bad853ac15d61eeb05bd8561c3ef61d47052485524609616c304ee857743dc61d8d0a66872b248570c0104ac879642ad233709015c78742bc61cbb055d8eecc15d61eeb0eee85f742a8e1d871ae5cfe8c29c525cb860087874459609590f2c877742ad22acb0fb587a1c5f152acb860085dac66e122cb8600878742ab61d5b05ad85d6c3ed614eb057587bac2ed6161b0bf58561c17360c890f248292417e21d210420859442ad21e4304e0857742d852e4b8f21828643cb2155b0fb58236c3bb63c4b85ac856e258970c890b284d12e2a6623189225c2cf43a96153304d54c12e2bc60ad312454fe2e29661d7297c5c5b0c19121e431dc5c2c84571708410b28823ac29d61e1a96c5c76c41109358b8b348220c611609590aad8756c16b61f6b0a7582bac11b61edb0ac385b0c3c86175904a8828e2491716e30a7185a8c3959308b8ea88f0942ed61ceb0fb582bac2db61e870e6d8ab8c14713d0b98858f0946a17176b0fb5822ec521714a50f8a4c42e18021e1d13f987dac2ab608bb0f43825643cb21f150534896042fb216c30f218210c1642155d0f8c87fec29d6095a93f9c52943e2a1cbb1dd982bac14d20b5b1b39879624be70c010f0e8f1cc7ce63c2504ac8796441e61f6b0b0d85fec3d8e36730aae82204108609bd0f0c82f4c139216509079c30043c3a0c75052d82c1c3d0e08e90f41822042d860c890f218210c2ca2155d18b9c786c29d61ffa9f39c787418ea39b29b39c30043c3a176b0bfd821043a32155c9e39c787418ea155b0ead82d6c3ed614eb057585fec2e0e1587135949ece78120c009dd9c22ec39761f6b057585dac16b63c2504ac496ce4a421cba9cd9c5dac13d61f6b0af582c1c3d0e0a071359c7a0c2aba08430b614cace100209650f95852ac155615330f9982acc16161d4b0a85872cc296a14d50f808304466670bd90eec82ee43ab12d338b0e82ffc393a0c7d0f95854cc2b55213384b287ee42d5217989b19c20041412150304918ecc439ba1d4d0b2085e242c61243385968a0ca7067179511e94a0ce2d7e30338bca87d5447a53fd38a99879ca5fa709650bff821bc2a8a255295e9c20043b42356091e9cbba42c393dd38f9287c525ba70a0904b282e8443a608890b588a89243a7080104b285f2415e216f104d8877443e0132d38f0e8578c3d0e1e470b7187b8c15a609dd0b614c34e3c3a176b04f587dac2bd61e4705038d98a56a7158d05e64cd4e3ed623538bfd8a7427aa717ff05968cf245f9125538bff8ee0c10dd295397a18259262a717ff17e6821ba7ca709650fdc85e64173216a905548c56264a71f15105e8e98a78a71f41041c4b14e3ffe2313174983074143a0aed0bd6879b42a7e0bb7049f876c42f2a0c310e78879cc12e6153305998532c2f661ecb0fda858442de92e938f0e87bec3bf61f6b0f7585fec3b0e155d14e88210c13852493845d872ec157630938fb582bac3dd617fb0ba38551c3b0e38a89589c2244176229129189cc28477713d13844882ec41441351385c8821024a271dbd0aae4e44e4dba1f009489c2004126609b30f808535463a13613858987c042cd62a138f9985cca64271e1d0bff8a28c2a2214a511718d78c3ed608db0bfd8a74444c6155d19f182bac2a8e2a4299f1c276c397616391e7187c526bc716db045d87a1c3c8e16390f8a8a18c14ca08070bac82bac39b52ae38b618790c2eb122e384418b38a79c70a650bac4b38e2bc617ff0516820b418ee16bf121282cc41186256306048c2842ed61f6b045d8791c3e2a1ed30b714958e3c3a099b0bcd87dac2bd617fb05a38d98e2aba08630b714e98e100e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf10b788774417a21f890bc487c043f8233ee9e0fc200412ca161d18968fdd42f723f6f0f804807e3a36171b044d87dac15d615eb15774afbe2b621f0099f7c25942c3a0b990ecc87ee410d21f950a6e87bd263df1d1b0b8d8226c3ed60aeb0af585fec55df17470aa382e1c71513cef84008259429aa1ff505e087704173220ef8af282bc27edf17990ad4872726edf3699194d49dbe4dba1eb5042a889ba66df08cb11e482acc3b421e0b05cc495be3c3a15e30569872f41685216f862087c027cdf15691737c78642ab9366f8400828041552329b187485e6244df080111e48da643e01346f840087cac1556153305598752c39661f011b4c85354462e1f3695d7c2ffc2ffe15ff0ab3828dc2d1e0a9f0a6f879fc2dfe08ff1e17822fc631e161d05ff8a8bc161a163316178865c2ff61ffb04038281c3ed614eb0575857ac17d6099b0aad822ec3c36169b05ed8736c13d60c590f8a8529414920b8905ac878bc786e39370e818f63a545f31e71bfb8d05a445f305b0e4e4f0be111a3c0e9617c2ffc432e17fb0ffd87dac29d6155b0f0d831642d7233cf045f82234581d33cf84fa8e4da479f08010b0e82ffc2ffe25f70494827f42bfe1567051b82a7c29be1e7f057f85bfc11fe2a0f0e868223463ce08bf18c7858cc7a9e21970bfd87fec3ed614eb0aad8786c18b216b91c9b4f53e2c3a0bff10cb85fec3ff60807050387dac29d60aeb0af582fac1336155b045d8786c2d360bdb0e6d827ac18b21f150f928529414920b890b3782d643c5e3c371c9b82ea47b1f08d50a6a87ae4393a25ab182d879da631f21970f0e85fec3ff60807060387dac29d60aeb0f758556c11761efb04ad854ec150e09c70463820ec18b239010a5e87e443a8615e30564876443d9209c90f8c87c54741e1e930f29822943fda17790ab185e12741f0c6305e94a83e781e0c891bfb8865a781f21971607c5fec4d022a089207c7a1c170e1f6b0af585dac7fef089b1f204bfde2f260b129bfbcca5c57cd27f78af1831d42ca61e8299fbc200476621ef50a6a8b10c2d9525f785ff8c7dc13fa156698fbc787417fe17ff168b8c65c3a1a21970bfd87fec100e0a070fb5853ac15d615eb05f58266c2ab616db045d82c1c3c36169b04ad82f6c150e09c70e6d8231c13d60c591c80853a4297a38791d3b85efc131a1e7e9d3bc300417fe26570446826342bfe0a370b478727c29be167f057f85bfc117e2937159b82d243f221caf12db87e943e32088113d9496de3e2a0a2506008282412ca161d05ff82c847cae08410f178310417723f9705ec828441112308105b987dcc29aa15330f998752c295628d9045a4acde171239370b5c87c54294a0b590faa8f0da726f29e706004a4de180208d5176b82e244c6e14a5191b498de18020b591e1b8c8de3e2a16b914f34f0de10020c0104b282ffc3fca1e49052487c942cde0b21042085944188209c1050c87ae4172a1eef12d5822d42c8a1e770ea58ce6c58853ed7849987c025daf096504f18578c17fe0b490fc88750c395e1d830b8887b2413921f1505128f95c3c5e0bb9152b82f64161615330445826ac14d61f39059e876943b460b1305e98264c3d253e57863a8eeac394a0a82932bc2ffc2ffe2146952bc28241422088905b985dcc2a660b330ea58572c116a1e7504064fe5e1002161d058585c2c2a660b33049987cac16961f010e4e853543f2a08b494cbc529410713197934b8865e17fe369704fe85bfa6d2f2e9b0f0e49a5e622e0c009d4bccf944d32329a994bc30042ff60a070fb5857ac3a3609eb0fa88c25e17222240904bc5fec100e1f6b057587bec118e390114104cc5e66660964918bccf942d693d1793b082f625a2f0c0117738c79c6fce3417188bc5fec140e1f6b0af58746c2ab609eb0fa883164164222409e0bc2724582f2aa1040e4d05e3c3a0bff0aae89f442efa0a3e900bc578c3b5a0bad040e4df9e17fe16ff0afe830fa57cf0c010bfd87fec3ed614eb0aad8786c18b229e785908594263cf0bff04c685a34147d2ee785ff85ffc11fe15fd0fef4ab9e18021f510f088ee2a79cf1e1d0af182164614e0a0304fe8cd9a61cf1ff30645820643e712f67846a8760c48b208b49db3c27b476c12b678e648222266cf0bff0bff879fc11fe22a70f0e8578c18ea0b7d1bd3822b42aba17fb0fb58526c3f360b07183382a0c2d0609510b29831a45e75286784f687fb260cf0c750e8d82c1c514e1f509bd3c78742bc60c7505be855742ff61ffb0fb5853ac11761efb058382bec50420a83044685c4c2ca60a530ff68f91c13d922a7863a8e40418661747054187dac160d28a78fec85a0a614f2cc70fb585dac39f617fb0ba38e4045f8e25271193c2ffc2ffe1f7f13e8823fa4a4f0c010f0e82ffc778e1e69042085e443b222a270b7f8ba6a544f1e1d0af189f44131a1603044987b0c3b0e2ea10f75877ec13da081c97e3c2ffc14fe27d10f3f4ef1e3c3a3dc7174d4cf1e3fca1d4891e3c29945e413dc78600878742bc60bff0b0185bfc131a1ec304c382e1c29d615eb0b2d8226c3ea21cc10a88823a2598f0bff0bff8746c2936099b0fcd8296c187608bb0f5d875ec3df61e870bc38791c398e31470b7f87dfc3c66098d14d04c51e1912364690a3c27f411fd3e478f64858cc3e2936478600878742bc60bff0bff827f42ace0a370b4782a7c29be1e7f047f82e247ff60a3f177d87f34740e163305be8a21c2aba1fe50a5285524154a1ffb04038a08411d21fed0a7582bac111a08810f0d82f6c39b608c70b2882d645e621e929443c787417fe163305be87c542aba080706038281c15d61eeb0af58231c107609eb196d8d4ec50b61ce30f3b8b2ec2c5a26078f36826fa740f0bff063a879a43aaa20070f3b858b4137e09a30458879b4399920078e98830227ff71e1d0af185a342efa1f510aae8792412921ffb04038a82429d60aeb057d8231c72023b71040e4bbee10020c0104b2878742bc60bff0b1982df42aba1ffb04038301c140e14eb057587bac2bd6) (ReplayFast.packedGroup 6 0x1e17045f99f84afc21f6f046288a7c49261f150f6485e9410ca1f2f2408824b45f7e093ea408c578c183a0a1d179082bac100e154714e887b8c10a64a60abf0c94fc7ca567e1a97082eda8fc308010b0e82c344dba45e10ea58232c2a660ab30f958782cdbc3213305cc85e64393a0aa916d0517861002249510cc567862bc617a50f8a8c94c117616d31f345078617fe17ff0fff82f3c3eee0c2f0af3878bc2a5e1fcf058689b74c5c272e1845b94b86115a2b44b170cbdfc6ede1f4b0a59875cc9a414ce19e218740c4e8554e18fb5824eac9c32b5b0f8a51386111278e18be48e3c2b1c329a13470c787418ea3c60b870c586c3c361f6b0a7587e6c11d65160b7b0c787419061ec30ae185cf4e6c2165105a18546c2bd61686b9b0c26e415721f150b1c852ecbac314eb0f6d5b5862bc64e610b89827b439f60afb0fb5853ac3f3608eb38b0c2a94a2c3096d30b0c30042c421e5104209b9862e821d48a730c578c90c2746125308774c3e2a08bb0fb59098294c315e304f687a4c77360afaa130c578c39f617fb04f68274c6a6974618af187a1c3b0e1f6b0f75873ec15763b70a430c30043c3a15e30ff299a843d0e09870ac38761c3ed614eb057587bac2c360a9b0f2d8236c3bb617db049d873ec3f0e15470efd827b4294a15490f928274c2da60b59050e85de42c4216510b38856e42f0a1719116c82a7429c656a184968568acd430c010af185884294a1f253f9082c1c3ed6161b054d8796c11b61ddb0bed824ec39f616510b3882d642ef209ed04e985b4c138615b90bc288b62fe4315e3117488efc15f609d30a7587d1c3d25472185049d4849a4208892590c7dcc5426532185b987dcc2a661f330405852ac783d4d21906682592ea431e730eb9854cc296609330f958582c783d492186008578c2ed617fb0ba387a4c12da6141060085d0416821d49042d853ac130e09471c54528863c3a15e305118588c29261e9d05ce87c4c2aee72c10ff292704397e0c510b578b4fc2bde6dc10a758536c3db617070bac91f043ed60a9b0f2d824ecab8147c1860087fac3d0e31250600831d43e820b41041c824343d061ec2b6e0c5a6c12b6153b2ae0de7042ce20b190fc25e706180209210f1087e1293830b0d136e8ddbc3a961f4b0465854cc29660ab305b987cac3ae61e0b16e98f07c2bde17a50b575cb06a1821cbf058689b74c682376f049d8232c3ed60ab3045d8782c3e2a1f250a52825bc785a152ea860c3004de821f6b054d824ecf6816f41845d82c1c3d0e1f150a5282434477d7b41862885abc5a7e15ef0bc2878842ce1634184b282c344dba2f7f1bb782f243a961f4b0a99852cc16e61d7305788b74c396217850af7585062c420840a0a0c78742bc608ad060e87bec13f615fb0efd87dac29d60aeb0f7585fec190e17470b838551c74c61d8714e887b8c90820ac312b7872f42c86155d0a5187a4a90831e1d0af1831d45da16041840082824161a26dd0faa8ea643a960b4b0465854cc16660ab305b98242c11161f2b0b858782c11122f1f050887c0410aa389f055488f4c3a063316acc0d3a041801698185ff87ffc72021e3304638225c3cee0aeb0e758c2829d030c610eb082102ad0308ad159f59a0614120bff0fff879dc15ce0bb7058689b74a6023c250f9b8fbfc75316c818fff829147efe0b0d04e282b9c53fe08c504e282adc43fe09650bdc873a466de276eaf80c7dac3fd56f018ade820d29e030a071bb45dc0612ca094505a28213ca6023c24ad80cf0945d0227d0a580c2de439f173018aa387b8aa603176b0fb587a1c53422fc4ae80c200410da17d10478821242b6208110f805e40651e21f00ac80c2ffc3ffe6101044b87c343c2d610185ff82634111a08beaf00c2ffc3ffe09e704c68733aac030bff0fff859fc131a1516ad00c2ffc3ffe0ba1136e8ddbc3a961f4b0465854cc29660ab30fd98272c3e561fab0eb98782c783e3cef0b4887fd4181a08d50fc14fffe3d8a154e97ffcf8b4108137ff850482594126617330a9987ccc3ce61f73044485f2417a214f094ffc7b14138a1f3690ffc7e44296d3eff8ea582d2c3e9608cb0a9982ccc29660ab305b987cac17e61ecb0eb98782c11121f911a8f4fdfe138a0bb697bfc2c3465bd377f8fff8271415cd3b7f842a830443fa21da90e788b5fe3a82319904b9495fe15aa1de905108221474d61db29f3fc7bec637e1dfa9b3fc587412661cb30a9982acc10160aab1fba8d1fe42661c9c923fc22b415cd387f84008587412661f2b14ac87c025f7f179519df89efe10620c1105548ec62677f23c9179f48efe3c3a09c30f6182b744fed25bf841a85432737f1cf11fc58582a637f1f6b0f7585fec2e8e1d871ff449afe2bc61e931e348cafe593208c6915fc20043ffe1f010f48874cc16660872945fc2b54625a0ae90ad88fd625e7f08010b0e8cfa4667d3b3f84968acfe453e0c1c999fca5a47eea213312304b4fe1742353f94a9894fe1016160b0a99852cc12660b730eb98b74a6c7f086d0be882122747f09590f2c825a43cd225809e1fc5d1c118e1f6b05758556c39d608071d78480fe3e2a1f6b045d4bf7e2eda1cd29befc22b43ced27df857e8f39c575e23ce99efc7dac3dd6176b0bfd85d6c75e125df8ba38231c3ed60aeb0aad8791c100e16e3152f87b8a75bf25b30f8a4ab7e2946155c996fc20041412096505d082d144dba376f0ea582d2c3e9608cb0a9982ccc29660ab305b982fcc3d961d730f058847c1111255f8be885bc272bf15e30bfd8201c3ed60aeb045d8231c3e2a0c530f494a97e3c3a095919cf8796278bf1e1d04cd82e6c2f361f6b0f75857ac2ff6175b05a3825643cb216e30f718ce7e137a17dd0aae4f67e3c3a099b0bcd87dac2bd617fb05a3855742d461ee2974fc74cc11660b330a59824ac10562b52914fc7bec2bf630930efd4d27e3df621f10afd4e27e3b0616e90e9c8566415521558978fc587415d20c910acc854e43e7215590ec185aa43939351f84008282412ca3c1f0a5b8847e2f92)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c9cb1d4c734c162543a98fda828242c3a09e30bff873548f621c9d0e81873742dea1f890ec9829b2e353080105048259413c61f2b0455852ace3621533059987ccc3d421e73040582c2c13e61f730a85859ac1732312d061087f0417821d59055a85ad42f2a1d7505ba8576439ca15650a928749415e27ff12b9482224162608ed0e6455ca617fe1fff0e878797cc3a15b2985048278c17fe1fff321482ab43d5a09ad0e878547c3cbe087f0b3f8545ca5c21fb705d0988a4dc5149298f7d877ec3ed61eeb0bfd85d1c3b0e47f0b714dc0242f2a0abf2914854cc10163c2d1f2987ebc11de72298ba290942a4535c290400588a6125a0abf0bca9c022b85309330f15930a63e0274298ad882b542b9964298af187ffcc9924ab1276487284f39257c90efb8283c161e0a8f0f7382714115a5dc8abe4def2412be47c9845693fc2f79315e30fff822b4d7e273890fcf8237c142e09c52ee4d37443ed617471c1882bb43d26096d36e85e72617fe1fff043b87adc2e6e15b70b3b879dc15ce169720f89cb229d93161d0f5a85ad43f2a1c9d1c3f874f42a66080b05cc5cb268d6209330b99854cc3e66080b05858542cdaa242513f985932617fe1fff3a448728417422bd3059a824d412661d330b99854cc16661f33040582c2c2d56092b0a85859acdd126bf134a4821dc2e6e15b70b3b879dc15ce0bb736a888a7c183a0a1d3ca4c2bb412da28b8b4a4c587413c615e30fff92924e7121f9f04af8237c142e09c526e8884243ed61cb10ba39a12470614a498b0e8278c2bc61fff050782c3c151e1ee704e29374442121f6b0e5885d1cbbe2684985b682bb42f9a1e930ed18264c12da0b13050e82e8c2bf61c9d05758740c2d5215470e6e8788c39c5738985ff87ffcf7e24ff13544966243e2e089704e288a7cad020a1d05769cb42b3130bff15a285bfc138a33f9060e8287415da096d1fd05ba26115a1fff043b87adc2e6e15b7057385a5cf8e16a8985ff87ffc3c2e2b45045f58a263df61dfb0fb587bac2ed61f1b1f205d22610020a090b0e95dc4e0121f950bca855d43aea0b750b1a87274b412080b0605854cc1666093304d982dcc121617cb0f15826ac14d60a73057985c2c18d6156b0f80856342bd26909044485ec4144214c90ae65a42612ca09e30a9282f642bb21ca90eac878c41146084905f285e4c16260ba30ac182cf2b413080105048587417323e530af4854f43e022e9f0e99822cc166614b30b39824ac10560c710ac682324139970098b0e82ad467d21cd51a3f5ffc6115a092d0bdb5bfc6744a0964a7f8c2ffc3ffe1e7f15a28745a8fe329d11bb45efc63ffe40d10e735afc617fe1fff0efb87fbc153e081715a287adabbe31fff0f7385cdc138a3830aaf8c20042c3a1d4b0465854cc156609330f958782c57a66de0a0f8c20041412096533589f1c417425cf12bb887cac295671b10a9987ccc3ce6080b0fb990bc617321fc137b8573c614120855060882aa42f32080b06058582c2a660b330a5982dcc3d661d730ea087744bee34d2104445bdc615e24f7185e4935c2eee3093112b255dc610020a0904b29d5c41016160b0a99852cc12660b730eb987c049a4228f126b8c5f241111757184008282412ca161d109982e64393a15e90e6a854f47eea1f01055a824cc2e6617950eba82dd42a661f33174f82c2c3ee6150b0f5887564111242718a9285762f8e3080105ff859dc3cee0bb71607824b42f6e179514b49c6c48f621f0119f4824cc2e6615330f9982c2c2a166d5129808807c7c8147b18b0e8768418220aa9055a85e6439aa080b0605872742a660b330e818532c3d661ecb0f55873743f6a1d410b2685bd2e36308010f9582aac2a660ab30405872cc57a61f01055485e62cd633e99225851ac610022bd30f8082b542d694ab184008587417421eb50b5a87e5470fe1533040582e643a7a0c211117512c62c3a092d3f9882e843d6a16b50fca82b5439aa222ebf98c58743c3a0bff0b3b879dc176e17b7160785e5453a208b50f5a8cfa439aa2bd3049985ccc396615330f9982acc1616150b05559b544393a53010eae8f9042aba089b06218f602fc630bff0fff91f8439420ba115e9824cc3a6608b30e59854cc166614b305598202c3a96092b041582aace06208ad043b87adc2cee1e77057385cdc2b6e6150b818c7ffc97a25ed10e8787b9c2e6e09c51084872c43eaa2fc90bca8e0c42b1a0b6d0ae652f4618021e1d0fff87a543cbe0a172ae8856dadba32831050e5374613361efb1a44557463eaa2fc90bca827142b1a21090e588573416da3d90b0e8c59fc2a2e2b450fdb57b4617fe1fff31688205c3a2e1f17044b8ddfc5f92179521288245ae5a32f211f688d222c5a30bff2068933443cfe2b45043b5334617fe70d10f3b82ffc5f92179504e2826fc67f224a0b868cad143d6e167730a85034617fe163715a285a5adea315e30f7d827ec3bf60bfb0fb5853ac3dd615eb0ba385c1c3b0e16bb0f49963843e4a25d0b6a8c2594118a0ac5055b872dc3952162504cc873a462b21d590e8187b62c2a36e510456824b47f9217b6b728c5874568a2fc90fca85e54393a17b7212882314158a0ab70e5b827a46fd14251914f89282f8a308010504825942c3a0bff0bff87ffc86224e9105e787ddc3a4e0c2f0af3878bc2a5e1fcf0b14855e43c660b0d136e917843a961f4b0465854cc29660ab305b985fcc13961f2b0eb98782c783e72e116e98bdfc17920af10b7882ac4119217490f80879043b320c190e9e9ba46127a0a0ca748c259417fe17ff0fff87ee48fc21da7050787e7c397e1d3f0b0f82cfc3e7e1e17045f858a42af21e33248882854cfc2229f0aa487c94143a17af04968f0b4127e179513df8cfa29e2375211b3f94c8410020a0904b28a2fc9a4244e10f805cc4618220aa9132c85e62862309650bff954443f7247e12c8082cfaaa230bff0bff87ffc185e15e704c6878ba92230c0104b282ffc2ffe1fff0bf0907843f7247e1050787e7c397e1d3f0b0f82cfc3e7e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff04fa98b14868a080b06058282c2a660b330f99824cc16e614cb0b858252c3d960bcb0f8087ed42e1a6ff10444828442a4a62450e8185aa417b162c584b282ffc2ffe1fff060882aa42f32080b06058282c2a660b330f9982dcc29961ecb059582f2c3f6a170d3c7082004141209650bff82224179216f104a0820c439ea14f50581829b2868b08010504825942c3a0b991099985143e0215e90fe09bfc4393a0af10a5585f2455d16145850482ffc2ffe1fff049985ccc2a661f330f2585b2c3b961f730e6585c343f6a5f713122c282412ca0a110be485bc43f1217d10f2a853d2c88b0ac5046287abaf08b08010b0e879cc3ae615330a59824cc3e56160b36f057e165b421c9cb7c2c76d43c1a0c34bbc2dce14db0a1ed70a878247c2cbe0c7f0ebf971a2e70b15c50b2b827dc2fde089f04cf971a2db0b0801050485874c07209f5264282c042e0214d10e6885f5c3fae1e370e78879cc3ae615330a5987cac2c161f4b05cc8f0b4426608570e4e827a43a7a0c57055a85d142f2a54e9056b5321610020a0904b285874bbf214950e4a82a54293a1def052f82d7c2ebe0adf0f0085c74156a1d4b05a585d2c3e9608cb0a9982ccc3e6614b3055982dcc2fe6088b0fd5829ac2e161ecb0b25875cc3c160b990bcc8f0b42b5e4e05046c853642dea4d21044485f249cb14e0585048259417fe6c0535fc8284439b2088905e49001415e217830ba485ac43e925bf8b602c282412ca09e3058182b6416264005044485f242de217d1042f82b14a9d1400585048259413c60bc905d282bc42fca16b10ba482d4cb7f31739060c5afe6141209650aec873942a4a0af10f5882222bbf30801050485874e9727af90494874a43dee090f0bcc8202c1816160b0a9982ccc29660b730b85875ccbee209650508854942db17af985048587413c679b93c7c923e418220aa90bcc8302c1666170b04ec85b642ffa1dc52e345e3e613c61d130fdf971a291f3080105048278cc2f21dc50b8f824243a1255f125589d5e4156a1f950bca875d416ea43b93f34854cc1732093305b987cac3e0215e919e05d5e68af20b991099946e28af3080b0605854cc1666387f0b858740c6a41617984008587413c65c6905fe85ff42a3a527928dc82e6410161533049982dccac721f00a93cc200487721533049982dcc3e025fb90eb9852cc2c161f4b05cc8f0b4156a1ee9063785e5415de17452a7487afabf730801050482594dfe208890508854942f9215d9057885c2c3f820b33060582e6287730c730f3982c2c3a9616b5055a82dd42f2a48d90aec5e6e61412161d04f187f1418065c68a8dcc2004141209650b0e8278c3a7a0c2138d887c04393a39c1049985ccc2ffa0c030a9987ccc3ce60b0b0fb99348411120a1121385d2e610020a090b0e8278c3ffe089d05e187f0c2c261e1304ff8525c84725d390a99879cc10161d4b06158f0b43cde0ac52a74856fc2f2a1e4d04368a5a4fa734d211d80574e61002093305b987c04ac725939189683144155d59398b058782c29660ab30eb98232c5ba60ab504f785e54118a7639aa74856faac73080105048259410420c2105cc8582c29661d7337f89c76284730855055489efc2f3215bf04058582c2a6614b3049982dcc3ae62dd304f782314a9d160398b0e8278cc3b21f1d044e8584c3c261e370a5f82c34e7b23e991b3792f666cb21d4ab9ecc2004141209650faa85ad43a961f4b0465854cc29660ab3049982dcc3ae61e0b217887c02e3b308890be482bc2c3b308010b0e96a64f6b27f5904058302c2c161e0b0a9982ccc29660ab30499829cc2e161d73046590364161a45e10f5a8fa6412521d290bca923643db21f750b6c5236612ca1ce50b128549494d140d9860791662feb308010b0e82e642f323c2d1099854a415526a58bdacc2004141209650b0e85254392a0a950ef78297c2f3e0ab505868752c16961f4b0a9982ccc29660b7304e587b2c3ae676590444828442f9214f5272cc7e242de1765985048259417920af10ba4823243fe96a598400825942c3a09e322cc82c348fc2346f0bfe87ff410060c0304898778c87320c210f80824cc2e6615330f99831cc3ce60b0b0ea5874ac3ee61eb50bca9ae64142277711be05ae6612ca17ff34cc857642a4a0a6ca1ccc20042d6a1d4b0a99824cc13961f0105e0820328b330a1f0b9f854fc9d21699984008587413c61d3d061087c04e36209330e4e854cc2ffa08030b9f85b2c161a0af4ad4cc20041412161d058085c0429a21cd10beb8535c39e20b0d0f39875cc2a6614b30f958582c3e960b99109985ad43a7a1c9ca04cc20041412161d05ff87ffcb8d209e10af08778417c21f090ae382f1c184e08a7055385e9c2cce15670b0087824f8d20ba13934993a4393a1f2b0455854cc16661e73040582c2c3a9616cb0615821ac191617991e16852a42e4e0ac5124994c04453e5c190bca953a4174d7c198faa85ad2b8330965063a82ad45f9217550ad3953a4174e7ae929f4820742f5a16f5048182c0c3e461e4d0f6682bc42eca7ee90f6187a1c3ed65be9863d859ec2e8e0875116054fa612ca0aed0f9287c542d4a4ee93f7487b0c1386090314e882d8c2bb217fb0e7287dac2de20c3b0ae885812fdd3098304a185ce4164d4ee98f4382e1c3ed615eb24908ffdaf5d30c1d050e82bb45e420aeb0b2487c943fb6163b1d3187c542ff216850fbc553a6125a4250b274c7354ced20ab5046582acc3c160b991e168fdd413d21727059387c9c158a17a512498f74aced3161d0bca82e9c125a49690b5a8752c11961533055985f2c3c561e0b0ac682e64785a153d0b9382734158a0b6d1d9f525a63aea7e691e1685c9c82d30ac521285f9a612ca0c0b0b0582ccc29660a730b85875cc2bb21ce50b12929a6126216f0b934c740c2d52213316b482762f8d352e10be3571a6fc6255f138d496ca410aa1da1060882aa4156a179904058302c2a660b330a6587acc3d960b2b0f55875041412161d04f190ea42d5a15ad0b7a8740c39aa) (ReplayFast.packedGroup 6 0xb1305d2873242f820bd5054882fd439a60ae50ef287be414fa1d790f4c85c1418315b0d840082ffc2ffe1fff0ea6820c43e0209d52e86c5c343f6a08f4a686c278c17fe17ff0fff87db411da170d0fda82c4c3f5a08f4a886c28242c3a09e305ff85ffc3ffe7ff50bc682934109a1cf10f39825cc2ae61533059987ccc16e614cb0f1587cac14d61ecb05e582224393a0a3d0b1e85f343eda08ed0b8687ed416261593047a5ffd6100209650b0e8278c17fe17ff0fff9fdd415e21cf1269082f942eca1ce50af29b794186208310fc68313416e617730fb9823cc29e61533059987ccc29660ab30ef98202c2d961dcb0ad5825ac2b6608730645824ac2e6614ab0565879ac3e021c9d0eea828f4187a1e3d0be6828842cfa1e990434903d41626176d0b8687ed42b2208f50a6c874e281eb0b030bc95fdd610020a090b0e8278c3ce609730a9982ccc126609b305b9878ac3e560a6b051582224393a0a3d0f1e858f42f9a14c904768288416261f010fd6820c414aa1d4ca8bac5c44399161758400828242c3a09e3275a828f4c0ea1e7304b9854cc1666093305b987bcc3c561f2b0535828acdbca08890e4e87d742eba1e4d32f287eb43e020b13046987d4c399217c10ae6581d6100209650b0e8278c17fe0af10e7885794dbca083105b985dcc3ee614f30a9982ccc3e660ab30405830ac2b56092b0b99852ac3cd61f010e4e87d7411ba175d0f2687eb416261f530ae6829f418421e98a75ac200412ca161d05ff902d415e21cf10af29b79410620b730bb987dcc2a660b330f998202c2b56092b0b99852ac179a1f010b1e83084393a08dd0f4c829f2816b0a090b0e8278c3ce609730a9982ccc16e61e2b0f95829ac1456088905e6877342c7a08ed0e4e82c4c3eba175d0fd687932aa6b161d04f182ffc2ffe1fff044e8770c178617c30fe18208c2c261e1305b387d9c2a6e158f04cf87b7c3afe09ff0e8e82c743fc615ff0a7f8525c3c6616290abc82634f9aa163f316a94b54bba978358400828242b621eb1044482dcc3ee615330f99879cc2e6646a4a7eac30043c3a1efb0afd877ecc5121f6b057587bac2b7617bb0ec38f6645aa209c2aeeac200417fe172d2772821f4159e15ab0ed5854cc2966093305b9875ccddaa7b953f6ac268415421f00b76ac578ca602229f109283074143a2ea10ae18270c14a609d3145c54b5691aa0964b16ac25dc3e5a25c4be6ad635412ee09c53a6a533563ec231e8ba6ac22b4a602229f1da28c284691158d584b29435491ab0b45277282b3aa1ab7395058687cd43c6a1d353f2a879cc12e61d730a9982ccc2966093305b9878ac14561dab2aaa82ffc158a08c5063e879bc952a09eeaaaac2004141254e90adf9d7942a9a1f010be88222415620bcca0aac231c9e017e55aa2a95794100217ff212a85dcc3ee60b330f99824ac2e5617330f809bfc439da7428a12ac2824dbca16f12a74856fc2fa25f70aa2ac200417fe7b9505b985dcc3ee61533059987ccc2b561f8b0b99831f4118a0ac504f7879bc892a56950f805ee56118a0ac504f7906543cdd7395840093b94159e0ba12c4a82314158a09ef0f3792a54ad2a41950bb987dcc16661f330fc585ccc892a1f00a0cac2824dbca16f1057882f442d620888ab4ac7aa43fa216f90b788562cd52b28e936f252a5610021e7304b9854cc166609330bc58762c892a1f010f5487f442df1449584d887ba43e095895baf298c54297e62153e0a8200412ca57e50f808535451e21ce536f282dcc2ee6153305998562c12560af90ab882f32c62b080104b285ffc13ea54e90adf85e54ac2a5e1505e49b7942ee61f73059987ccc1256172b0b99873b498515e158400828242de217d123725585610021e730eb9854cc296609330fa587c0415aa14b4b10ac52fca82a7c158f39854cc12660b7336f29f392a82b080104b295f943e0214d5147885f24dbca0b730a99831cc3a9614b50bca824c42b621cf0abf2c28242e661f330fb99b7942de24d21044485f442b7e3b3f05b687d547f616de5850493dc412c975e5842a95796ec7265e584188553414560b3304b99929414120965041885bc42a9a0bc91a25830aa9dcb1ec5263294c04784a29e4a372ca3c4fa717ae58400824cc16e61f0105049bfc42de20bd104445f39610021f010a6a8a3c42b621e7310e882f3289cb09330b99854cc3e661df305858542c3f523316a072c7ac429e17f658faa97d963b6215cd0fb68dffaeecb1d1b058d87c6c11361f6b0a7587bac2bd61cfb0b83877ec170e1e6d2eb2c8ba410396d6584008282412ca0a11060887c0412661d330b99854cc16661f330f398572c3ee6088905e482bc4119217490606599963e0208552bd25e9962b861e870ac382e1c3ed60aeb0af585dac16b6089b1e12883c298cb1e870ac3951963ed60aeb0bb585fec16b63c2516f85219617fe1fff0ee3826343acd406586008787416521729052c53e9615d61ceb1e1255e963eaa14b4b3d2c2004141209650ea587d2c2a6614b3049982dcc3ae61f010444879044ac94da58ee88b5fcc94955a584b287ee4ef0945a584b29bfc417920ab10f399c696399215330f795869612ca1f2b0a55854cc3e661e730fb985bc417922c20a352c5bc4f54b08310f8056a963c3a0c75347085cf43d0615c2b152c30044fa23af10fa082962d94b0b110ea4532963c3a14bd0b5e8270ac94b78e104b251296141257252fb89a2961002161d05b987dcc2a661f33040585ccc29560b99109997e12ae4b0801050482594142215250be482bc42de20bd10fc485f44a84a65250405854cc12662beeaa92c53ac1475652584008587413c60b991f2987f043e0209330e9985ccc1166367f0a9982ccc3e6614b3058587fcc1256150b0b35820ac18321d590ac687b542a7a15d904e682c0c2eda0b12aa12c577c127e1f3f0bd7878b4a04a3e53391487dbaa04b0bff0bff87ffc10160c0b0505854cc16661f330a658252c3d960bcb0fda85c3415ea1d03312258f1610020a0904b282ffc2ffe))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f730e599d6f6dbca55bd840096cf4f20145bd9e128a062f37b0a410b7a566f612ca3c1f0ecc85e64f67a0c18b0dec28242c3a1fff22ee992f451e21e730eb99d4842a6614b304d987ecc3c561f4b055a87e542f2a1c9d0ac6857a4e8520a210a6485642c97b09650b0e85794dbca0b730a998202c3a960b99055a857a451b15f3d849985ccc2a661f330f3987dccdbca28f0bd9ec76c441dd5b3dbf1e82822d67b0a09329e992949a42088905b985dcca642153305998202c3fe6513cb29ec79cc3ae675210a99852cc2fe6160b289ec30643b31613d85598215478417e3db25297dc2bc7b1f950bca8b4cc895a158d0a99997343ce6092b147882ccc2ee66de4a91ec5f841801623d8b0e85ef43f7a1c9cae1ec20043e5614ab0555854cc3e660ab30f3987dcc39666de523525c0f62f7a1fbd11e9580f63df654650afd5ff7660b61d4b0fa58232c2c120bc90a99852cc156667a505b985fcc13961d730f05876645ba60af11e0f8306411921749046a9ba428bbb0b0d136e94772b3bb1e6d0a52874443e621d48a8eec2c346ede2f7f0fa58fe2cdfe16edd863a96fa29dbb08010f95907342a6608210ea582ad2b5bb1e1d0af1831d42b8658dd226e8294c3ed60c3b058387a0c2a9216490eee8581289bb17fb0ba38dda2b1bb1e1d0af18570c13860c8304418590c18865f5d8f498cafc2ab94f5dafb69e3b4394248ed277285ffc172e08cf0fa782d3c3c4e1f8f324e87d64dab95d5d85c497dc2dabb5301114f8924c145a459d05c487c943e2a16a529ce9073410020c01050485c442c42799d04208213c18821f410ba099174dbca08893a76879cc2a6609330f7987c04399245ed05b685e3c14ca669cb22ec200412ca161d05b987dcc11e661ed0a9987ccc29661e3d0f39877cc161617330e858727415e24cad0f8082d742bca45ed14ec54e7610020c010504856c42c42799d04208213c188216b11d8051676ee02799d86008588410821f410ba0832243e4a1f15043285e94cd3a551d0b289c38494c1669d8f0e8578c103a3b611790825b415d61e930b1d85d1c2c0a1f6b0f5182c1c3d0e5aa50aae59276180215e305c785c94a602229f124987c542d4a0a2d328e9dc0410ca1fa50bd2854442c4208410eb490c743d260c8338708570c9dd21650a18ec5d1c298e1f6b0f7585b6c15b62a30aa8ed3ba44fd1651d8a8882004180217110b108210418821d6905c495bb4b43a15b10f80824cc2e6615330f99879cc3ee674ecad0ec2004839a421d3a769c07458861e72a10ec259416e617730479854cc166614b30f398322c3a160af10aac85794d5d9701d8504858743ffe08893a76916943ce6097305b6854cc16663b3f040e826cc299617b30f658753c2f5a16110bca82b543eda0a210fda878f47e6216f4a2f6c77a4c3da74ed0f39854cc2d16178b3b76587b62ee61f73059987ccc3f161e8b3b76c75e43a0956ed84dc852e4138608392eb08261ad5db178f0b9c8260c13861e8704c387dac29d608db0f6d8a8c2e9db5f710504553b6108216e12f8085daaf1db59ad23b6943b491db4ee5056287e3aa1db4ee505c7918b4fedb15110fa857db63c3a15e305018533c14de14c53d3251db6c15a4b6d39b693b94172d4b6da7728233ae6db17ff277287d3c3f1e0ac536368282412ca530118f7953a47c821d4f0b888553c2f2a162d058687d54296a1d4b05a587d2c2a660b330a59824cc16e61ef30579875ccdbca5d010444934843eda1eb10eb287322d8db161d04f1856842a6a1f3519f2824cc3a6617330a9982ccc3e661df305858572c2a16166b265694c0463de1f511f2087f842e22154f198b82d7416062d330589830f42eda0a0cb6d6c20042c3a1f010e99913941666091d1873566b610fe7aacb4d6c259413c60b031c968587416ba1c9d061e878f42e221f38bb56c587413c61f1d0509954d2f55b4ee505a756ab6141208893196952b2e55b096519f2824cc6ffe153305e4879cc29e14cad8b0e823743f5154ad843682122c95b0b890444512b62c3a17cb0f1587cac393a158d32e6542b6142240acb056d3b943c4d40ad84b285f242fa2552cb796c78742bc61d1b044d87dac2bd6422cbd96c2314109d5b2d8ad887ac4c65a692d0be89b4b2c65b080105048304414223b00b696c2594d25a17c92a96c21b42de2084904b982ccc15e5692d850482594f06a08890af282dcc4ec215d8af16c5a2c3d164e2d8a9987ccc3ce61f733c16518b63c3a15e30e8d8226c5d921f6b0af582e3c845b17fb0ba382e1c69316c2d84458322c2a660b330f3985dccf05b6de50b78560b615520c110b6c520b67502702d8bd287c52a05b3da104b2580b613a63fa0a016c30c439e23225057c5bf363c5a1e6d2ce65df36393a1f2b0a99856ac10f97bcd8b8882882b79b17a52ea65af3619061e92a5e6c58743eba175d0f2658f362f965ecd0fe55f73618560a2b0a9982ccc16e609732b66597362c3a0a3d0b1e82f32b39b0a1d0f7d87dac2ed617fb109293f52839b1f2b0a5597b362a661f330f3987dccad9b6de5057859b3612ca161d04f1985d4a21a091d0fae82d7411ba175d32a682bc439e20be50e729b79418621f8d05b985dcc3ee608f30a79854cc16661f330a5982acc2d961dcb0615825ac125617330565879acb61a5b8d0bc982c4c2eda17cd0bd199112ba9b1f15045d8ea04ea9b1f6b0bb588492ca9b080105048259413c61e7304b9855cc3ae61533059987ccc296609330fd982dcc3de617f30b4585e2c2a9614cb04e5878ac14d61d6b0f5985ecc3b160a4b0f65828ac2ad6164b05e58582c3b566de5044493434d91a16cd39c68753410621f012dc682244399215650fb282e945fed5b8d85ff85ffc3ffe5d0cb9c6c200412ca09e305ff85ffc3ffe1fad0fc682c4c174a1d530bd185d4c39920a7d05bc85be4cd1a0a0105e0822443d32170d0fda87ee42c221cf4b346c200412ca1fff0f80875041822177504ba82c942fea17e50bdc82642d91b080104b28278c17fe17cd2d8687eb43f1a) (ReplayFast.packedGroup 6 0xb070f4396382eda709650b0e87874a8a63b6129098bc8489ba15c304e182bac3ed6090304c18250c1886163b045d82c1c2aba48410eae877742e2252933ea982e3c2f1e0acf04678753c129e1f8f3c4982ee4b4260c310e4e9b0b43c7a1f390b5287a94f65a1f14bea9c25942c3a78932729858fc107e17cf0b978777c175e47210e4e87ee4186277130f1e9b0b43e2a16a50f9c5394e8ca6665339499684acca776ad311e5194e12ca161d04f18300c145e1ebf0a57831bc3f72179506189f24cd85a0ae9059c5514e18021e1d0b218270c3d0e1587120787dac15d615bb0f639bb7410361521041a85b843d7a1f4105e982054da055b938400825942c3a15e30a4a85a542aae1def052f8593c3b3e1dcf042f87ee4990a0bbd2349825343c9a0c310f11856bc158a24930f8a96b742b0e5213057587b4c6ad5469386159f7342a661eb105b98a502e52755a5049754a4e158a1604b149c78743bba1768be49c200412ca0c310b12872a4fc465b2d2f3e87c02f1270a090a55907343e661eb119745424e2f22090d3b7e8270c142a1e870fb5937f2ee2708c53366876c42edd4713bc2298f12f627172d159c83074143a21253ca454c4eb22629d10bfd8201c140e2c0f0fb582bac2bd616db0e6d827acdc255913ac6e87a1c130e240f0fb5853ac2ed608db0f6d9b84e180214a50a8885e4418a208410bac8f14ab4271fff06449570cc8261e16a909c578c3d0e1d870fb587bac2e8e1dfb0f49825b4103964138600878742bc61fff063a924a480c66ae304f387b1413fa53011249963743d0e09870ac3852943ed614eb057587c542c360c7b0b3d85fec3c0e1747042d82b1c16b6087532f1d9b8c3d26096d06418287412a609630a5185574188676e3042097f0c14d20958bb71c74642faa1dbcb371c30042c860aed05329c28ad5c70c010af1831d4cec658dd14e8879f42ff61ffb040387dac29d60aeb045d8731c3b761e7b053d8231c10ea0b890a529058c3d2616430576854342e420834b3b1c30043c3a15e3063a87a1c130e1d870fb5853ac3dd6161b0add831ec2cf617470f6382b1c1576087505c48529482c61e930b2182bb46cd141638fff825b419060a1d040e8254c125a0b6d0bb182a8c122e1f1505f391c842d4a0c310ef3986942f4a17e70ed898f3439e25e430f39854cc3f660b730f7982644dbca1cc916105018e3ffe15e727d19569413cd4fa38b0e878742bc61fff063a87b1413fa53011249953a4122e0b890bca98a8c2a921f2505528207417ce0aed061887a4cc34a17470fb58556c160e1e870f238270c2b8609830f41921043aba1ddd0a718727414b21da30e6a853a448960ab4b151c300418ea1f1530518590c15da0a6504e187a1c3ed6161b063d859ec10ea70a38a8685c8414a160a38400830043c3a7a23226e8270c2b861f6b04a18310c14b6155b061d82c1c3c8e48410a71945f42d0a15850f2c829643e8214a90eee8210411d215c1040285744fc461f010499938b42e657e238608875042d661eb30a9982ccc16e609732d9e5e88e18021e1d0af187a1c130e15870fb5853ac15d61d3b0bfd85d1c10b60b5b0f49825b4804623a90f2c8256475e208411f378799280470c0130a097f0e18020b41373053f0eb1ba4dc30f4355f0e141209330b99854cc3e661e730fb993484dbca08890b7882bc417a21db132225370e3ed6179126fe5570e180215e3277295e0c2a9e7c510fac9b90cde5a6cc3114f94c04492614a50a8887c543ea2162136b082104103a1f4104b695bb43e5e431d169f87a4c10ca1f6eb661c2004141209650b0e8278c3ffe0ac5046285ebc3ede1db11a9f90734c79a5e7d2f2187c043fa21ea90e78879cc12e61d730a9982ccc29661fb305b987bcc14d61eb30ec58582c13226de5132185e645e9a081105b285394393a08890e6487be411da152305895790e15aa61bcb721c300453a21f7d0bfd87fec100e0a070fb5853ac15d615eb0e8d87e6c2db608bb0f0d827ac171214a50a8887d442c42616104208bc8418821f4113d08e254158a08c50fb18240c2f5e2c530fb755e0e18020c75249492ff4103a0c1d04969e80ca60231ef12498f9041712164904b6855243e2a17110bc8831442d4a0841062087d04950629d10f3e87fec100e3b610a7582bac2c861dbb0f3d829ec106a08750a8652a0e3c3a6d03226e8270cb1ba1f6b04c18590c18860c3b05838791c76c2669d0aae87574c10655a5239087b3ac10709650b0e87e3c3a9e178f05c785e5418620bb9361687ce4e6064edd0bf487272e60708010f80970f4c1fa5e7d2e81c7ac4c6596d038f0e8578c3d0e09870ac387dac29d60aeb0bed856ec9bfa6edd051d87e1c2a8e08650f69820d43ef214e3054e85fe42b457a03840a82854158a08c50fb18758c2f2254030f4387dac3d8e4dfd0b2182f4aa807080104b29a9f4138658dd0fc78213c3a9e098304a182e3c3b620c310bc782ee476fe5e7d361687a943e0217110ef487ce297fb0aed0bc89dbf4142a667d26fe87dac3d0e27e8a6fec30042bc6176b0ba39137410821e9304c382e1c3c22096d0a75857ac10b6089b0ea485d047c8176fd86008578ca60231ef04208f904168217410486913f453a209c30f438261c3ed614eb0ba38216ce2c21e92a27ec5fec100e1f6b057587e6cde822f2119e3583f612ca161d04e18570c12860c430481921042f1e14e305dc945f43c0a1685040287e3c186216252f1682de492fa0ab50e6a87274175214f905ec82e2c3e661f0aa4bec2d2ccf4a2f68a8bec79942cc6173b05758591abcfb09331bff939f62a661e732690559f63ed61e86b33eca7443ec608071c5c82872d4fb58dd04e195694128609cf1a9f87b3af8fb1fb9204c571f617fe17ff0fff823fc2af20b16b23ec2ffc3ffe1e8f0abc87b9ad0fb0bff0fff8771c2af21d66b03ed56942c5d407d9e128f902ff7b55250bfc57ef6dbca2759325e53ef61002096504108308415e215e536f289e6417314bbd8f95852ac155615330f9982acc3ce6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e9322259c9ac2aa609a105818d84ae23715c304e18240c1306446b0ec882e242f220c010bff82cfcc4361f6b05dd895442e423c510e9682ed2c43709650bff85dac2fb6093b0bfd8321c2e8e4f8b16f2830bc4ade08af0fdc93dac3ea23889157387f843c920c490b8896fac8bd557eb8400858742d520aa9123056fae12ca17ff052282054bbd61779043783114a1d55deb8bff823e42e8a1cc50e779cbac18ed45ebbc75823e493d621e91f94527ae12ca15e30bff831dc168a72eb0e77821142ba61e930fc996bac29d6094719e856bae2cb60a3b314985812e5d709650e7487a943b621f3930f682a2c7a026de50a5987db42be61cc8bc75c25942ffe1779043787e14a1d71ca90b12873bc17b21ce90f528c9429ed70c010f0e8578c1636171b0a7582bac3936085b04dd853ec2f7615471cf2931ac3b6a0abd0450852842aba0b430eae87c0c2ba633d104b285ffc18ea0a45050a82b142ef2086f0622872a42c4a1cef0f52874b43ada2de13935c5ffc18ee14b10ed887524a4961fe11e8b531ae3c3a0c750aee874b416a9446b86008210411d61ceb04f59322c29d60aeb0af58786c118e0a0716f28b12aef575dab0e8d85c6c11361f6b0575857ac2ff617bb05c38570c1386172d1cf2576ae3ea209490b9696732eb570c010f0e85ffc18ea0c370b4e876743efe29a10b1487a1c130e15870ec382e1c481e1f6b0a7582bac3dd615eb0bb5856ec137617bb0efd8226c3ea22fc10f16992ac10820b550b90876d2c9570c01044082b04b05558ab8600878742bc617ff0fff822642bfa4d2b052e8280c2c060c370b4e87dfc3e2e29a10b14853842b0e5f6d0575823e416b63dc70b2c82c84f8554d2b8af185ffc3ffe5e2b2d1582094184a09570efb82c7c102e16290a7087b1470315e2b8bff87ffc161e17bf0e8b858a429c2578b100b568ae2ffe1fff341582f5c3e1e0b170fe493b92f85709c30f4387dac79d94c2bb7968f8b2e8570aeb0af58ae6c118e0a0716f2560ae186a1db4b415c30043c3a1fff3ce582ca42e521e810fce87b9c2c5214e10b2c8556c3ab60b5b0fad87dac29d60aeb0af5856ec1376171b0afd8561c10f66e8b0fa88270c70a26f84bce5c7ffcf99609890e73858a429c2578b0f629ed2c2bc6172d0f7185b8c143a0c1d042985b4cb59715e3253087a4c811617472b3e963728597158d0ee65f32e105270cb24659062a999715e3063a87a0c4fee0a530f8a820742b9222e8a465c7b14a60170cb8af195e2c2e5a1ec512ef82874183a7b4b3ba5c7b8c2dc608530b6987a4af6971e470aa38751c3ed60aeb0f7585fec2b0e175b3ec58570ada9708010504830ac2c5615330f99824cc16e616f30f8082224dbca08112a565052e2ae21d710be89e0d2dc970801050482f443fa23b00b325c570c73ca09c2bd25c20041266178b100c87c02e497309706005492e2c3a178b0f95872743f467f8ab625c7dcc5ee21c9cba25c2874183a0a5330165112e141250ad0e7897dcc11121e7336f287db4152271a4bfc5c2fa411095f8b8618876c429e14f8b8f0e8e2642bc5578b8f7d857ec3bf61f6b057587bac2ff60b5b0ec38570c3d8a7d8b8f0e8796412b24ca50eee85572ab17155b058387a1c3c8e09590ae187b8c18d24840a8c5c7cb4768a3488a0c5c30042ec2166104205ba2e3c5a24a0a745c2bc4b67a2beeab45c20043e5614ab0555907342a661f330559856c43ce61f730e5996cf43e016c8b8558822229917176b0e75827ac3ed60aeb0af587a1c82a9688b8f7d877ec3ed61eeb0ec391372811715e305769042abe17090d040e5bc2e3a36089b0fb5857ac170e44dca385db84c7c817b0b8ac58762c2a660b3305b9825ccf059630b8600924a42fc20a892b055b42e3c3a1f150f329642c12c614a311b887e12b2171e1d04a98538c3e06510b853185572c2171e3d0f9c5042e3d2617470fb582c1c3d0e090d2c705582e12ca1fff24598539c2dce1fe7060b8545c2e2e149739d98579c9be609e70fdc9102c177a7af923895102e3ffe480b0b0b9a02e977a7df2a405c78742bc60c750b9683074143a0aed1790825b415d61e930bdd85d1c3ed60b070f43963842b86160d0f418577413697df38fff8585ccca65c68a6f9c7ffc3d8a09fd29808924ca9d2091720799e24cade60c890fff85524143a172d0b0b9684c2f2a5372ab79c7ffc3e2a16a5227998a8c172a17950b0b85cb4183a0a1d05768bc84f4460aeb04e185eec2c1a09b4a279c7ffc16920c650fd28b0843bce17e70ed897dca81e709650a92942b2bee7080105b987dcc2a661f330f3985ccc39e20c310418987b43bd21f00a9b9c2004180209650b0e878742bc61fff315182e242a921f2505528207417ce0b6d0576830c43d266c2d0ba387dac2ab60b070f438791cb1c215c3135f8260c128627f724208779c3aba1ddd0a7182ee4393a0a590ed1858f43c7a0921042083104cf661f3927d9879cc2a6609330f1587c042b6217cca7d9d348439e215b1115f59ece12ca17650ad285bc4584228e90f395cece18021e1d0af187ffc18ea5cb30b0b9684c177a58dd0f438261c2b0e1d870fb5853ac15d61eeb0bb58586c18f6167b0bfd8781c2e8e085b056382d6c1576087525de9994c13ce1ec5064485294cbc61f14ae59c578c2e5a1efd060e82874b1ba0aed0f43962ce3ed6096d15e0522ce9dca5313040083004141209650f0e82e24f6264bfd040e85eb42a92096d0f3685924b72661d314e89514ca4262f21226e8570c13860aeb0fb58260c12860c430e75858ec160e155d2420877742e22179129498210418825fd32e198534439a20ad105cb87e5c10ae1cf10e548589412e622250a7c570ce100209650b0e9ff4c2a521d2904878583c3aee08f70e7b85ddc3f720c31361682ce2ffa76dd33b6957f4e141209e30ee282f142f8a1fc50f0f8313c2b9e09af0e97940b439520c310445853e42a66158ab6e9c282413c61ead04d682f7c3f5e0abf291485e5418621533061582532c3a717fb1db087dac2c86) (ReplayFast.packedGroup 6 0x65a78b10859428b4f1efb04fd857ec3ed614eb057585fec190e17470b838551c5bca484112b78238aad4f5aa706449771c924e6bbaad53c578cea4e4b272ee39329c143a0c1d05298274c13924a60a653c7becc14e229eaa53c2824126617330a9987ccc3ce61f7336f29429e4abe0888b053d3c1cf64d40a784008259417926726b793c200414126de5044499c9e2de26ff13d525ec9e3ed670bb0be75ac9e13920c1ca593c25943c3a15e30fdc85ee42f9e172f06418220cf24d7527af1385f3cb1ba0c8924935e49e3c860a432fae5a49e9d160800a493c30042a2214a50b109b2ec3e8260baaf13c200418020a0904b287ee4db8e092d0eef903ccbb8e15df3de38222416e617730fb9823cc2a660b330f99852cc3ce60b0b0ad985ccc3a1647c70e7285c442c4260bb062087c042b6209d505108726415d229d8a3e3de0d415e17bc78b0e87ac49a4261752886824742d52175d0fae99532bb8f09f531855b71e8e264e06a6e3c2594e0b64e5b3bd595e1c17420aa104d0957ec2bbe17cf0499874cc2e6608b30fdc854cc16661f330a59879cc39e60b0b0f2585b2c1916092b0fb98542c2cd6082b36f29b91cee8e50c705a49631c125a1ddeac63d581c158a1eb110dd82ebaa18f0a0904b298cb41112152504968d8fc3bbd77478504825948a8e0b49319682224f88e15250eb887e242fa20bd90ac685aa43caa16f50f7a857d43bea15cca2a3c282417125c8704448777cb00e08c5056285dbc175e16b110dd5b91e12ca1fcd0bb89f11cb00e08c5056285dbc175e1ca90b1287b643ab20a91392d5f11e1412096504f198cb4111215250aec82f6410921d592bf585eb418da0939041e8287416261efb0aa987dac190e0b42abc3d221c3f9a5b87051685f3ab70f09650fdc828b4830e0b49050482594b00e08c5056285dbc175e1ca90b129341ce80e153305b99b79411120bd10ed887dc2830f096505c49601c118a0ac50bb782ebc3952162526839721c3bbe0c31398394a1e14126de5044485ac43ee15c87bbb2879b43ea20a1d0f08831243df636b90fb5825ec3b194887b5dd825942f9e1fb9064482e24820e58072783c2594118a0ac50bb782ebc39521625268390654e60f0b730479854cc2966080b05858742ce20d4d078f39825cc3ae615330599852cc1216170b0b059c41e3db21e990e7487562820f4e0704969581cee261ddea703de1149a424806ab03c578c63de229f0fa882524103a09d31f10827b439f60afb0fb5853ac3c8e1ffb19e85d01e10160b0b0f4c82f643dd2632cac03cc7bc453e3fc0a403c2824f08a44a50554992946f321798affdc282481e66c8b2e1e5dfee17fe17ff0fff85dfc3efe08ff0a7f8219c18ce1dd705eb85c3c3a3e155f05df82c5c3f9265faaafddfb54100165fb84b285ffc19120b892b7d8291483f60c7705a29336a83f717ff04b8933543e9e565b182498deaadf70c010bff929ec18ee4cd50fa7945ece0b60c2f3c7d87f7cb8b608810f0889cb43ea2089b0af582e1c4f9178fb851a923ec138a3048a47dc5ffc2b864e5b048182cfc161a737b15e9824cc3966153305598752c1556623d121287f347aa5737bb6bd87314c6f720a918f794c0471127f1ab6bdc25942ffe086f0e5485894b2f61fcd1212565ee4aa6623d195982e545e21517b8bd08c2844e5a176b0475873ac99161f6b0a7582bac3d0e1e1b04639296c13854a7b8bff825c4c47640bb051a9336c1132647b382d9396c145a6bbab23dc3004145a62bb0f929ceecd77615110b10982ec3e826cbb0f438761c3ed61eeb0b0d82aec2ca256ed056287c52d7777c5125ddd5a2cc47973bb86009faec3d0e09870fb5853ac2fb6085b051d853eca5760c010af1831d43e8217412fe19796c10a609a30eb65faee2b8658dd226e87dac18760b07242082b14f5770c01395d87d042e821604b95dc3004a5771621305d58aee2ffe086f18a9890b4c4796cbb84e19c2ec3ed616db041c82ae42ca217590f0d853ac29b570bb8bfd85d1cc9b560bbaa7683002817717ff0fef9d36c3e9e4d3b0ab082184424a176b0e75827ac99161f6b0575857ac3d0e08c705038270c5bca2b9aa69dc300412ca17ff2e2d8220418824c2b0f089f0ac185e1f510fdc8746c2e36089b378587dac15d615eb059f85fec2f76154705c38570c73ca1fcd346d588ee10020c010504825942c3a1e1d0af185ffc18ea1ca12e6d87f7ce9b61f4f2e2d82a84134208812615878443e027c2b061787d443a6617330e598260c3f721d1b058d85c6c11366f0b059987ccc15661f6b0a7582bac2bd60b3f064587dcc155617fb0ba385c1c2f760b8704448b7942b8608af0ad282a443e7216e90e4e875744fee155d0f4182af414a61db50f608e2c2b9b717ff05d09336e9dca1f4eba6dc5ffcb1561fdeb26dc570c9f1609c2bc6dc2b1413461ee2b46dc270c13064f5ab86dc30042a8e1d47057587bac2e361fbb292d53d6e100209650bff85fec2e8e2de504578e2a4118a57c30562873bc3e02086f0e7487a9419221ca90f4c8dcc43e71455b84008d9fcd14a78450f809b79461e1515b851692ef4c47a2f7ebf2dc728c11c55e5b85029f16c2c094e5bb7859322c7c81565b84b285ffc148a0b45063b94c0461414a5b96f285942e4b73f1904b25496e3b6a625b856087d4284b708390f415f16e2e8a1f78ae2dc5ffcef56177f0a7f8219c3bae170f0e8f8557c177e4f9b0fa75c16ede5a7f6ca82dc20042b167b0b0a9982a8413423ed6a7cdc300412ca17ff388d87a1c130e15870ec382e1c481e1f6b0a7582bac3dd615eb059f85dac2e8e1c9b042d826ec158e17bb0aa382aec113608410fa8857042a22172105c887484185e0bb50eda822bc5d421fb90f2487f34fe360b45344d87c543a5a1e1d0af1831d416aa15dd05ee8254c29c6589b8f6987a4ad13709650bff82b1410de1ca90b129bc6afe3717ff10f4831dade37080104b28787413c615e30bff831d412e21d2d0b5f82d54186217630462875742bba1cef04a987a943b62))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa96aba7c25944b8a494f0522855143c8a1cb7055b88a7ca60224932c039e6742e4a1f150fd2821949f864810a2a7d4a3ce51e614f29709253e2d6e0a770fdb96f5ac29f09650522855143c8a704f3a6a85adc14ee1db7055b872dc453e530112498c7bcf89e624f9f209644cf3397c4f85db82c34a09e169915e9953a4126617b70a9985e543eaa1d4b045a5c13ee9aa1fb6a827dd354176e0ab70e5b88a7ca602249318f79ce3cb00e799d0b9287c543f4a086524085ce3e14127ff10faa85e54296a1d4b05a5854cc16660b730a658272c3d96568f064487d442e221fe105c487c9412920889040e87db4e8c22670ab47de6742e4a1f150fd282194924e746129095ca3ea5c20a96a947c2004141209650b0e825c4168a61b705d09771cee1e14d10e6885f5c29ae1cf10586879cc3ae615330a5987cac3e96623d1a6e5dc3e2c3a09e335fb85ff43ffa080304898544c2e7e0b0d04b29603c145e5a0f0f7d877ec453e1f6b0f7582b14118a17fb0ba38761c18de0aef0ae18270c9b4e162516f2824b4295e1ebf0f52876c41862444aad07d7fdc3d7e179520799b03c39ea6d650a6a9bfdc29696c0f8b6587b2c2a660b33049982dcc12e66f26ac07d92dce01d680f8faa9bfdc2d69700f8faa9bfdc296a17950f5f97fde125a24a0b7fbc752c3e9677f78a99852cc12660b730eb996fdedbca6926b5fbc282413c64eb70ee285f143f8a09090bf18304c143e0b0d27db87d64e0b64137325b975dcddee623d0f95824b42a661e1f0ea591f5addef26dd22f08752c16961f4b0465854cc166614b3055985fcc3e5617b30bd5875cc3c163c1f0e9787d5489ee092d0f0f513de2f2a5f770bd682074139249270a528261c29d6085b30b057dde18021fff223b858843f2260bb2493831043e8214a504c38584467ee14eb048187b6c3c715d77850e830742f5a0b6d0f368787c2f2a1f550a5a8752c169608cb0a9982ccc1566093304e587cac3f5617b30bd58782cc47a3c1f06008587417fe1fff0faa85c442c420a0d305d87e0c1882091d0b0885c0c67ed447786008587417fe1fe105a08ecc4108217030ae08247429ba59bcb7dbdef9c10014fb78400825942b9e55a50fdc988f42f7a1fbd0f9582aac2a660ab305858562c10d61cb32c1687c0429aa23d30bca8787c2e46092d28db905a4135d51b78e54873e2c36f081f0fab82f7c107e5bd6b75bc22b44b894eb785048278cb7ae16ad0f56826b42b5a1509058482f8c10267cb7297087edaf96f0971245b828b417be6fcd061682afac96f1efb0efd87dac3dd61d87385d522de17fe1fff2f1b87d64e0b61ca1209b8849417be5dc70a9f82c34b402623d0fde87cac2a660bb30b6582eac2e0608f5057a821542c214d37858696804c47a1f2b045582aac2a660b3305598752c12561cb32beb504de2ed6567d31f3578de12ca082f0fdc948dcac6f77ab109285dac99161f6b0f438270c19124166a91bc2f7cf1f20ba1311e87cac115614ab0555854cc16661f3305599771c3a96092b0fb9872cc6a820b0d2beb5ff5e3bf61eeb0ec38570c9b4e09c2abebc2004e8526664a3ebc7d542f2a14b4adebdff9c3d0e09870ec382e1c3ed614eb0f75857ac2ed6161b0add873ec2ff61e070ba387b1c10b6165b0f6d826ec2c0e0abb0efd8226c992e09712d6b8903ca62e1ca10fe69771ab5af0c0132ab82874183a2ea10e5088494deae09c905c4855243cda74610b108210418824f5735dd9c35a91af1f732ffd5c35e12ca17cf0eef87ee4ee26784522525bd5e13925756a7abc28b4185a1ddeababc30043c3a15e30a888529413da09d30b698588410821fd50b2887d04e2ae08390441822e44a2565578fe695e5c3942212520ab83224f82d7157860082d043e821e38a0abdaeec141209650b0e8577c2f9e568b0fdc9789cdb8e1d03058187274125a0c3d051e8777c81e664570444934843d62510d205a5915e12ca09e305b985dcc29e61533059982acc3ce60b6b0f3591f1c16260be50bb28bf7aaf2f705b3bd587d443fc20c8906008ba843c921e11040e821041642172105c89565c17426bbaaacbc25942f9e172f0fdc825943c3a15e3063a9d18413da09d30b69876f42aba1d5d049685d8c118a0ac50aaa85dbc175e0b690f52876c4395216250fee9492c12063d16a64bd825ce0b677ab0fa88903c5f821fcd284b8c1243de221e8a84bd405c176d60978e508c284424a1db72e8b94c5c2bc6092d398b9484c103a17130aa492c5e2c925452b98bc2bb4a12553178af182874183a0aed12605745e10020c0105db82c34e42e0a1d060e827242a921e6d3a3085edc3eaa17110b10820b42f2a08410a5a831043a9608c50a9982adc126609b31df487c02e42f1fcd280b9f05c169273e6be0bc30042bc614a530b08588412da15ed0b2887a4c3c860a6513d08758c17a5501784b2822dc3f7275e6bff3c570c1386090304c194b84cfcd57e78fdc971a2cfcf766706449179af7cf623d0fde82aacc27a23d2b9f3d359cd9026680b1f3c73ac13d60aeb0af58231c140e64dabaf3c76dc161a4d672e345179e10020c01050482594d1ce4c8b272d8250cb1ba73a71092852dc116e1fcd0edb85ee4b8d2623d0455852ac15560b330f9982acc19161f730e5982e24111215a50b88858843e7260bb0574885bad1cf0bb73fb39019ce0b645a72073dd12c2bc57f6784b287f3486ce1ca1382d9deac116e1db70fdc82c34b8d24b678bde87ef42a6a173511e950d9ecace705b3bd59659c3b6d4d678bde87ef460667ff0b2b3d059c3b6e49272cb3c7d54161a7c510bde87ef470667ff0a0b3c84942ac208610e759d0ac13d57667a6e38728498ce21250ab08218439d609eb264582bac2bd608c705038b79419122b9aa633d5a9c3f9a73a720339369cd64d78678f95852ac2a661f330f3987dccdbca1f70a033c30048f4e1efb0fb58586c2ff6174716f29969a8f4f15e3050e8307414a609d325305ce9e2bc6688b0b2182874183a0a530b7696b2a9b4f1efb22d387dace175) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8690fca853742de94aff849982dcc3e566de5311e82ffcdfee55bd1d4c9d484117e64ff8628872ba89ff080b354a940bab1ff0a2d2b45988f43b32080b0b05854cc2966093305b9875cceb79777f840082824cafe623d0f95852ac155678670a9987ccc156609b10b5885acc3ee61cb30f808d1641111657f8400828243b32080b0b05854cc2966093305b9875ccdbca52870fb88582413622c58ab3fc25943ce6080b0ac585e642bca14e50fb88241429f1627f8fff9eafcd87e0827051387a5c2b2e1ef7048785b9c2c5256370ffb901fcdf7e1fcd0516996fa80ff096505a29badc166d6fbf8504956fc115a0b3705d09771c181e092d0b0785e54a1be1d4b0fa5854cc29660b730eb99b7949a4250a6aadfd16fccb7f25c5059b516fe12e20ba12ee38303cd95e0a1d050499afca1be1d4b0fa5854cc29660b730eb997572cd7f17950f368583af57f08010b0e87ffc292a1c95054a8729c2d4e155705ab877bc14be0c170b14958dc917e1d9ebc5fc22242f121f890a7a522fe1412623f269f974fc115a092d04db8217c17425dc70bcf82c34a1be1d4b0fa5854cc29660b7304e5875ccdbca76592853574fed95e67cf229f534fe12ca0a4505a29d354136d453f8504970fc12e20ba12ee385e7c161a14b50ea582d2c3e9615330599852cc16e609cb0f65875ccdbca76590a7a85bc42f120888b11fc7f34145a25c504db570fe568a09b6b61fc200414121fff3aaf824043dc209e10af08778417c217090ae382f1c14ce0b670b14958dc134e59df39ef828b4e7be0ba136578307416da53deb9efcad142f8d53dfb98b8569c161a1f553cef8272c2b96153305998752c115644cebcefc2c34644159df84b287f34babe08ad0be382e84125a0ba70bca9837cc47a1f2b0455854cc16660b0b0ea58322ca1be15a7344594c4c2a4e1fb9226f9cc5c103a52130aa4825b4962d44df84b28570c138609033f74855942bb150df858695e92c1bf435f325b94c4c2b4e0b0d0faa8bf243a960b4b0a9982ccc13961ecb0ffa9cd7e29ea0b6d31afc5eb41039435f84b29f1f42a4d5d5f84b282d14115a17c6baafc278c3ffe685f0b098784c3ece1e370a9b8525c2c5256370b1f9097c3f9a76ad2b2f94b54ccbd565fa32f9997e115a0976a32fc25c417425dc70496852fc2b7e179537fb8bf2284bf09652c2f825c4168a0ba105169dab4c8bf5dc70a5f82c34d01d585f92e2825dad0bf09650fff990bc29ce1ce70ff38545c2e2e1dc72ecf82914168a1545057382f9c145208ad124988a7cad023b45050e9f7bc400d5d9f8fff9287c2bce64b7041495a7c3f9a172d0fff8585c125a09170bca891fc12e20ba12f4fd2ef4dfee623d17e49684aad3f1fff1da282874183a17ad05b694fbc15ce441f3f0f9047c12ca1fff056282314b9660be70bf38785cdd16091706189416c3b62771f2afd824cc6ffe153305e4879cccb5d771fabe19f73439e21e730a9982dcc3de60a6b36f2832241002096504f182e2412da2c212530826942aa61cc9058982244124a1d230f8087be42a821d4ca08fc7ffcdc3d7e1f8fff9d87cdc3f161705d09987aec3f24932e5994ebacc3f1fff0b0b9771cf59e1e16b50fdf7bc69114a1f84b287d643f7242ef0ee487394ffde1fcd0fff9b2bc903e0ae7220fc30b4122e0a2d37458585a903f1fff04e290944122e6f6f3f575ffbe3ffe62ef1da29b2bc143a0c1d36f79f7cc29561f330fb99b79415ce53ef84e28d22449267defa9d785bb482dd6def8fff94bbc15ce6de505b987dcc2a661f330f398202c2b1617332afd9771cdd160917303787ffc158a08c505f385f9c39520c310f4c853e4120a1cf0a977d04bc8d5d62ef8fff953ba85df1fff3d578245cd1de1fcd0414953be115a172d05738585ce35e680ab477c20a4768a406f3bb79fabc3ffe6f6f061682b9adedf1fff209793abaeedf1fff313782b9cd6de09c536578d222d6df412f3ef987cac295615330f999b2bc138a1cf30fb982874183a24930bd6905bc169216c9161087fc4142215d12417505be180216490aa494ebc3fe21f15298b878843e8e08c70a7582bac2d36726f9d31876143ce1626f84b8903ccd0de7df3051a9b2bc143a0c1d283791f1cf06a66cd3c225a1be295641cd0f999235aa0df5dc73037c924ca75d406f8e509fabce35e522f050e83074935e55fb0499854cc3ce665af12499202ca75f15e30644825b42a923d2125305b6be12ca1625061890394b55965af8fff82b14118a0be72fc585f9a935f1fff33575c6be3ffe16173ef98a18457a57eaf8fff9b2bced5e4eaf84168585aed5f1fff061699abe15ce46af84e29462af55f472f0fe6820a43ffe5caf0b0b828b43ffe452f0573572bedd166cafb4459ff5a995f1d870f75877ecdd1564af840087cac29560aab0a9987ccc1566080b05858542c39661e990e7487ba43ab2582d0f8059cbefc5e0c00a397c24b4f25e08290fff9d4bcfbe6722f369782b9cbb8e7fd737455b4be138a53011b9c5d4be8a5e1fff2b4582b9a8a5f09c521285e4be3ffe1ca12f17820a4e45e16170f9a92d9a825f2b391b9c5f8be3e826292af17c7ffc39427a2f0f16854b42c2e0ba105735e8be3ffe08293917902642c2d722fb745948be3df615fb0efd87dac15d61eeb0bfd85eec3b0e664ab217c58a4a47a0a893867560be12ca09a50b82520be12ca15250424540be1016160b0a99852cc12660b730eb99df3e2de217d1379359f3e2f5a0a1ca3e7c202c2f317bcf84008587412661f2b2fc25cf3e12ca3c2d0e54858941016394d06055b73e12ca09e30ab282494399214ed05895e73e2c3a0bff3be65a73e10020a090499826cc16e61f0104448224477d16ecf84b29b794a50e1e252a5659b3e3d521d40a367c2e84f59f0b0d3a6756b3e2f2a7ccf0bde87ef4c47a23d30a6a970f2f99f26dd196f87ad44d5640a6ba67d5a2cdfee1f552267d88f42d6978cfa97085a5ab19f15e3050e8cc84183970cf84b2958dc8a9e1fcd27a782d14145a61b6a7a7d5d3c568a) (ReplayFast.packedGroup 6 0x1db9043cb0f0417320ae90e57659861002096505ff95a2dde42eba10f58876c43dde08c54030826fc89fefb8120a5bde84783ec3c10f80872bc18820a550bd2bea84143a17ad5030859bdc8c216f10e7285794e622d1a0f230c587413c61e7304b9854cc16660b730bf9828ac18d622a1060c875341022091d0f9182e4c8159a06197a687aa4d67980618f0e8578dac421ee30b718728c2d460c63053197d73ef43080104b2913fdf7020b990ecc87c042bca14e50b20902b4f0699ba1eb109e36bd743080104b282ffcc79a8ca10f39825cc3ae675210a9982ccc29661caf049982dcc2fe6168b0bc5878ac14d61d8b0f558582c10f21f010620bea84183a0b6d48d0b028531420b990b3787bbcc88a1fb90bd2b4687af821e2ec8d0c25942c3aa6a10e4e830642b5217990a72ada843fa214f90f7c85414164642cadb50c2ffc2cde1d790562baa834d43161d0a9e874f42f99faa1860087bec3ed6176b1a897aa861412161d04f182ffc13d21c9d0b2a856a5b00208892c178768c2f4616e30589b58842a0609bf0491873731943080104b282bc439e24d210af285f24dbca308105b9879042a6647cecc50c25943ce61d730a99852cc2d16178b0b05875e417320b650e827028610025e7d0f8087aa43fa239bf0ecc7bc8610020bff0500856c4c79aa62104df85635ac4278db0b37979f596421caf043ca64856242f3210f7772c86ea4253212b667cc862c3aed210fd18727413521d9904058582c2a6614b305b9875cc8329ed2184b2b14843ce61d730a99852cc2f16160b044282d941731c521a7de90654179a17730599824ab32431e1d046285e943dc616e30b51a38836243161d0f0e82ffc15d21ee90af4872bc3dde1c9d046285e943aba1ee30b71a388618c60a631caf85573ac4315470575857ecdd15a62184b282ffc89fe312d0e57821e578420af10e7885794dbca0c3105cc9a2942cde1ee90f1782b142e4a5bcd0f776f08617fe1e7304b9854cc1666168b0bc5878ac13560a6b0ec5a40843dd27bcf0f7782de4426608c50bd2878bd2f820a250b92859bc186209a90a7c6408612ca0bff05cc876643f720b650a72878bd67821eef05bc823142f4ac7c10b37b5f062e4a97c18f8a920b4ea9a08bae3e0c587413c6402d04d48748c393a0b130eea82e8c2f9a14d3059e6cf062c3a1d050442875e43f463758e1e0c2ffc3b720a79043c85e6417321e2f0e5785ba4afd58dc185ff828d41742e1c1053c821e42af215ff051b85a3c393e14df0b3f82bfc3c5e1caf051692eecea42367f299096fdbc38308010b0e82ffd8d8209290a948223c2d1e098f313f82ef43b321e0b05598232c145acb412ee38303b8d8308010b0eb8c05098214950e4a82a542aae1def052f85d7c2dbe7abf05de828b4156a1d4b05a587d2c2a660b330a5982dcc13961ecb0eb99b7942de2e4c12ee385e7bc9830a0905869d964f17d84c184f1ac3043b8616130f09878dc13fe627f05de828b4c8bdb0c184f1b3d0417fa09130a8985f5c3dfe627f05de828b4dfeecb412ee385cfb9e8308010504a2d0429a21cd10feb824dcc4fe0bbd0516873c43ae614b30fa59771c29aecb4185869f0631683a54105de988f43e5614ab0555854cc3e660ab30f3987dcc39660a2d0504825949a4295410484854242f9255bccaa0cd6847682642ed2a0c300590821f1f0f4f989fc145a86414b208310410aa29d12ee38281c143e15eb05868bf253a0209eb182d8232c10820ab30f058f07c17221d2ec720c25943f7255f0db20c7f443d5214f8cb20c20043e029d012ee38287b0c83080104b2828042b620ad514e89771c2ff60a1f0fb582c34492a08bb0ea587d2c119615330a5982acc13661d730f0585c4451e2312d19ac828842bca1d2f0ab79ef3c2f3247e1046285e94135215cf0f8a85c94135dc84185048278d3f021ead04d6856b410fe157f05848204c145a4d372ee3854fb3f03b5810fe6b6e04977a6ff70496876fc2f2a44ff17e4872fdf7023c1f5b807ee0612664e7d2a5376e063c3a15e351c08280c3c0629a104c3853ac3db6607d71c0c52945935a38184008282412ca161d63809684c1402085505868bdfc3d6a26dd3fee6d6061002dc8105008310410aa8a810644ba604c4fe5e9f4cc0f5c049eade9818f0e8578c18460a2305169bfdca1beed010e5f856a5b0029e81060e98a242f2260bacf40c2db54d021ce325108791c2a8e1f6b057585dac2e363e40d340c2314158a15ef04b7876c45a7ef4010fe8854ccacfe777ec540c300453421e870ec387dac3dd6176b0efd82104143a16211750772063c3a15e30516acc05d102085d05018780c534209870ec3853ac3dd61edb0efd828742a922c9b303e7a2063c3a15e363808308c14461cbf0428bdc042bde08c50e718791c2a8e1f6b057585dac2e3615fb1f20928841839f701969fadc0618a216aeeb80ca7442ff6e7018fb587bec4941c701d9809684b0e030c01063a827ec29d609bb05bd879b4169a1f4d0f6087553660308010586917747225e30185ff857fc146e1c9f0a6f859fc15feb500ce80c2c344db9ed018b0e92ef4dfee1c9d0e6a82ad36a035bff051692eec10028a010a4c92bfc2a661e730ef98752c2d96c601255882c3522020c212fde8a3c3220308010504858743e0217330e5987ccc15661f730e6582aacdbca1fb5057885bc43d626e4b2bb899bfc6101c60184008587410aa1e410ad482ad42de21d3d36259b793140308010b0e82ffd30020a01042a9bfdc5f920ab5045f874f59802653d359e8cc04b679cc0185ff873a4c9fdf4018504825943ffe1fb305b987bcc13226de50444826943991d80184089369330030801580087f04184241cd31e6986f36003080104b282ffc3e0209330a99879cc101617990bdc872bc9a42515b0628822fa8fff1ea904d48c562b7ff58ff051692bfc2a661e730ef98202c2d964bbb04008282412ca161d05cc87ee42bca16f10f208a3c43e0217330f9987dcc39964d2128ad82224dc961fb5337fc7e242f12))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e3f0abca77834e630bff6d98828fc187e998143a876cc617fecb310b7f87bf50ea1cb3185ffab4c50ea20c2d04dfb0cc4424ae5310bb570cc7fa621e155e987f4c752a26e8ade98c3005f9221f6b0bb5a09435a63c5310abc82ffc185a09bf4a6885fedca631f6b0f7d9ba2b8a6399311092827ac2bd60a074a68664c6412e94d0f498c2ffc111e168f04c787fdc2af2d131cdf0b4f84424aea30d098c78742bc60bff7da8872841542a63106118288c3bfe1e3f0abca0f836c630c011c9b859443a421f84d318c2ffd64621f570feb828dc2af29a31e9f0ba8c62ff61ffb160787dac29d6f750d918c2ffd71a2c1d14c6882ffd2ba287510a6f859fc147e55fb0499874cc2e661533059987ccc3ce61cf304f987dccdbca0c0105ffa1f45f9221f6b0bb5873ec2e8eb0315018b09436063a951060e82874a62edfd0d018c2ffc158a08c50b3797e2c3ddddfd18af1b3f442da68d110b7173f462bc61e9304f68214c3ca615c90f7187c54417a1546c3e8c282417fe1e15053c821e552a21e2f0e5783074143a0b6d0bd6bb7457ba21f6b0ba39ba2ca62ebcd0dee8c787417761e4740a87b7462bc617fb040387dac15d61e4704639dd2b2ba30bff6ce8a5344412e15790a6f859fdd3a1d9d185ef8767dd3a355fb0499874cc2e661533059987ccc39e609f30fb9bbb4383a30bff0f8f8727c103e1579104bb4f83dda30bff36f2a5b44147e0c3f0abcb5b46412e29d0cb68c282417fec4d10b7fa53442ff60807104b87dac15d60a79043c87bec118e1e2f0e5783074143a5317374582db42f5abcd1845f826fd19a208895668d8cb42fa2482ec668c25942b4a1eb105488732329a31e1d0ebe873f42ab9c4d18abc8825db7c2d3e0dc68c2ffd91a298d18b7f830fc2af2dbe0e468c2ffc2e5a0a3f0abca1d443ec629d118f788a7c2ff61ffb160787d443ed614eb058387a1c15f6c750fba8c746c3df60b070f4382bec3ea2c7519e0ba9f830ea3157974887ed4617fee11105deab9443b721e15053c821e42af21e2f0e57857fc3bfe0a370e4f8537c2cfe0aff0b7f828fc2e5a0bff54a8ad544dd1609bedaa8c200489fe40f37dc0b65443e020831052a82aa4fc45d9518b0e856c415d2b190d4a8c78743df615fb0fb582bac2ed617fb0bdd8551c424a815185da85ed43dc616e305ee87af42ab9ae5185ffbc444ed5ac5110eff8727c29be167f057f85bfc147e172d70c88300417fe568b71c888495f9221f6b046d8776c2b7617476e28b0946137e8251b745bf147aa22bf9104207714610020c010f0e82ffc89fefb810f80857042b6208413ee6afe44a62e80510e78a6644186214e90f7482ba56242166f0f77872bce1b617a5061a82af5b2c23c4ac028c79cc43a2b790dfc8c30042bf61dfb057587bac2f761f1b312d85ed36f23161d05ff83074143a531705b685eb4117e09d50be685734147a79cf05ae823742eba0c5532a685f443a99e391840082ffc2ed61ceb0fb582bac3df61e47046394c5cdd1608bf04df913fdf7021f010ad882755624299910f39854cc13667bccccc8c25942c3a1cf1057885f442bcab191b0ba87a6411ba510cf0c8c200412ca0bff050083105252221250bb587dac3df61e47060e82874dd160b6d0bd6826fc10620a557dc0a7c442de21cf12053873943b626d4b0f7787534118a1e230f7164a461802dc91042085dac3ed6fc918e8d87bec7f81dc9185ffb5444183a0a1d05b685eb44c0e09650b0e820c414aafb81282d978b53e2216f10e7896cf4814e1ce50ed882dccda960b790a99875356c82086b0bae87c8c13263fa10576b4c433e23161d04f1879cc12e61533059982dcc3c561eb30515831acdbca1d4d0bae9e73c2c7a0a3d0be69e0d4102240ad336782e4c3e45d31184b282ffc2de21cf12053873943b626d4b0f7787534118a1e230f71a34462a8e0aeb0e5d94ebbaa230c010afd82bac2f762450e288c78742bc6e91106118288d32239de10f1f7a446c4fe0c3f3ad5a6f844249f11185ff87f5c146e0937313f78447eac215796f0887d5c3fae093766b0778471c22175f0b6f8767c3dfa7abec708e58443b8609ff66b0858fb2c2308010600b1785afc2081f05ef820fc3c7e0c3f30dbac0441102a8110f80824cc2e6615330f998a7443ce61f730bfd8301c9a426de511a087dac3dd6fb810b7887aec3af61e870abd8777c2ba20bd110dc87634125a08cd04d182ebb5023881105c885cbb10237521259096cf360230c017ff083105c023084104f5857ac140e29d0fff0c20043e0209330b99854cc3e661e730fb99348417122340ebf0e4f8537c2212543f069f862a2209492eb261f87b7c2d3e10b968825bb7c31efd3ad566f862ed609eb0fb5857ac3d0e0a0714d0b4f865c82627ec9f0c78742bc60c230511a778307c31efd0b968238c58621546cef0c7bf42e5a08e30f238551c3ed60aeb0bb585c6c2bf621251fe071786100215c10500b078593c2f1e10f4f87bfdcdc1c9e1840f820fdcdc1f1e18600a47843e3edee0c8f0c3005cdc20bfd6f70707861802087f0abf82f7dbdc3627f172085fec140e1f6b0af58746c13d6084110928e743cdc31e1d0af1bd38429d20ae90f74a0b8418460a230b11878fc2bde16af0bd287bf4118a14e305c2953843c8d82e1c470bf584187e172f0bb785f3c2f4a08c512498a42be9c3d0e10f1f830fcbb8e15df04ea856c42e220a2104d9856cc2a660b330f3985dccad9988e184b287ee4f08aa0e0e870ffd84101677f70b056838612ca1fb931e291293fec3096505cc876643f7215e505b2b1d84136241cd0578879cc2a66168b0bc5acf038ec30c010f0e8578dfac20c230511854bc2bde172d046287bf415c61e470aa387dac15d6176b0b8da3583fac3cd610b7782314a6021efd10929d6ab9ac31efd313f63586424a2ffefab0c2ffc2bfe1dff051b8727c29be167f057f85bfdd2c20a3eecb0c5c942e8a97c0f4b0c787417fe172d4b30875f439fa155d0bfd8281c3ed615eb0f7d827acdd16212504df8825c89fe) (ReplayFast.packedGroup 6 0x1e7518ec7fb26180223530fb58266c181208090a9887485c021f6c9bbfd8909460ba29d0cb64c25942ffe1fff04b882d153592bac98414b6b263f920b16cd64d48f410020a0905ff85ffc3ffea3490480854043a0209e10af082f842e1215c705e38309c114e0aa70bd38219c14ce16670ab382d9c2ece15790f1982634d87e0bbd64648728417429a3104d3723274e921fcd486487bf486be09a6c864c5cb43ec6092d04d388a7c174e53130bca8569d96820b0d0ea582d2c2a660b3304e587b2ce6be79ded3a4c7bf453a209a70bfd8201c145a1f6b057587bec118e0c1d298b82db42b4e79df1d10b2d0346930bff0bff87ffd1892177f0fbf823fc29fe1cff0eeb82f5c2e1e1f0f0e8f82c7c2abe1d5f05df85efc162e5c7d4f24874343d1a0c8d0fef82cfc1742c0b0d8a4c5dac13d61f6b0af58791c140ede48c0a4c58e4157216c2df24c20ec3ef1de4994e89e36b3c9317ff4e2485ffdd892b6490516a59236c930bbd05199dfeb2c9309650bff8bf4c14660ac518f794c04eff629d10bfd8201c3ed60aeb0b6d8736cdfeecb41059f83144115e17b944089156c8e160c2ece24c2e85d8931fdf051987bf4eff58c498f44830043c3a0bff0fffa1624112a1e9504ca8755c17ee0bef0ff78797c3ebe08df0e6f87b7c13be0a170f19826342af2958957c487f342e5a092d05cfa3e2418bdaf89d9c4a1e24173d8f89c784913fc3f3e0c510597ad1c4977afb811e0f61e2614120a2d5a389bfdd96821f9f062882cbcea424b212eae6ce263dfad3898af1826d4177617bb0fb582bac2e8e15fb0ac382874183a531704e18570c14a609d30644929832b131ca105d082e7c2e5a2230c2c4c5a257311f9898583afc2373130c010f0e82ffc3ffeacf10f1482ca43e5209970ecb857dc2fee1d0f064782a3c3d1e158f0ec7832043d02159d0fce87b9cc8fa1e3304c6a622439420ba12afd8203c3a661733059987ccc1916150b0b968578c18ea1efd6244b5884995e09c30ae18260d73e258cf50f887bec13f608c50fb5853ac2dee0c470b83b6c25dbe217130f41712267a320a1d17508270c81ce15c2cc44f4c243f9a568b0b96824b4101e1e0f4784ad1c489fefb8105078f07c18a214f6df84c578c3df61e87050e87b0c14a668e0c784c2c352161f7098af1b1c242e861e43061c872943d25c7098af187b0c2b720c8313c176c2612ca15e30fac8320c2ab21e930f21ac9c429edd3098af1831d5ba120a2d06168203c3c1e1efd5bf8774262bc60c7537fb95a2d3fe21e0f227fbee051212c1090ba387dac2db61efb058387a1c143a15c30529825242a92425ac484c2ef43dfa3c1f0407853dd96820c510507704272c121dfb0f758761c1386d6090407ad1c4783ecb410a7b8250c141dd609851aa30232c130a1d060e82db534121f6b0f43ae8262b8658cf04e166826141209650e7d94c5dbfa20ac5046282bdc2dee0c310ed8873c43ce6153305b987bccdbca0b89044482694a2e98c0984b28578c18ea1efb04fd857ec3bf61f6b0a7582bac3dd615bb04dd85eec3b0e0b550ae18270c136a0c350b218250c3d2614f7064185ee4783ee0710fbb67fc62bc60c7546f882ef4c47a080f5bf8d32bdac4215c304e1ae7c4b19ea1f10f7d827ec2bf60a15046287dac29d60aeb0add8311c3db617070bddbb7c42e2616430f41830d410721e5105da7b7c62bc61e930b319f96b1be3aaf1057bafbc43dfa4caf6b108570c138609036cf8ae7c7ce021746ecf8c578d43e208c52be185bdc3b62cb210a7b8f10c3c866bcd0fbb687c62bc61ee30b718728c46a1bef18407b2d04141ea2f10fb585d1ca62e15fb0efd82bac3dd6081b0f8d85b843ea217110628853dc9e2215110fbb6abc77b6209a30407b2d04141ea2f10fb5af3c3c5e323e10f7168bc63fd61d1b0f7d85b847f81bcf184bd85d1c3b1a8701298b6b3c617fe1fff5078823442b2e1e5705ab8275c106e0c370b1b854dc3a6e1ce70f19826342af2627f0f7e8235c17420a2d236798c2c39ada0f184b282ffc3ffea2b10a7385b9c3fce0c170a8b85c5c3e2e08970a4b8725c3c66ca7105d082a84abf616170499874cc2e6608b30546854cc16661f330a59879cc39e609f30fc587dcc13166de50f7e85cb4d87e1e15063c859e43bce15e768d887ffc185a6daf05f3875e5c2e23a630575857ec118e5317050e830743c2e17ad05b6a334559a22c20f0b8c578c3ffe1da3713885f9c14c60c636d3887b8c3c8e15470fb582bac190e17470afd8561c3d265317050e8294c4ade0ac2ed38c78742bc60aa30f5197d7394e3dfb105dea81c504e1b2718bdc87a9439d21d38f138c25943d4a1ce90582609c63ffee3b1361f876e43c2a0c790b3c8779c2bced4715a38c28b49775d47184b287ffc2c2ee071048baf6c500c2d62105f385f9c2dc61ca90f52873a43b621da30f4c8dc641109e0718616ad54340e31fff0fe695a2cc47a172d0b0b77ec63ffeddb167d882f9b5f63166d04a973ec7c762dbb10b9687ffc3dfabdb1361f8245c3b720c790b3c830b56761dbb18fff8585c145aa3810edc831e42cf2b3b18ef38579d1022455af1d8c7ffc3a1a0a8d2c80b02c42c2dbdb18f7ea6e83bb6309650fffb3ac42c2e0a8d0b9687bf4d87e1e15063c859e43bce15e73a908f0b46cfe080b060594c842a660b330bc582bcdbd62d1b1848bb588500c216e30bf38768c3d4a1ce916c577ac6186273cf294382844dd9dceb1851ab9ac5ad620b0d605875ac6b2020a2d51c079ac63ffe0c790b3c8779c2bce75211e168d9fc101653210a999b795c56273cf0fe8828b4f5c9e2b185168b4fb45630bff40588743463ce56012c8082634174215ff051b85a3c393e14df057fb02c329630ac504d18738b496308c505c2712c629d60a86c258c5d1c3ed61efb0f3687fb331631e1d0aae877f42ff61f6b0a837c2c6118a1f84d858c728c2d465f5cc858c58b4b59de0b18f498728c3dc5c0b185169d33b016316330f0e8578c17fe8dc17498a84c43f9aa73106118288c3bfe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74610fcf94ebc2da609d3041682c343eaa50df0e5d8270c3d860b4b057582ef412060b330aa3a3904766217b305158738c2c221e2311d060166100209650af18266c11761e870f2387fc43e2a1dd30f498bc843e8e0aeb0a7587a6c15f60a8762cc8270c3d86f98905de8240c13da09f50628879c4165e431d0416876142f7214a90e7185e643c46080b06058cfa42a660b330a6587b2c14561fb53cde875338b33090d04dc82d0bf3331e1d0af182ffc3ffece9906118288c11ce1d370eff8725c3c6608ad111c82874129209c5177c8c2842ed61f6b0f238738b9d33523d05ff87ffdb53215151c80878cc2e8e1637044b87dacd302365ced4cc2ffc3ffe47c9794c82a7ca5c20816f94cc2ffc3ffea8990e738225d2932627ee14cc31d4bf866ca4fe4cc266c3b36dc998fb582bac2e8e15fb298b7326618021feb04cd82b843c421ff0ca4cc22b4138a29d1114f95a04492617fb050e87dac13366a1ed44ce9c65fe328098c44cc252412da1f511fd082c6c2c8614eb0b839a383013308ad59f47fc666142176b0e7587dac15d608bb0f7d8231c115a09c56b8cd4c5c143a53af060e69c6617fe78cf0b1b61c6617fe1fff059b879dc10ee1eb70adb855dc136e09770b5b82a5c14ee1fc70b4b82b9c2f8e1e33500c82634146a627f05deab06439420c89628cb04643f9a082d6b8085edb8a3309650522855143c8a1cb7055b8a7443cfa24930f9285fec3e2a1f6b0432830edb4e27abae08ce4064294aba1906008a7443ec617fb0ffd94c0449261f6b0a7594c4c3f361e1b36b085884c2c227a11db06e86610020c0114e885fec3ed61efb060e94c4c2e22162136b082edcc17608c50586a740418820ab70f80821c466b1ac19eb6887f3419121f6304b2bc0642a8a1e450e5b82adc53a224930f9287fec581e1f150a758219415f63b66f80ce40642a2231ef0fa86406612ca57e7045b6806617fe1fff67f4879dc2aee1db70573878cc151ad130e7f4c2ffc3ffec7e9044b8725c2c2e1e330546b35838fd30bff18f3b8fa4147e08e10f96acfa42a2a39010ba3882246c11b3e984e2b4fa667f23bf9050e78fa63c6608ad04e28cfe4143a3bf91850823843c7e5300d6f4c2ffc2ffe1fff0bbf823fc29fe1cff04338319c3bae0bd70b878747c163e155f0eaf82efc2f7e0b17063b830a41466a1e8c8f4c32347c81e1e98a9889ee343d317ff7b64874343d1a0c8d0fefb33a4167deee984cd87dac2ff60c870ba3bcba36dd3a0690f4975ba62bc6176b0475873ac13d61f6b0a7582bac2bd61e870f2382a1c118e0a0778347cba7a5d21e92d974ca7443dc5d2e98ecd85e6c15d615eb0ac382d1db9d216e2de74c7a4db9d3a0690f71673a6c0821f6d46b46b3a618c61e92e674c200412ca17ff064482e25d4d20a450b7287b943aca08e50aa28791410de1cef0f92874c5f2d21fcd0596a12a42d7e1f551ea985e543a960b4b0465854cc16660ab3049982dcc3de6090b04458272c3e560a6b053985c2c14561eab0f058af4c7a021f6d56b487c053ad20c2f51b4822bc2f4adca90f8a68da613c60a9117b38283447a60b837e54675a71ad21d592c166b5a6112217b10e64635a610020a9117b38bc7c47a657eb0f808740c18220bd8fcb4c8a8d6cd2200704cd8566c3b36179b0fb5853ac15d615eb046d85fec190e085b0a7d85c1c3976158705a38a7443e2a78db701485e952f51b6699850875442ed609eb0fb5857ac3f3608fb0f238281d87521d48f534c578c2ffee5a90e508c2842f421d510bb5823ac39d616eb04f587dac29d60aeb0f75857ac13361f9b061d822ec11f60b070f438791c2d360a870463820ec140edba90437beea5df520bbd04e2bc1a62dc61ee3503487a4c65a630d2d034c78742bc61f930a5185b0c2aba0a4312b77bea65fa609c50bff8c84c185e4ce1049ca5ea653a216e30f71895bc908216c2fdd4c7f3509522552edd4c73143e4a1d310f8a875253b521ff10f38b4ea62bc6086505428dbe43d25c3a9863aac52453a21ee30551875b33b5315e3063a82cb453a21d6d1b7c8214c3ef216850a71796a7b1521fcd4254b26a457a62553047c873143e4a1d3158d4726a6126615330ea58f54b635309e30bff9f14461ba9d010faab2d043a960b4b0596854cc166616bf05b985a2c2f161e2b0f95829ac14e60a2b0f5585e547a021d791e0f87db4115edca90f8a85a942f4a1cef0fd8874142f9aa6a16154c5e8c47a6fca9858987eb46c65dca9845d852ec15761f6b0a7587bac11b617fb042d87b6c29f61d8714e8b80a3095317ff0fde85ef44865d8a98af185ffd18520bbd311e87cac115614ab0e5582aac138a1533059987ccc29660ab304058562c3a9615b304f987dcc2cd6098b0e598f40457a687295214821bb0e5317ff729482de556520c2f0a52b0ca3565309650b12872a4a36e14f90f11857443dc63f23060470ca6100217ff0a88b68a42ba20b310b5f85e557c5216f90f5487c0429aa082d0a5a794a62ffee1295c94830bc294ae928dc94c25943f72162532577a4a62ffe15116d1485744166216bf0bcaaf8a5ac51e129840087aa48ffe1f010a6a8f44b7c5309e30f118748c3dc60b130f238554c3ed63023286f758a612ca1ef90b7c8539439ca1e99048285c44db9dda298af1830244546099b0acd8766c2f361f6b0a7582bac2bd608db042d853ec3976158705a387c55c05216e30f698be8b185309c56a147d0a610022b130f80750a62bc6fec94fe4a90a6400e1f2504cd8766c2f361f6b0575857ac2e8e1cbb05a387c543dc616e305519626bc0530c750a88875243ada0c8340a485d65c7019fc98bff821bc3c3a15e30bffb8f2457a609330a998752da79216bf0598830241336179b1ecf87dac2bd60a9d0ba382d1c4ac6e0b0e9e4c5e54105a2fc8f1e4c20042ffe25531909830bd1c824ce11e168d9fc9642080b06058f4042a660b3305488272c3d66a9c90b5f85e54396a14d50f80ba72618223568d4e4c2cc418121f550fb68f67c396a1ff5041e829d42cea) (ReplayFast.packedGroup 6 0x14e2cb82c30043c3a15e30bffad4143e1e0a8f0f408567480ca155b0ead82d6c3ed614eb05758586c39f617470b83872ec2bf615870ae18270c99960c830f498274c4f42081cda82c78742ffeebf90eaf8237c3dbe099d0fcf82c35d20a1ca154827a417920aa905b7fb9437b920b33e50b50824cc3a6617330459854cc16661f330a59879cc39e616cb04f987fcc3f1615cb0fb98732c2cd6098b36f287d551ff20b6f52028746c1636171b0f8d8226c3ed614eb057587bac2bd61cfb064385c1c3f0e0b5b0aa382aec3bf60b870f2c825642b8609c3050c9332c4ade0c6906418568c29c5a4058fa885c443fc2151105e79b6bc3b5e9ff94802820742f5a2ea10f7a8240c2b85900584f1877ecdea21eeb04c98761c1626176d133867fe616da09c9133887c94e8c18ff984b2876c429e20c310be8875e45242582f0fb6826943f46dbf9c66887fa43a09ebf98f0e8578c9dca0a033d327cfe617fe1fff0aff8559c3ace0a370b1b85a3c3d1e1c9f054f8537c2cfe1e7f057f8225d42724cd50f3bbc2e43f9a1ec504008282412ca0bff063a824b42e5a09bf051f85e55f8f21ca11e12825843f42176b0475873ac2dd609eb0fb5853ac15d61eeb0af58556c11761efb058385e1c3c8e1cc70b4d854ec16761dbb0f3d8291c14f608c7041d8281c10eabe396c7c822fca1be1d4b05a587d2cdfee15330599852cc3dca1d650472a33e612660b730f7982bcc3ae65d01044487ac43eda08f156b49ea93b1f3096505ffa7de43a8a09450b3787bbd01f20a5912c087a8c29c615851ee9603e618ea0969063485a0c7cb59f79d25c9bfddf7021e1d0af1b35e42bda0aed0b7687a4c2ce20aa50f8ab8de414b2cb790aae8528c3bba0952e5bcc31443cca0a6378588538c2bf21778f1bcc78757af2155d12c0878643cc9bd798f0e82a74294614e30ac28598b9af31e1d040e85eb58af20a5937808578c6b52150ce2bcc78742bc68979054e85f74106a14e30a8682b4c5e4189798b0e8787417fe155d041e872759cf21eef773c82ad45e4217550aa185433dcf3161d0baeb99e39cf315e305318538c10a656a10efc99383ccf30801050482ffc3b627dcd0ea692f34106217d10f80855243e2a1711062885a94395e5f7312bf82224159a45a4fe3cc300412ca1e1d05ff831d54e7299b90e8d85c6c3e3629f10fb582bac3dd61eef0bb5874ec18f6167b0bfd8311c2e8e0b5b0aa382aec128a1db1043a825643cb2dbb947dc822fc6b0208410ab4855742d7a15bd0a8663ee61802096505ffa8ee46ce6084104b4859a42c32166f46dc878bbb7731e1d0af182ffdcb7208bf51dc8d9cc153a17dd0a7185b4c2cc5a3b984b28787417fe0a690ab4879a43c5e155d0b37878651b730c310b12872bce55a1ea52225796e62bc60aed0b7687a4c154a1f150b5c8799333731e1d0fa8b9ae5757209c90fb58556c11761e477e5c878443c9209590f2c87c547c820c510576823ac29d60b3b0f32896042b0a17dd0a7179ae7d5721f6b0bb5b1ce46542081cdd5cc5dac39f6407d455c7aae63df62c16d55cc25a43cd23672c55cc578c3ea209c93925827b455ce1e490ee98eb7c3cb1fcb986008746c2ab608bb0fa8825643cb209c905908730457361e490b5c87c5349731f2b0a5582aac2a661f330559879cc3ee61cb336f28cf94ef9df0b985ffbace4147e1ec50516b3ce4784a176b0e7587dac15d608bb0f7d8231dae31cf39d39c8977df9221f6b0bb5873ed8e72c338d39cc2ef44fbdc7398afd877ec15d61eeb05ad87c6c41e1eb39851a85384412e9d397e4887dac2ed61cfb0ba3b74e586730a1d060e94c5d7a731ec56fe8774e7f8a20c00ce9cc5bf4682ded3984e285cdb5a735e3d0f80734e62d9e8d39cb64be6650e31b53984fe8738d2a731e4704a38551c3a8e1f6b0a7582bac3dd6176b0b838561c2eb63c251bf87c4e63ffe09e74b64bf8e3227387190f9b784e613fa4064d09cc2ffc399ede397f1cf3a650e31be39857e8da5bbc730bff4b648733bdc73d6395b1c88a7b9c730c1d1d9fb58e56c7309fd05bb758e63df615fb0efd87dac15d61eeb0ba38551c3b0ea1f104e17a8e62f2a082d286f728e613c60a6b0eb598ea364730c8905c4a50e5c47309c5511cce0c558721d9b7e4c82bac397615fb29d782873587334890604877ec18921eeb0f8d87d4328730a0904b28728411c20b9f626c829142dca1ee50eb2855143c8a1daf05b787c943a62a3d9050e830743cda0b6d062f85e550fb20bbd311e8ed14115614ab0ff882ccc3e661cb104f987dcca2ea0888c3ecf57643f3e0b0d29d787d5439761cb505758752c3b3617110a9987fc4396294d8d1ecc7bec13f615fb05fd87dac29d60aeb0af585d1c14761d9b0b5dad767e3b21ff0eaecc27d5f9321ff10e58ac7643df609fb05fd87dac29d615eb0ba3828ec2d76f1d992ad87c5363b308010b0e8578c143a0c1d0bd6879b412da0b6d05768317c3d262f210bca820b42e8e0aeb0fb5858ec3d0e6f410bd282a142e22090d059785fe4100a1ec30a548788c120694d90a99831cc101616cb061585aac2b321d4d0e6e85ba42c621c9d0520852ac2dea1f330e6587ed329b30a0905b987bcc56cdc4d984e28578dd4b21efb04fd857ec3bf60bfb0fb5853ac15d61eeb0af58586c11b61ddb0e9d859ec2e8e085b0b2d87b6c16f617070ecd8551c3b0e16bb5daca5d66177a09c30ae185b8c3dc60ad317a86ed67cab29d5971acbcd6412dadd5904168317be6b315e30f499a3843c861650f1acc52942ca21f1504dc852e42d72c708eeacc2cc42e999d598af1ac56415da1e9304b6820b418be0b310e5185333cab315e3732cac56415da1e9304b283144121a0b2f0f6185ee419065c6905e76c5662bc6150d06288590c3ca217590f49825b4154a1d490f8a857443a621e651a11876bc3c0a083939e782f3bccb315e33e28852942a2216510f8a82994dec21e92f52cc20042bc61fff050e830742f5a1e6d0b24825242a92096d062f85e5500b21f6b0ba394c5c3d26)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f16e3f2c5ffdc2c987e58b1482635aec9bbe58fff8728467ca15a10b50824cc3a6617330459854cc16661f330a59879cc39e61df30ac58752c13e61ff30fc5824ac3ee6098b04159b795b9ca179550f285f9d0bcb0a0904b2858745f921db10a78830c42fa21d790444960bc3eda09a5051eb6fe343cb1fff0f028f0fc16f28ae505f3a7b96747e155b0ead82d6c2eb61f6b0a7582bac3dd617fb0563872ec3a8e1f250af187c5410ca1e93179082a8cb2158ae5850482594db5e0c310a7887ac411122c090f1282c8c2f5214f8ee72c28243ffe09170ac6824b44bbec0e505f383225c1ca349f05c4879b411121fed05b6ba394b3c290e4f472c578c3ffe1fe50a5282a943d262e4b4872e33443bcde0e58fff9fd942fcdc0e5bc6d8791c3a8e1f6b0f7585d6c12b2aab90f2c73d962ffe1fff0bbf826342e2dd76585ff85ffc3ffea36505fe8799c106e0c8f044f87d7c18fe0aff0f7f85dfc2e2e15790f1993b952d9208ced1b2c2ffc2ffede650a8a82c5472021747046387dac15d61d1b0aad873ac100e85654cb28757c3c661cdec2b2c2ffc2ffe1dff0f19873fb32cb17ff0fffa05943c660c6705eb87c3c162ea16570b2e5b243e9da1659e1288c9c41e1816585ff85ffd7ccb1633047f7799617fe17ff0fffa99943bfe1cdf0b7f823fc112ede390f3cbcfe34ccb17ff0fffa96952d92174f052785e5c124e09e70a678793c4ae21f4f0b6782ddc159e0a2d583282314158a084f0fc7a919439421db13956830c43a9e092d104b8a744d95e24a0d232c2004bb8e3fff058687d54dfeea9050ed895f0c2d6a085531e6ab4e360cb229f18f794c05bf4a5dc70aa7953a43a9ebfa58bcaaa413bf4b09650e508cf942d4254e90fa8a47a412661d330b998753c3fc2171139258553c2a660b330f9985e554972178f0586879cc39e61d4b0b658322c2b961f730e65859ac3eaa2fc936f282ef4e0b60b8f05dc9b6bcd35a1f8f0f7aa7fe4c6bda5a5844c825e43c3a15e30fffb29152d4a165d0f2e8308c144614930e498239c3a6e1e9d0f898725c3d8a09fd5a9c8538c3f9a1e470aa3b71143ed60aeb0bb585c6c80f996a58fffa2a94294e09570efb87fbc293e08170f62baa9670f208bb130c916f3154b1e1d0fffa8a9418ba0a5d04b3a4113454b08010600825943c3a09e30af185ffc3ffe80c504ca8565412ba1ea70eaf87b7c1502098104ce85e74142e1ec504fe828b5b88acf85062f85e554972a1250f7d827ec2bf61dfb05fd87dac29d60aeb0f75857ac11b61d3b0ba38596c3db60a3b056382d6c2a8e1f1b0ec385aec10a215c304e18260c1286164305c482cbc3d260993052982a9419061f930f8aac094179e14e30b528799439420bb90ac285a15f7020a597b62ab094295208e90402857442e226c2d3f1187ce43e021fc10e78879cc2a660b730535a4496524208ed0589684962bc6dfc50f438261c2b0e1d8705c387dac29d60aeb0f75857ac11b61d3b0b3d85d1c2cb61edb051d82b1c16b61547055d8226c10a222c1298b82db42bda0aed05c487a4c154a1f150b52ac0943942fb817b6283145584b0801059785d643cca1e0574128254dc7020aa305e7876bc18629ac50ed4b27143e01e8258af18320c3f260bcf60e28538b604b09590f2c87d44189215110628823a43cca0aa362e277f162b8609c304c18250c2c860b2f5ce28728467ca09330b99854cc3e661e730fb99b7942bc60b89149087ac429e215d10618876bc3e4a85c50e8d82c6c2e361f1b0fb5853ac15d61eeb0f2d85d1c14760b5b055d87a4c3cb21f150fc987c658b8b0c850402617163ea209492f856e717e58a1f6b0b3d85d1d538b090d1160727162b621cf10f39854cc16e66de5149087c4529b1c1c584008768c2b0a0a590a54b1b141062414b0f8082b542f99f6c58f15824ac2a660b330f3985dccde4dc6c584009f88c3e0215b1056aacd13358b0965061885894bc5a7b0b1f267cb1611760b0706448578c18eafcc50f418294cbe15fcc584b2858742bc60c830a88852943d261f150fa390c742e2216a50a75852a418d20b3b0ed78799418621e053616978b4f6160b790b7c853e4164614e50e4e9842dda01c0c5848683073018b523d0544830043c3a17ff71a287c3c3d021f9d0f62827f5c272155b05ad87dac15d615bb0ba3857ec2b0e09c35d0487f35b88a083504869bb73668b17cd0e788ff4c3c55e3458504825943ffe0a2d6e22827d47cfe1ec504fe93b94919624933bfd8525ca9d2630b048b8728467ca7b4b0499874cc2e6608b30a9982ccc3e6614b30f3987e2c3ee6098b36f2b2a142bc644dd0ae18270cb1ba1f6b04a18590c2ab60b071e3489afc3cb248410ffd8594c14a614e30a7587c54103a0b3b0ae4856143cc9ca458bff87ffc3f4e15d705878257c2f7e0a7f05bf8745c402e1ec5301e77116a47a1e1d0af185ffc3ffef9856422859743cba0c2305118524c3a6e1e9d0f89873fc392e1dbf0f62824b56a71c8458f0e87ffd008a0c5d052ea4116186e1f170f62827f5d7f1804584fe87b15bf09bf85b1e6978f3bf0b17ff7bc28757c18becf858496a3e17ac7224a0fbc2c30042bc617ff69c282e0417ae09890b6b88a7c767e092d050e859b494c209d30b698270c5fd23a62e9c2c5ffc3ffefd850a7f87c3ccbf60b16fec2e561480ca1e0f0aad824b43ed6ce396b1cae7c439f6bd39050e656163ffe4ee552c2d53a4122dc5858bfd85d1c67a1f9858504825942ffe1fff05c685e55410a1ce70f738285c162e1f170a4b8725c3c2e48cb0f62827f4453e249354828728467ca7b4b0499874cc2e6608b30a9982ccc3e6614b30f3987e2c3ee6098b36f2a3215950b1e870ac387dac15d617fb05ad8ebc43cb217e70a74876c429e20c310be8875e4111209a50e82632162b8609c3524287dac2ff617471c54692163c3a15e30aad82c1c12b27d8b0eee87fec100e14eb057582bec118e4ccb064185f646ba1a0858544878742bc61ec504fea5c142cba1e5d06118288c29261e9d0f89b5c172a72) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1d060e82bb45e420aeb0b1d8211c2a8ea6750fbb87ee43cda164904b6855242ff20af70ad1855143dc60bbd2e34699d62bc6094904b6855243d26202d041c669d63df609fb0afd877ec3ed614eb057587bac2e8e1edb051d85c1c158e15470ec3bb1d42a222996f63ac25943eee1fb9423a89fdc90821ee30ffc82ef415ee15452e34611d612ca15e30f618570c2c860bbd0f49971a412da0aa50aa28254c15460af6f03ac2594141e0b0d65da879142a8a16f7057bb5ed413f614eb051d87c943a6217f8ebdac2874183a89b57dda69ed62bc60c75052987a0bf76b093b0e7d827b5376b15e30ee985b4c1709cbb5eb5a82874183aa3b50ec387bac157653aed1dac578dbd6a0bbd3e28a74048bc21d4b0465854cc15661f2b0f058f07c29ee99b50f618274c12da1e930ba387dac2db6e380ccdac5d0d636ac7090eeda26d63ed608bb29d76c6d62e8e1f470fb5853ac2db60bdb0adc8bf043fca0838ef5aee8242e8e1f470fb5853ac11760b07057dad4d3ad6b15e30f7d827ec2bf61dfb0fb5853ac15d61eeb0eed85d1c3db615470ec3a5d642bc67c514e80917843a9608cb0a9982acc3e561e0b1e0f853dd8e12f7090f219af342b85b4b584e2b52d6115aa238ca5aea2d42d8a1f61062c82d6c15d6171b0afd8e283316b15c3546a8270b516b0965063a85cdd4cca0a450ea282bdc13fae1390aad8756c16b61f6b0a7582bac2b760c7b0b3d873ec2e8e1edb0b83872ec2bf61587043a8570c1386083554e29332c2e4a35c4d59ae4cd4178e08a70bd393b951a721e26c99ae08d51a720acf0467875dc169e174f052785e5d1a6af5350516a44e31a6bb9357a9ac25c58a69b5358644b54d62bc622e904f6852947a41c53594ff94c05f26b30a1404c6e4d612ca91395332829143dca1d65047287514128a229f124994c0463de1f8f0427953a43a9e17956b1a93d74c49e154f621a8bf2497b233e4eb1aca7442ff61ffb040387dac29d60aeb061d82c1c3d0e0afb0463a48d4581e531705b187c94f57592358aa7b08d5446b1ca1621a708d7486a1f50c11ac2265d86a159704fb8543c9dc9ec35e522b90d412ae151f15dc87addaeca0a45781a790d615124ee4d21ac32254fc1c4358400828242f2a50df0ea582d2c3e9615330599852cd19f1f035f55293b93606b1e1d05ff85ffc3ffe8fd5062e8259c2dfe1f7f0f8b878cc131a58ab7bf2830fb1fab0c0105ff85ffc3ffe523d55ea85e0417ae16370e73878cc131a58ab59ca8235b57ab15e305ff85ffc3ffebed5051aace542efe08ff0f8782c7c3abe17bf058b8995d03aa1d0d064682cfdf6aa1ec567aab995439dec7957b8a85b8c3dc60a6306318788db4e21e9304378728c2d7e17950618aa414e55a33e50f588b02303aba3650b8a9dfeb7dab0bff0bff87ffde5aa08ff0f878757c162e1fdf5baa87a3429c215150b8a8e4045d921747046387dac15d6155b0e758201d42c9f2d58b1982ffc3ffea2d50e6fbc35345ab1fff7a6ab035521aaecd518f382a342c2decd58fff962ac101eef550b0b7d35618021e1d0fff87a54132a1fef04af8285c173e098d0b14857f42e5ad388d46ac54450b8a4ccac46ac57f5a711f0d5844b858a463cef3f8c86ac7ffc3a2e9f550bef7035617fe1fff054f8205c183e9f5598f3962abdeab162918f393b939eab0bff0bff828cd7cc9b75585ff85ffc3ffe08ff058b87f7c3d1a74dafdaac20042c3a1f550ed8bf555520a4bbd37fbb2d043f2a08550bcabee54393a1f010fd18ba7bfaab0a090b0e8278c67ca15a10b50824cc3a6617330459872cc2a660b330f99852cc15660c730f398752c2d9609f30ff987e2c12561f730b358262c10560aab36f2bb25429e22e9f0ac687e8c2f467f650e4e82c4c12621f9506368540c2f121ef4f32ac28242ffe1cef7b8aaee54171a1f5563caa715467ca1d330b99822cc16661f330a59824ac3ee6082b0ac6992b43eda1eb10ae66715610020a090b0e8278c2bc617ff548292ef4dfee1f95042ab2d04393afb95051e87c0412661d330b99822cc5d3e1533059987ccc29661eb10f39824ac3ee6166b04159b7941112158d0b7882f44139a086f0bb68268c162614e304c9ab3a38f2b08c727d28f0fbf72b15b15fc26ee562ffe16bf0bca872b5520a177b0fbd8728467bdb395850482ffc3ffe83150eff858dc3d1e0a9f0e6f879fc15fe08976f1c858a43cf208996bb2964043d8a1633544aba254394233e50ad085a8412661d330b99822cc2a660b330f99852cc3ce61cf30ef98562c3a9609f30ff987e2c12561f7304c5820acdbca92950496826fc2f2aec950f7782de515ca166f1d1f82d6c15d61cbb3256b2a5617fe1f6d466887c94e05a1caec94ac977d592a0bff0faabb254137e158d607297d942cddec958bcaa1793592b15e305ff87bbc16f2f7150b7187b8c14c60c636d3887a4c2cde1ca304df85e5515c9e895f84aa4253512ba7395f1c8ba047849f09585ff824b57f4a09bec84ac78742bc60bff7d8a87bbdee2a16e30f718298c18c6a9050bcaac2c4137df7158f238751c3ed61eeb0bb585fec2eb63c251d787ec561002161d0faa9bfdc3b62a90565a098f343f2a08550bca978f45a661f01051e8ba7b062b1fff0f19a1f9439ce1ee7040b8285c3a2e17170e4ba54536a2b1fff4b648279b2a2b90150e86964043e1ad015044c87b1412f209fd7c0aa24541052bbe4c48af045429560aab0f9982acc3ee61cb32dfb70457142a17330f9987dccdbca16f10ae897cf43ffea9052690bee04172a6e4b048b82f9c125a09a33c6d8791c128e1f6b0a75825ec16f62924c50af8854752e1d4b0a9982dccb7ede215840085874b7ee0b730bb987dcc2a660b330f998752c12561fcb420a87c0429aa14b50fca85e559fca1c9cc20ac21555209f8158f39875cc2a6614b3049985f2c3c561f2b0fa58cf95c029d015cb6497803202b08296bb2780561002161d05868ea5d520a1f95042a85e54393a1f0167f2c56342b6265ccfbf2c2ffc2ffe1fff0b7f87dfd0fca) (ReplayFast.packedGroup 6 0x15fb0ac3a62d43ea186ad8af18796412b214e9050c852a418d20b2f05e7a94b42e5a092d05cf8317d7a5a1eeb0f1d87cec15761dfb0ea38531d615a15c30f438261c170e1f6b0a75857ac2c36165b044d87d4412921e490644820743e2a16510576ac0943d25b0ad8481b7cb4130e14eb0b8389fdc90821f150ac28538bbe5b0a0904e1b90b4130633e50b5082dc412661d330b99854cc16661f330e7982c2c13e60c8b0fb982f643e725aad0ff08532519a21f9f0f92a22643e2a38b10ac282fe429c5bd2d8f8d8761c3ea215c304e1b90b43fc2171104818260c2b4216a136d6694b6ab161f6b0ba3a24b43ea22fc10afd9bd4415d60aa33980624b63e36089b0f75857ac3bf60b875d04684b6394214e105cfb90b43d0e09870ac38761c3ed614eb057587bac2cf61cfb0ba3828ec158e0b5b0aa382aec3bf6c3390af1824b418bec4350fcf88b0416da15ed057682e243e4a1e930f8a82a8c12a614e304818320c179ee1cd0b88854cd29b20b730f588a483c85b15c304e18240c1306a02d0aad82d6c3ed60aeb0b3d85d1c2bf6ba0904968317d886aa9c50fcf680b75f9a8f85062fb10d43f3ec0c50b2189c65db99afcd84968317d886a1f9f0b218250ddb9a1f6b061d822ec160e1e470af1831d417121f250f8aa4f343d261e83063485444863993cd8af18264c3f260c830a7182f3c3b46e1cd0a99b7b33db9b15e30b3d85d1c3d2609930fc982a9419060b8905e7ae73415d615fb54e26e7362c7615470a718768dbd9a153370e687c542d7615eb05fdaa713c39b15850b4282964100a14a90ae8b3b33bd9b09e305b9829ad224aca38e766c79cc161608f105ec856c4ba0596cd852285b15606a15b6e366d48f417fe1fff6d46b9a35831a14e70e7385b9c3dce1fe7040b8305c2a2e1d170b8b8225c292e1c970ae3962ac2c2ed18d4b26b9534b30209fd06009ed2dd69a88cd0f438561c3ed60aeb0ecd82d6c3cb209591b3985b04731188cd8ae18270d8b0a1f6b0e8d8556c11761efb058387964fb161ffb0403853ac15d60b3b0463ae825490a58dd65ba8250c4feea7b50f8a820742b921e6504c2885a3d69b8d4d0fb585fec2e8e38a906008561c170e0aeb0af58766c16b6089b0f2c825642ad208410f90887a410118d4d8f0e8556c3d0e09590eee8570bca9b1e1d0af185dac11d61ceb04f587dac29d60aeb0af5822ec3df60b070f4382bec150e08c7050389f44991641370ae18270c5bca4ccb054e82d0c13a615d3040e855243e29964d84b287ffc15ceabd50b7287b9413ca1d65047287514128a09fd114f8924ca6020be70bf3ae6343942bc4d0f0bb10d54b09bc4d8600a41343d4609697c2687dac89ba09870ac3853ac15d60a3b040d82d6c2a8ea84cfc26c30043fd6155b061d8791d509b0a590a71824843d0a1ce10ba083013209b0c010fff831d53b1a1f6b0fcd830ec160e1e870f238570c138658dd04818260d4f6a48410f418579c4fee081d0a718264c3e2a0b6d0ed185a1594721ff9040297f0c2a6614a90ae8821043ce60b0b047885704ba060bd8cec6c78742ff61e07226e855742b0e151906218298c15d676e3040d82d6cc54a1ce0dcc6ded2c747e3c3f0aad82d6c3ed60aeb0bfd8561c7151d18d8fff829142d8aa6650573706363c3a15e305ffa5a343cba0c230511874dc3d3a1f130eff87b1413fad704cb46f5435e7f1e68d8bff873fc3e1e0b1f0bdf8995ceff5da8d8bff87ffc2a2a390142b285d1c118e1f6b05758746c2ab61ceb0403858cc17ae1f0f50b282c5b391b0c0105ff87ffc3f9a890d4a86be2343f0216270f478763c3dce1e336a867e23617fea88d0eff8737c2c66f3f8d446c30043c3a1fff0f19b3c343d2a09950ff78257c13be0a176f86a2354173ddf0df786828b42b6def0d8b6287d854471cf0da91e87ffdb61a1ce7040b8745c392e58ab0b0b828b415ce09fd240f76c363c3a15e36a868308c14461767049b874dc131e1e9f0b6f855fc3dfe1e9d0f89ab4342aee9911051aa34335a1b16c50fb0b4fa31a1b09715332829156a71d50dcffab00332a1b17ff0fff873fc18ce0bd70f878757c162e4cd5063bb3d54145ab754c486c5ffd581ae10d63f2a44375bd21f4ef086c7ffd6c1a1e33570687a9c2eae1fef04afb9834142dae0d8fffa34e413ce09276e066d83617fe1dff0e6fa84e3cc1b0c010f0eb7034112a1e9504ca856543b2a0aa70eab82fdc17de1e5f0faf87b7c13be098104ce85e743c9e96c9591c856dbb81b8d390b67a7fd5e019ac0d860082ffc2ffe1fff0fc08589c3bee0b0f0f8787a3c3b1e1ee705bb878cd3fea96c9040785cdc11c2e238f806e34e42e9e0a4f04a785e5d401b1efd2b1b70036b156c0d5486a8235c101eef54cffac28d52fea15c50f2b857dc123e4ee5469c8313b2febdbf505ab85fdc2fde165f2772a34e42c9ddbf5d9fa82344132e16570f6b93b951a720b96d9fac30043c3aab350f1482ca42e521f2904548309c3b2e1df70e8782c3c191e158f064087a042b3a1f9d72ba87f35e9ea8af5747a832242bc6bef50fb5822ec3df6f989050e8307413a6096d0aa487a4c3e2a1f476258b16637deb1cfb577a828743cdadd74d77ac259418ea09fb0efd853ac3dd609bb0b838761c3aaaaaf50b9ba63d42c5a0b45771c8783b55eb22e91c08b75d315ebe8f5064485444294a08390b6d87b6c2bb61f6b0a75877ac39f614bb04fd8261c110ed535060e7d3d7b1ea15110a52820e42db61edb0fb5853ac2e8e09fb298b763d7d1eaa8f4cc7ae1f942e6de8f58516bb4e351eb15e3063ab55d43ed615bb063d859ec12f61747043a94c5c13f615fb0efd853ac15d61eeb04dd82dec2e0e0ac705ad8551c3b0e1d5565ba87a4c12dae13905bba5b242e6e9d7559ba72dd62bc617130b219638366eb15e30f4982a95faea48410f7185d0c4b7dfd7584a98728dbaeb082d0f07675d62bc60aed0ec687a4c105a096d6eac8783baaeb1efb6062be623caeb09654a5a82ddd2d9217375a5a87284138a08ad0644b81d534ea))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e4704a387dac29d617db060d8216c14765e5b0ea4879a418d20b10e81ee88d44bbd903d84b682a8df5b9a03d86008578d93ba0c8976ee85c4c10ca1ed35dee87dac153617fb14e885b8c168e15eb0bcd830243fe21e210f386ef761802099b061d85e1c3c8e0c090ff88738c2dc61e2104fe8a7443efa835d06038568c3e821eeb5f2485fe3dbbb0c0151ae830243fe21e2152ee8bc8415d61e9b39376977618021fed7f6e827ec3ed614eb0bb58216cbf860840e4eec30042bc61ded0ae48774d46ba0c090ff8878847cd2fedd860087e6cbf86cc990420827f5add1ceddc16ea6b741662badcdb6ec578c2ff6174714e887a4c2cda1ca37d6ef8bc43fd9badd8f36b5d743fd99add8af1857243ba64a6104f68728c39f60afb0fb5853ac3c8e1ffb597460b7619121e6d0598b5d743fdab4dd2530827b4154a203f0e7d6d376180215e30b698274c74c632530575852943e0e15877fae87dac13361d7b0f23830242dc6cc9914e882304180e174d0f75b8d73febb097b0bfd8763453a216e30b618251c908214eb05bd87d33aebb0c010f0e831d43df609fb0afd87dac29d60aeb04bd826ec16f61d9b0ec685d343e9a0c090460892e3c6bb157b0ec668d76133633536d4e60d761802cc99130c82103babb08ad04e2a397453a208c30f3e85fec3ff608070fb5853ac15d6099b045d87bec3c8e1cc7057d8231d78ba1f1504b287ffc1912353b0e71a7975e53a1e450aa285f9c17ce08656d38679762bc60c090b248adc43fd98e5deb74ba175b53a0c8905c4af17598bafa5d794ea2673f4bb0c0104b287ffc3c8a15450bf382f9c400e1d310ff887884150a1d85042085b8c3e827fbd04a36f17612ca1fff0f92b9e742a8a0be6e62ec578c3e2a3253045d872ec15761f6b057587bac2ff60c870ba38551c3b0ebce8f42ec25943ffec05d0bf38318c10ca32537bce855143e4a0be6e02ec25942bc61e4543cea8e75ef3a16d30aa4b9e7473e21fecfbcec5b8c168e15eb0bcdb9e7619120a49794e830230f3b15e30b328774c3da6f29d1d3185b8c15d60b470afd857ac3fda179b0b2483023473b1f15045d852ec39760abb0fb5853ac15d61eeb0bfd8321c2e8e17070aa38761df43a1ee324208a18b0b3b0b730fb9854cc3e661d4b0b99852acc47a45e0c4cec30043ffe9a9d0ed1b6a74181208090598854c439620917042085e5414e217e70faabea7458420b730fb9854cc3e661d4b0b998af4ca1bdfa9d84b287db46b61da9df7748578b353b3a63057585bec2bf62f2114337ca7614121fff0e50b4074177a623d0bde87cac115614ab0e5582aac2a660b330f99852cc1566080b0ac5856cc12561f730b358262c3966bb1d05f387c9417121d310444b34743c0ae71d7d8e8578c74c632530b7182bac3c8e0a1b062d85cec118e2f210fb5879943d26c2990bfd8320ddc39e71d8fffbec7464a60a65620e7ec763b468d1cdd8ec23e5aa3a1f6b0f2385b8c3dc61da30f11af474144ac31d468e82e245841c31d85bc946dc294a5510de8ec28243ffe0b890444a34759a3ba41d0bf3634763eaa1f6d0fd885f33aa3b0a0904f18578c3ffe17db049d85fec190e17470bbc82e241112821d0bf3b84a5725255110a52be8754c3a1de7053287a4c13260b130a76b5873dc3b1e1d0ac385b1c2d86095305218ab7bac3b1f550fd885e8c2f99a61d84b285ee439d21e98fd0ec78742bc61f151929872ec15760aeb0f758551c3b0e1ee3503487a4c10c62bc914316087612ca15e3720e87f94294a0aa52a8887a4c3f721ca9063187a6429d2a4b0f20ec7ffd483b981d620ec779c15221f5537db82ba47959981d8bd28c94c3eaa1f6d0ed19bedc2f6217cce80ec28243c3a15e30fff90c444dba45e10ea582d2c11961533059982acc13660b730b4585e2c2f961e2b0f95829ac14e61d8b051587aac3c163c1f0ef3b0bb417ce0b890a5282225adda1f6b0bb585fec3c0e174714e8a67b42fce17a50f8a8c94c29761cbb05318318c29d60aeb0aae87a4c158e15470a51825b4b21599ed8600825942c3a1e1d7a1482695c2520c41042a87664108214e904f485484393a1d5d0aae8290c3b7a1da30faa87db43f6236b0eb76c25942c3a1fff045d87c542f4a17e77a14b84a4188217990eccb326429ca09e90ae882cc4393a1ef905918245b85db08f90b92875e4141215e30fff82e243a6208890faa87db531da17e72cf085e9547b21f15192987fb411760c632c59663b612ca09e37a14826943f6208550ae685c142b1a1fa36154683b617fe17ff0fff85bfc3efe098d0f8b67db63c3a15e305ff85ffc3ffee56d042e8317414ba0a930b498599c12ce1fd7061b8223c3e3e175f043f85bfc2d3a1f7f0f8b878cc2c5229a10f4387dac2ed617fb56b68533d2d92f9350b3b6b5b699aa58ab0b3b830fd0fca0a4510cbbafe3cadb17ff0fffaeb25391adbad5036a1eb56f5affad0f19b39b522da1df70ff7a34e4149d916d8fffbf9b53cda17575b368285bfcdb1fff0ecbad9b43dcd9e6dc69cbc4e42f2eb66ce736c2c3c12be8d390ba76d9b61802886d04b8b71b43f021e814ffaa9eb43e5a08e10644afeb43e8a3f390f7d857ec3bf61f6b057587bac15361d9b0f8d87d4418923230ee36c30043c3ac86d044a87a54132a15950eca82a9c3aae0bf705f78797c3ebe1edf04c0826742f3a1e4f0456ac8e390db8d397a9a621b780da91394b648793d3feaa00d53d6681b78fcad7ace036c2ddd2d921736ffd6f3eb41801bfad84b8b5eb50f5ab7ad0f19b52d39f5b15810ec0a34e4124db7ad85ffb9eb3af5b17ff0f87a4433cf5b1e8f5b0669eb6101e8d3904a761eb63c3a165d0f2eb34e3b75b0c010f0e82ffc2ffe1fff044cb1b34112a09950aca82574154e1ea70eab85d5c17ee0bef0ff78797c12be1d5f0faf8737c3dbe09df054082604133a0a170f19a5b35335a1f616a5a666b612ca15b755ea85b943dca09e50eb2823943a8a09450ed782dbc13faa12d43568556c3ab60b5b0fb5853ac15d61cfb0b8385c6c3976) (ReplayFast.packedGroup 6 0xc010f0e8578d3a8693434fb68223419120b310f3683025aeba099b0acd85e6c3fda1f6b0a75857ac2c3608db0eed825ec39f61747042d826ec16f60b470ec6bcd0d4a86dd590ee98274c2da608812cee825542dc60b594c5885944297a15b8f9a1c578c3d2609ed5b4164d0e2c2a0b310f3683025aeba0a1d0acd82d4461619d438f308c2842ed616eb0fb587bac3d761d7b0abd876354a870c750598879b43e9a174d0b518755332870bff04df85e5570869f6d0e869640594861eef04168bf243a9608cb4720854cc15665511049987cac3c162bd31e0f872bc2f4a155106008d42d348608090604829c42a620840cd21c766c15d61cbb14857290e14120965041687d545f92859d0ea582d2c11961533059982acc12661e2b0ec58782c57a60b8934e7822243d520a31468e85e643b3214e50a82853e37087096505ff876e414f208790f17872bc395216254720a4e0c1002a38343c1820b5a7062fc938d891ec4e0121f010e50824cc11660c090a99852cc2ba2158b04c58f9330f0708010e748266410160c0b0a9982ccc12661eb374e487c05a707082d14b464e0e3a1ad57d2c8068e0e17fefc99045f82c35aaf9bd8385ff87ffc3dce0817050b8745c3e2e08970e4b878cc138ac682f2c1c2925fd060b5b0bad82bac3dd61cbb0afd82e6d3cba1f14e4c1c3005a306fc990e9085943a3070c0170f483023c30735810420855a503072e6f0b287fa0e18021e5904ac87c842d820840d741c2ffc3ffe16376b418739b6d07166d0ff675a0e2af2098d4fb679a0ed0fa48654fb671a0f7ffa98036501948f43ffecd030b0a895c42af20c790b3c825e429ce16e7060b8571c3bce15e75a8a82b9d89061ca30b3687b8c128e15470a7582bac158e15fb57d88530c1439c4838af1b7c0d4e061e930f3682cc5ce060a8d6bae87fb42da63a630b7182bac168e0a1b062d857ad8532179b060477c0e2bc6176b0e7587dac15d61e47046387b8c3d2616a3186979c0fecfa4140d381c25943c3a1fff0ba38231c3ed60aeb04cd8791c100e3a633c6d87b8c3b462a1105f385a8c6e7215450e548557414c617e70f5282cc5baf9cd038fffa7db4131a56010f8682a3429ce16e70ff38305c292e15c70b0bb5ba54c061fff0644879b55c06f60370de87c9417cefe03680aa0b752271fe0384b287ffc1132c9fd5c0182b9b5c0715e30f49929850961f6038af187b4c3ba63a631ef087fb34c0715e30b898728c3dc61e470fb5873ed6dba0c8904f67280e2ffe1fff0a7f8219c18ce1dd70b878747c2abe0bbf058b971f4eff60c8d0f46a81b5add21fdf044c8f09581ca3c5f0437825942ffe2a11063bae00e3a8ad8038516ac0d3300709fd14e887bf42ff61f6b0f7da400cb8faa06cc801c9285a02a1cc304c687c359dba9138dffec7ffde57af3bd04b8ac7f53eda1d0d67b2a76f527fa09fd0f7ea81b4bc02098d2b00964043e1aa0190a7385b9c3fce0c170a4b8571dc67a0916c9fec5ffc3ffe9dfd058ba81b4191a1f6144feb86f33bfb1fff04c695804b2020a8d0f868539c2dce1fe7060b8525c2b8e09170b0bb86f5add2082d64feb7574bc01c9fdacc0a27f678be0a4906046c7f63ffe1db90b0a895c4d0fa5c7d0abc831e42cf209790a7385b9c3fce0c170a8b85c5c292e15c7048b8779c2bceb87d49be87c35f93241417b3e85bb5e9fad2fd0f718791db9321546e97ec78742bc61f930a518214c143a1efb0efd87dac3dd617fb0ec38557418860ac2fa7ec300412ca1e1d0af187ffc3d2617470fa38231c3ed614eb057587bec160e1e870f2385a6c39d63a63050e87b8c691216490f1192104394237390ff8b3264158616170f1083104397a17950416879c5b4e21e0505f3872a42a8a162519df988f43e561cab0a99852cc2b16098b258064df63ffe1e1740be87434151a16170bcab55f3bafb0c090ff8b326439421cb10620a98744e627a4aeabec25943eaa082d381e8bf243a960b4b0465a39042a660b3305598759411ca093304858222c3e56170b0f058af4d39d1817da0a0bd9f4191209ed2530873ec12da1f6b0f7d82873ecfb0c010f0e8578c18ea17130f7685b4c13a63a630b7182bac3c8e094705a3857ec3e0e15870fb5853ac2bd60a1d056182a6c3cb617db049d8596c1476179b1a448592490821e83339787fc4153a5e5b0f1085de43ce20b194dda6e1f612ca1fff05de8730c53a21efd20a085fec100e161705b687dac15d6179504cd87bec118e082d1a4494c5c39421e17274882c3596821f550eb2823942a8a1d4b05a5981042a660b3304e5829ac14e60a2b0f55a8da3e77b1fff51de855e412f2b515057368ef73eda9dbd56de827f540dad015489c676f62ffe486506336b6f612ca1fff50de95804131a0a8d0f868539c2dce1fe7060b8525c2b8e1617048b82b9d6a2a162d044caaf543a8a0be70f92b86f7473acc5cd0dec25942ffe1fff0a7f8219c3bae170f0e8f8557c177e0b175036add542d7e0c77044c858b557aa1d4504a2821bc39def7150b7187b8c18c60a636d387caf612ca15e30bff87ffc2d4a1fe5060aa7db43a1acf65579e853fc10ce0c670eeb85c3c3a3e155f05df82c5d40dab755132b85afc191a08996b748f0944bbe3c5f6f9e831dc2c5aabd50ea28251410de1cef0432bdc543d260aa30f7177cf618020c0970f4820235e7b1fff2b0092194b202098d054687c3429ce16e70ff38305c292e15c70b0b8245d147afe3d04b8832242c92a33d04fe97805c67b082d6eae68cf63c3a15e3429e87dac3df61e870f2387fb42dc61ee30ee99298429461f930b61872f42aba30d90ffd614f62bc61cfb0bfd8321c2e8e813d0ff6857ec3bf60aeb0f758551c74c61d870f7187b4d6dd1813d95b88578bfc7b09650af187ffc15ceb5150b168226413faabd50f72823943a8a094505f385f9c3f4a0865681e87a4c1546903d0f718f9a43c8d8a3d84b28578c3ffe0c75501e82b9d6a2a162d044c827f557aa1ee5047287514128a0be70bf382195a07a1e9304b682a8c3dc6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa06d6a71b5a0d79c68ce2fc29ec14d10a6a853044cb538d20a5a8538bffaba0c17ad88538bffa738c3e1db0538bffa518c39fd905384b28578c2ffef4e367aaa938c3f9ad1930e50853843ec23c250bb5873ac13d61f6b0575857ac187608bb0f238731c118e0a071c3cb364dad065b010a7f8219c3bae170f0e8f8557c177e17bf063bac0d43a8a09450437873bc3e4adc92e6c9c259417fe17ff0aff8559c146e168f0e4f8537c2cfe08ff0f3b828fd606a5901049687b943aca08e5621a826fba327bb13527187f3412ca15e30bffbd38c2d121e8905c4b524dad0614ff04338775c2e1e1d1f0aaf82efc4cae0c77581a87514128a086f0e7787c94787ef7151d1f8556c3ab60b5b0fb5853ac15d617fb051d82b1c3976dc938f8a821943d260aa30a719642c2d0a16491b7c7524e12ca0bff0bffbd38c2bfe1567051b85a3c393e14df0b3f82bfc11fe1e77581a9640463ce092d544a87b943aca08e50ea282514137e166f0f77b10d4747e33e50b508568416b61d33184082bac16661cbb04f9b2a5376270bff0bffb2c4c11fe08ad467172c4e2ffef4e36b4187a34191a0b1f0bdf8995d9eaac683448985dac11d609eb0fb5853ac2bd6099b0aad822ec3d0e1e1b0b4d82a1c140e09590f2cb7b8c191235810f3882fc467723a50c489c322418021e1d7a71a104d5c26099b05cd87dac3dd6161b0bfd85d6dc3061e58d709c3005e9c6e6130420854c417e295e341097984f1bc61e590aad8756c16b6175b0fb5853ac15d61eeb0b0d85f6c12761d3b0bfd85d1c158e1cbb0ea3b6f8b04270c010f0ebd38c10821e710ab482a6c2d361e9b0fb5853ac15d6155b0ffd8246d03061e58c209c30042bc6f4e304ac8eecc2ab61d5b0bad87dac29d61eeb0b0d82a6c2fb6093b0e9d85fec2e8e0ac705cd8751db7c608410a9882fc43ce216517d71828642f4a177905c287c5418c60aa50f4976f8e18021d210af1bd38c17e216490e988292474a2177905c8af78d6c620c63368587a4b7bc715e37a71879942e261ed30ae98d26b1bc70c017a71a438c3e420bf0caf1c7875e9c615690534ba78c2a320a190aae8c5cc726de9e38f0ebd38c3cb2155b0fb58586c11b61ddb0bfd8594416b2155d0bd28290c2b71dee38f0e8578c2ffef4e31d1f854641432086f0aae877742d860b430b89821946f55fae3fa718f0fc747e39010ead82d6c29d60aeb042d828ec39761f251dae874c43e2a1d4969d482fc379c7de396e71c22b522719ce385ff87ffc3d1ed6830f736338e2c66a4e2fa71c5ffdfac61d5eea71c20a42ffe1fff6d646938e17fe17ff507187dfc11fe1cff05eb87c3c163e1d5f0bdf971f540da1ec563416438e1802153119b86838e17fee6835741a518dfac6ed630522878553edaa0ed2b00a5d8dad061e7f43b165d8e3ffebd83057387b15a029876385ffb5a0c63ce15ff0ab3828dc2d1e1e8f0e4f82a7c29be0aff41b1879dc2d8ade230e6760d8e3d8ade38feb1c2ffc3ffe1cdf6b418285bdac70bff0fffa558c3dce08170e8b87c5db0c5956385ffb5a0c2bfe1567051b85a3c3d1e1c9f054f8537c2cfe1e7f057f85bfda8c6ce630f3bb78e411321e791e128538413d60a3f0af58281d7c72b3a2e731c259417fe09710fb08238461421ccf051f85dac39d6ad230f22855143ed60aeb0b7287bbc2cde099b061d822ec3df608c75b61ba08c137e0b0d0bcaab18c3a621f255aec6b18e17fe0a79043c878bdaafa1caeea31eb68d08c5946385ff87ffc3bfed6830e4b6118e17fe1fff4c31b618f8d060896cc31c2ffdad0615ff0ab3828dc2d1e1c9f0a6f859fc15fe1e776f1c822643cf29f6d18f3abe8c145aa894d7d1c300412ca0bff79d187dac2ab61e470f2c825643dc616e3152f8281c2bd609eb1ac0821043cd2b8030b377ce8e2ff6b3a3ec01825943c3a0bff0ea2825142cde1eef7b8a87b8c2dc61ea328856b68e12ca0bff04b8af60dad0615ff0eff8559c146e168f0f478727c29be1cdf0b3f82bfc19120b89539187434b202168d04468c79dc54696a32f00b528d5a46623d0b4c855143e56166f0a99adb0c3a96ea3904df65a8e3cf23c5f0604820242a620a49555187dac2ed61cfb72c16aa8e1802155b045d879643e2a1d210b5c8ae6bc5470bbd6a51879e57c7217fb0ffd87dac29d6099b045d87bec15f60c094f2e8a943a9470a0904b282ffcbc02ad230f22855143dde166f100387c956d861d9b04df82bac2f2a1cbb0faa820b4116a859d0ea582d2c11121533059987db413960a6b0539828ac3d56a3690e57821e4e059a72384b282ffdcada4dd10edc895c43cf20a79043c87dad5a461e2f0e57a148c2ed6161b0aa2828fd9306166f0404adb0c137e179551c16b48e17fe08996f11828fd8fd231e7047082c543c2a08794291c578c19124dd10fb585dac2c361cfb0bfdb260d29a2080954a885e6df9320c1d04f6857ac2da60b470b717788e17fe0a35441182ef4c47a16330f9582aac138a153305598752c39662bd346118c2841912b22304dfba8e4b20208bf7e4cb7cf364471e1d0f3682cc5aeba0c09050e8266c7b3e088d0fb582a7439f6174712b1bcd0b18470bff0bb5873ac3ed60aeb0f7d8791c118e1ee37411ba8e4137e1ca36f817a08e17fe5901298b822fb10470bff5a61859bc398a163305ffadb0c137e179549e1872842f4230a10bb5823ac39d61f6b0a7582bac13360c3b045d87bec2d3608c70416832243a621f250ff8879c44ab61f15053c85d44a62e7c50c9e1c801c2b361d9b0a7582bac10b61cbb05ff820b417121d310f92bfb0d3eda1f150e86964043eaa2fc942ce8752c16968e411150854cc166655110fb68272c14d60a73051587aac2a22a3690ea488f1c395dfec385ff876e414f208790f17872bd1c82a38317e4964036d871e1d0b988268d258630a106048266c2b360b9b0bcd87dac29d61eeb0af5825ec16f61d0705a3bb30b25871e1d0bb585bac3ed61eeb0ebd8541c3c8e157b7661de36d29621f3d0efe85b745249b4c38b19827153286) (ReplayFast.packedGroup 3 0xfffbad4c3a2a0b1512b8971f549c608994b64891fc17feeb530e8a82c544ae25c7d5271822652d92d6831bef7ad4f10a69f6d5076a76f522a60a45048a8545549c61fcd7ea9ad14d40d9fd538bffac14c113216c552a9853fc10ce1dd70b878747c2abe0bbf581a831db4aa70bff2b00b654dad0683630f3b7654e3ffeb0530a7385b9c3fce0c170a4b8571d606a0ae6c8a9c259417fe17ff0fffbd38d60a688535429b514c29ce16e70ff38205c182e15170e8b82c5c112e14970ae3b538cb2028ce3054685fb43f9a16177a2982264115a0ae7581a87b943aca08e50ea28251413fa092d05f385f9c122ec4350e508f0fd3dc9f453c429ad14fa02adce2ea29e214df0a6))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| neg 78 ||| neg 96 ||| pos 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| neg 78 ||| neg 96 ||| pos 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 8] (by decide)), ⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩⟩, ⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩, ⟨(m.upC 0 1 [1, 32] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 32] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [8, 16] (by decide)), ⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 1 (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 9] (by decide)), ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)), ⟨(m.upC 1 0 [0, 17, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 3, 5] (by decide)), ⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)), ⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 5, 33] (by decide)), ⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), ⟨(m.sepC 2 (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 18] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 6, 18] (by decide)), ⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 11, 19] (by decide)), ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), ⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 0 [11, 19, 35] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 35] (by decide)), ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)), ⟨(m.upC 3 1 [1, 7, 35] (by decide)), (m.upC 3 1 [1, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 11, 35] (by decide)), ⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)), ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩, ⟨(m.upC 4 0 [0, 12, 36] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)), ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩, ⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 2, 22] (by decide)), ⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)), ⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [5, 3, 39] (by decide))⟩⟩, ⟨(m.upC 7 1 [5, 23, 39] (by decide)), ⟨(m.upC 7 1 [3, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 0 [12, 0, 24] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [1, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 14, 2] (by decide)), ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 2, 26] (by decide)), ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩, ⟨(m.upC 10 0 [14, 2, 26] (by decide)), ⟨(m.upC 10 0 [14, 2, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [2, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 26] (by decide)), ⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩, ⟨(m.upC 11 0 [9, 3, 27] (by decide)), ⟨(m.upC 11 0 [9, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)), ⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.pinC 12 0 (by decide)), ⟨(m.upC 12 0 [13, 14] (by decide)), (m.upC 12 0 [13, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩, ⟨(m.upC 12 1 [13, 8] (by decide)), ⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [14, 8] (by decide)), ⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩⟩, ⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩, ⟨(m.upC 14 1 [12, 10, 6] (by decide)), ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩⟩, ⟨(m.upC 15 0 [14, 11, 31] (by decide)), ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [11, 31, 47] (by decide)), ⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), ⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩⟩, ⟨(m.upC 17 0 [21, 25, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 1] (by decide)), ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 25, 1] (by decide))⟩⟩, ⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 22, 2] (by decide)), ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)), ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩⟩, ⟨(m.upC 18 0 [22, 26, 50] (by decide)), ⟨(m.upC 18 0 [22, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩⟩, ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [18, 17, 51] (by decide))⟩⟩, ⟨(m.upC 19 0 [18, 3, 51] (by decide)), ⟨(m.upC 19 0 [27, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)), ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩⟩, ⟨(m.upC 21 0 [17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 22 (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)), ⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩⟩, ⟨(m.upC 22 1 [20, 6, 54] (by decide)), ⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩⟩, ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 25 (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)), ⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.upC 25 1 [29, 17, 57] (by decide))⟩⟩, ⟨(m.upC 25 1 [17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 0 [24, 18, 10] (by decide)), ⟨(m.upC 26 0 [24, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.upC 26 1 [24, 18, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)), ⟨(m.upC 26 1 [30, 18, 58] (by decide)), (m.upC 26 1 [30, 10, 58] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩, ⟨(m.upC 27 1 [25, 31, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩, ⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩, ⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)), ⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 31 0 (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 23] (by decide)), ⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 27] (by decide)), ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩⟩, ⟨(m.upC 31 0 [29, 63] (by decide)), ⟨(m.upC 31 0 [27, 23] (by decide)), (m.upC 31 0 [27, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [27, 63] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩, ⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩, ⟨(m.upC 31 1 [23, 63] (by decide)), ⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 32 (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 0 [40, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), ⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩, ⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩, ⟨(m.upC 33 0 [37, 41, 1] (by decide)), ⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 42, 2] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [38, 42, 2] (by decide)), ⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.upC 34 0 [42, 50, 2] (by decide))⟩⟩, ⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), ⟨(m.upC 34 1 [38, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)), ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩⟩, ⟨(m.upC 35 0 [33, 39, 3] (by decide)), ⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 45] (by decide)), ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)), ⟨(m.upC 37 0 [39, 33, 45] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [39, 36, 34] (by decide)), (m.upC 38 0 [39, 36, 46] (by decide))⟩⟩, ⟨(m.upC 38 0 [34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [46, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.sepC 39 (by decide))⟩⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [40, 45, 57] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 0 [40, 33, 57] (by decide)), (m.upC 41 0 [40, 33, 9] (by decide))⟩, ⟨(m.upC 41 0 [40, 57, 9] (by decide)), ⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.upC 42 0 [40, 46, 58] (by decide)), ⟨(m.upC 42 0 [40, 34, 58] (by decide)), (m.upC 42 0 [40, 34, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [41, 59, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)), ⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩, ⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [40, 60, 12] (by decide)), ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 1 [46, 60, 12] (by decide)), ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩, ⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 38, 62] (by decide)), ⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩, ⟨(m.upC 47 1 [45, 43, 39] (by decide)), ⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 50] (by decide)), ⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [56, 16] (by decide)), ⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 52] (by decide))⟩⟩, ⟨(m.upC 48 1 [50, 56] (by decide)), ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩, ⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [32, 16] (by decide)), ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 51, 53] (by decide)), ⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), ⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 57, 33] (by decide)), ⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 58] (by decide)), ⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩, ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), ⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 58, 18] (by decide)), ⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))⟩⟩, ⟨(m.sepC 51 (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))⟩, ⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), ⟨(m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 35] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 59, 19] (by decide)), ⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 35] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 59, 19] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)), ⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩, ⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 20] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [50, 62, 22] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), ⟨(m.upC 54 1 [50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩, ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 39, 23] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩, ⟨(m.upC 56 0 [57, 60, 48] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 40] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 24] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [61, 49, 41] (by decide)), ⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [61, 41, 25] (by decide))⟩⟩, ⟨(m.upC 57 0 [49, 41, 25] (by decide)), ⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩, ⟨(m.upC 57 1 [59, 61, 25] (by decide)), ⟨(m.upC 57 1 [59, 49, 41] (by decide)), (m.upC 57 1 [59, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩⟩, ⟨(m.upC 58 0 [62, 50, 42] (by decide)), ⟨(m.upC 58 0 [62, 42, 26] (by decide)), (m.upC 58 0 [50, 42, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 50, 26] (by decide)), ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), (m.upC 59 1 [58, 57, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [58, 57, 43] (by decide)), ⟨(m.upC 59 1 [58, 51, 43] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩⟩, ⟨(m.upC 59 1 [57, 51, 43] (by decide)), ⟨(m.upC 59 1 [57, 43, 27] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 44] (by decide)), ⟨(m.upC 60 0 [61, 28] (by decide)), (m.upC 60 0 [62, 56] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩, ⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [62, 52] (by decide)), ⟨(m.upC 60 1 [56, 52] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩, ⟨(m.upC 60 1 [52, 44] (by decide)), ⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 29] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩⟩, ⟨(m.upC 62 0 [63, 60, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 54] (by decide)), (m.upC 62 0 [60, 58, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [60, 58, 30] (by decide)), ⟨(m.upC 62 0 [60, 54, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [59, 55, 31] (by decide)), ⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 2 0 0 (by decide)), ⟨(m.bitC 2 0 1 (by decide)), (m.bitC 2 0 3 (by decide))⟩⟩, ⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 6 0 1 (by decide)), (m.bitC 9 0 0 (by decide))⟩, ⟨(m.bitC 9 0 1 (by decide)), ⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 1 (by decide)), ⟨(m.bitC 11 0 2 (by decide)), (m.bitC 11 0 3 (by decide))⟩⟩, ⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 0 3 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩, ⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 13 0 2 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 0 1 (by decide)), ⟨(m.bitC 14 0 3 (by decide)), (m.bitC 17 0 0 (by decide))⟩⟩, ⟨(m.bitC 17 0 1 (by decide)), ⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩, ⟨(m.bitC 19 0 2 (by decide)), ⟨(m.bitC 19 0 3 (by decide)), (m.bitC 19 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 0 0 (by decide)), ⟨(m.bitC 20 0 2 (by decide)), (m.bitC 20 0 3 (by decide))⟩⟩, ⟨(m.bitC 21 0 0 (by decide)), ⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩, ⟨(m.bitC 22 0 3 (by decide)), ⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 3 (by decide)), ⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩⟩, ⟨(m.bitC 25 0 2 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 26 0 3 (by decide)), (m.bitC 26 0 4 (by decide))⟩, ⟨(m.bitC 29 0 1 (by decide)), ⟨(m.bitC 31 0 2 (by decide)), (m.bitC 33 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 0 1 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩, ⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩⟩, ⟨(m.bitC 36 0 3 (by decide)), ⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 0 0 (by decide)), ⟨(m.bitC 38 0 1 (by decide)), (m.bitC 39 0 0 (by decide))⟩⟩, ⟨(m.bitC 39 0 2 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 40 0 3 (by decide)), (m.bitC 41 0 0 (by decide))⟩, ⟨(m.bitC 41 0 1 (by decide)), ⟨(m.bitC 41 0 2 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 1 (by decide)), ⟨(m.bitC 42 0 4 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩, ⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 46 0 1 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩, ⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 50 0 0 (by decide)), ⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 3 (by decide))⟩⟩, ⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩, ⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 0 (by decide)), ⟨(m.bitC 61 0 1 (by decide)), (m.bitC 62 0 0 (by decide))⟩⟩, ⟨(m.bitC 62 0 1 (by decide)), ⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.conC 11 (by decide))⟩⟩, ⟨(m.bitC 1 1 0 (by decide)), ⟨(m.bitC 1 1 1 (by decide)), (m.bitC 3 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 3 1 2 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 5 1 2 (by decide)), ⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 1 2 (by decide)), ⟨(m.bitC 6 1 4 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩, ⟨(m.bitC 7 1 1 (by decide)), ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 4 (by decide)), ⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩⟩, ⟨(m.bitC 10 1 0 (by decide)), ⟨(m.bitC 10 1 1 (by decide)), (m.bitC 10 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩, ⟨(m.bitC 11 1 3 (by decide)), ⟨(m.bitC 11 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 13 1 1 (by decide)), (m.bitC 13 1 2 (by decide))⟩, ⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 1 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩⟩, ⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 19 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 1 (by decide)), (m.bitC 20 1 2 (by decide))⟩⟩, ⟨(m.bitC 20 1 3 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 2 (by decide)), ⟨(m.bitC 21 1 5 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩, ⟨(m.bitC 25 1 1 (by decide)), ⟨(m.bitC 25 1 2 (by decide)), (m.bitC 25 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩⟩, ⟨(m.bitC 30 1 1 (by decide)), ⟨(m.bitC 30 1 2 (by decide)), (m.bitC 30 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 1 1 (by decide)), ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩, ⟨(m.bitC 35 1 0 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 1 4 (by decide)), (m.bitC 36 1 0 (by decide))⟩, ⟨(m.bitC 36 1 2 (by decide)), ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 38 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 0 (by decide)), ⟨(m.bitC 40 1 3 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩, ⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 43 1 0 (by decide)), (m.bitC 43 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 1 0 (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 46 1 0 (by decide))⟩⟩, ⟨(m.bitC 46 1 1 (by decide)), ⟨(m.bitC 46 1 2 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩, ⟨(m.bitC 47 1 4 (by decide)), ⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 3 (by decide))⟩, ⟨(m.bitC 48 1 4 (by decide)), ⟨(m.bitC 49 1 1 (by decide)), (m.bitC 50 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 50 1 1 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 3 (by decide))⟩⟩, ⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 53 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 53 1 5 (by decide)), (m.bitC 54 1 0 (by decide))⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 54 1 4 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 1 (by decide)), ⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩⟩, ⟨(m.bitC 55 1 4 (by decide)), ⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 57 1 2 (by decide)), (m.bitC 58 1 0 (by decide))⟩, ⟨(m.bitC 58 1 1 (by decide)), ⟨(m.bitC 58 1 2 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 1 (by decide)), ⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩⟩, ⟨(m.bitC 59 1 4 (by decide)), ⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 1 2 (by decide)), ⟨(m.bitC 60 1 3 (by decide)), (m.bitC 61 1 0 (by decide))⟩⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 61 1 2 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 62 1 1 (by decide)), ⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩, ⟨(m.pairC 4 1 16 0 (by decide)), ⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 19 0 (by decide)), ⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 22 0 (by decide)), ⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 32 1 (by decide)), ⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 35 0 (by decide)), ⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩, ⟨(m.pairC 4 0 52 0 (by decide)), ⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 52 1 (by decide)), ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 56 0 (by decide)), ⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩, ⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 41 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 11 0 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 16 1 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 21 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩, ⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 28 1 (by decide)), ⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 32 0 (by decide)), ⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 35 0 (by decide)), ⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 41 0 (by decide)), ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩, ⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 56 1 (by decide)), ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 16 0 (by decide)), ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 21 0 (by decide)), ⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 26 0 (by decide)), ⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 38 0 (by decide)), ⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩, ⟨(m.pairC 11 0 52 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 22 0 (by decide)), ⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩, ⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩, ⟨(m.pairC 16 1 38 0 (by decide)), ⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 44 0 (by decide)), ⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩, ⟨(m.pairC 16 1 52 1 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 21 0 (by decide)), ⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩, ⟨(m.pairC 19 0 28 1 (by decide)), ⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 56 0 (by decide)), ⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 26 0 (by decide)), ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩, ⟨(m.pairC 21 0 52 0 (by decide)), ⟨(m.pairC 21 0 52 1 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 56 0 (by decide)), ⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 32 1 (by decide)), ⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 56 0 (by decide)), ⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 32 0 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 25 0 35 0 (by decide)), ⟨(m.pairC 25 0 38 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩, ⟨(m.pairC 25 0 52 1 (by decide)), ⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 56 1 (by decide)), ⟨(m.pairC 26 0 28 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 26 0 32 1 (by decide)), ⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 44 0 (by decide)), ⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 52 0 (by decide)), ⟨(m.pairC 26 0 52 1 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 56 0 (by decide)), ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩, ⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 44 1 (by decide)), ⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 47 0 (by decide)), ⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 52 0 (by decide)), ⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 56 0 (by decide)), ⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 44 1 (by decide)), ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 52 1 (by decide)), ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 56 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 56 1 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 41 0 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 41 0 44 0 (by decide)), ⟨(m.pairC 41 0 47 0 (by decide)), (m.pairC 41 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 55 0 (by decide)), ⟨(m.pairC 41 0 56 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩, ⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), ⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| neg 78 ||| neg 96 ||| pos 107 ||| neg 124)) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b78 : f 78 = true) (b96 : f 96 = true) (b107 : f 107 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 87, 120, 143, 155, 157, 193, 214, 249] := by
    by_contra hno
    have : (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| neg 78 ||| neg 96 ||| pos 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 77 : Nat) ||| 2 ^ 87 ||| 2 ^ 120 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 157 ||| 2 ^ 193 ||| 2 ^ 214 ||| 2 ^ 249).testBit k = false
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h157 : (2 ^ 157 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h77, h87, h120, h143, h155, h157, h193, h214, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 157/2=78 by decide, show 157%2=1 by decide] at ek; simp [b78] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b78 : assign p 78 = true := by
    rw [show (78 : Nat) = CertH5.slot 13 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (13, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 13 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (assign p) result b38 b43 b60 b71 b77 b78 b96 b107 b124
