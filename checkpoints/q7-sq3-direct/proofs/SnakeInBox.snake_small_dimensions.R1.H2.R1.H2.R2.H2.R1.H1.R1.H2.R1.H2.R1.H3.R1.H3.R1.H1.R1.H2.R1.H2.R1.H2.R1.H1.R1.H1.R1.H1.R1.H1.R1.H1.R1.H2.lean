import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 118480929112868742923075716))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118482109776551452888604804) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000834017446539126980612))) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 112711552835717) (leaf 119691183188135269071143044))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 44531361898505))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 97316511015053) (.fork (leaf 97316511015049) (leaf 120900256527653245146988680))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011298504530632850) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863))) (.fork (leaf 30238650327047) (.fork (leaf 84023517546404981246148614) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)))))) (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 18143619768329)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 101715094462613) (leaf 119307280507029)) (.fork (leaf 119307280507017) (.fork (leaf 119309428007063) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 2080595987)) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 18143888236557)) (.fork (leaf 51129505521691) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))))) (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 1302559)))) (.fork (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894275589) (leaf 88253503491431971867082756))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88859811120685952419553314))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 33538124898317) (leaf 59927477723179))) (.fork (leaf 59926403964941) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743823))))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 61026049810447)) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 131403519221927) (.fork (leaf 131403384938639) (leaf 129966536164050399005032590)))))) (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64324987412517)))) (.fork (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702322573477) (leaf 134702859460757)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 65425170161715) (leaf 34638307581975))) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 135802505322647)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))))) (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 17248559295)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))))) (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 136617030286625992909299906)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831)))) (.fork (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398))) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 44535120437257))))) (.fork (.fork (.fork (leaf 57730333810761) (leaf 48933703852041)) (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128106595147973) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789))) (.fork (leaf 59928551710733) (.fork (leaf 59929625501773) (leaf 59929625468997))))) (.fork (.fork (.fork (leaf 51132458639373) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (leaf 121509793800333) (.fork (leaf 139035177055746581992079500) (leaf 52232104534087))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61028197556295) (leaf 61028197556239)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (leaf 122609439662223) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 62127843434573) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))) (.fork (leaf 62127843385361) (.fork (leaf 101553310987325458780586000) (leaf 102158438020456222074355730)))))) (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 51133264076821) (leaf 48933972254741)))) (.fork (.fork (leaf 64327403610133) (.fork (leaf 51132995510293) (leaf 64327135043605))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 121510330671253)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 141453323878914215296663700) (leaf 135804250415303))) (.fork (leaf 135804653068487) (.fork (leaf 135804653068439) (leaf 135804116066455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128))))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))))) (.fork (.fork (.fork (.fork (leaf 142662397276985583665217688) (leaf 1794139)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 68725718556701))) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828))))) (.fork (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 143871470688569400049107100))) (.fork (leaf 1826911) (.fork (leaf 69825364353055) (leaf 105785658228184424664186958)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664186910)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (leaf 140202699514015) (.fork (leaf 123710025212121) (leaf 123710025179297))))) (.fork (.fork (.fork (leaf 141302345474265) (leaf 145080544100153216701431968)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))))) (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))) (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 70926084202605) (leaf 70926084153425)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 69826975162423))) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 66528440393785) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775456473) (.fork (leaf 136905775325369) (leaf 152334099125940578825339096))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8389615723) (.fork (leaf 8523833459) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067049149)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))))) (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 4227337) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4210987)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4358443) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4358447) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4243763) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4342091) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))))) (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4342097) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4596271) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4407687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4571529) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4473253))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))))) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4555183) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4538831))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4473305)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4473335) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1532043) (leaf 1597451))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 14227767307)) (.fork (leaf 14362001419) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 9663832080)))) (.fork (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 117657408552976))))) (.fork (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512)))) (.fork (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 1204259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11677319187) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1532051) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))))) (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11544059948) (leaf 11678277678))) (.fork (leaf 12215148598) (.fork (leaf 1531939) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13691543628) (.fork (leaf 14228414548) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (.fork (leaf 1335387) (leaf 15033720928))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 1335411)))))) (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136350717116456) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 116559775957036))) (.fork (leaf 11543601196) (.fork (leaf 16308863020) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (leaf 11677687854) (.fork (leaf 11677818926) (leaf 15772008494)))))) (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 117659824472116))) (.fork (leaf 12080341044) (.fork (leaf 12080472116) (leaf 16308928564))))) (.fork (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1531995))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925307))))) (.fork (.fork (.fork (leaf 942139) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692)))))) (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 14698578004)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14362042454))) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))))) (.fork (.fork (.fork (.fork (leaf 15772336214) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15033172059)))) (.fork (.fork (leaf 15034179680) (.fork (leaf 1925211) (leaf 1925339))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3c1c0ec00f2b2db223ffc1e748f2e2db2a6d62aa7d64403cc439c80f3c079c03c201d841ffe0f3a6dac839cc1e7e11c4b5c504660263039cc0f2c0f2e079f96b8913cc09e7027a029d80a700f2f079f16d180f30d83b6cb116cf1f225479cb67e87a042a2014f80a325b338b8b51e703d0219c2a9cc3cb8b6028510054302a1c0a88053e03c201d841ce65b2a03cf0c9d1b658daeb44f50758879f84712d6f411980f38327443cf01e581e5e5b1f42b303cfcb5c289e7ae75079868f383cec0f408518079f83cdcb5c289e7027a029d80f288f264793b4759a0308f36527296c251bbc86d6038f51e9ad83a1188c6b41005a2b88450022901041acba253eb5dc89e7027a01e100f3c079c07ff83ce90ec20e732d783479c0f40867003cb047111e7f5aae0f308f3fae8b078403cf16b991ffe074403b701fd11fdf6b8a1e7e0761193a239ced6fc1e701e0e0f3e073903cec0f2c5a7a43b016b481e5c51e722e283cbc0f408eef45afd81b824883cb81e6e5a7868f382fc835548bf7035d235d91aee86bc46bd219c819ce0cea033b033bc1a0c0d36035001b201a740d0f036801a6819dc12680cdd048901e5e07a04338169f4b50285a405a596aad08cd63a60c98d062079b369f1a030853e0517014601e5487946aa7353b00db20e46072d16a4814f4d7fd4527819601e4e8caf67c022e1864c6399a127c8c97432623cdc0a640a3e051f812910ca8890a033101251195e89f603170142518cc323e1e6e3be62b6b8dc4ed3e414401e6c85aab0370760079759608200a3ffc1e6e0e732cf5968fd103e047004730239c08e8094b0253039ac1d7e0edf43b903ba8102e081b03a6369501d9ed94c28f381638a3b64cfe03bb21da5b4aa075e44c396040a209004e0a33650e0acc594e03b4b6904b076da426caba124410f686e0437121b581b74071803910387c6c223bac0ed950ed0eed05ae2cb30776878381e7864e8879c03b0167b41ce459fa42b31479c0f408670079f9643db45e8796ada30f372d0ea3a9d0b1c1abe2a7581ea51e8c89eb2c7483bcd0a32098b1c15a1c290db80f8a4390bebb874f23cdc0b1c1abe2a75933f8b42858e922e2da0d83d223d5913d658e9077b214641317550eb3fe898b1efaa41a90ef886d90379238b80e340e5a036e01cc8a1fc0b73a89b54f16cfd83bc913d61de21e6f51ca172c864c6c8d36465176c06220623032b80eb8d94e07e736524b2cc3ffa0b485966b28f0466079b9668d19ac066c066d029a814de053a029e066e940320d9e46cfa1b410da286d243390339c19d406760677833cc1a0c0d5a06b78362819ee067406bb8355c0d1207612ce023c1c88e285a4193a21e811ce4076003cb01e72b594c9d11e0e59b4439e039ec1d0e074603a403a590e7c85ae2c93583b85cb366b90bb2077107dfb619c7fdd66a0b354d91942d707a0ac32a1f66c8d41d901d960edb07739659c76741d840f3807602cb301e780ec0078403cb0c9d1098c0f2f079f839c81e5c596d07839643db1cc596943d0219c0b18cbcc14c5e8f0880db2071a2cc1966087d7c8eef454356068248d78a8200afff949123c38038f21b580df007282cb7a2a180a7c0b7320fc9513509b805c22859900fd0832fe62a9da8a7e87c305662cb4a1e450b5d6062b23485a4b28f595c1daf0f2e28f381e780ec3658216bc087ab077079c079d83c1cb2b4c9d20b524fa7b0770e72079f964483cc439cc0ec20f3f03cf03cb864e88f2f2bfca2d78777c15d0163762da1e6e078408e1d9198338016bac1d5649d0acc592d03b0d94184c582d7e1d841001127c8fff079b964bd08e2047203b203b6c1dbc87710773940d5a25058d228e812e4113163aee64e88f3fb21f040047ff820381cd60e8a43a4590287395924839a33e9c3a141d800f085919479f81e780ec20f2f07ff81e81b1583cea1e5f5fe61ffe07de47cd03efc1f760ecf03f0d903879795fe10b523cdab2040f9a07df83e181f760789039f1640d13d40eab42631639a5c85639abfc5479ca25058f82c6f934c40e9c0734269901d60238963aa13d40e7203c2163b50f8207d403eb16398b1d24b9044c58ef683cf01e580f3858e6b1d10491b18f4b904543d73d82d2163850f84d1e720bd0f96ac6f227aa59b540e47cd41e611e6e51e72c6aa3a2cb1ac846602c74985a238875aa894163481ce563320800893e479b811c408e45428832907a042d502d7c3a2c8eaf44c3d61183cb01e810ce0578a424894188ac0c8a86074f340611e6cb65d6a7601b640dc257f37ca90f372c3c0f7c80ec258a743cf039ccb1568fef07dda16babfcd62a0b07e0f3fafef05a4b0c7589f073f03efc0fc20fbb03f135fe5b0bb45d20f40d87c2c431625d1fd60fef077f22d7abfcd62550b496172b07e588d43c0361111e6e0430043d1299475b43cdcafeed83b43c1210c010f44a650eb90f3704a703a380e940e6e45af160e50860087a25328e6aac2e839cc1e7e079eaff30cd6066d014e80a7807a043b083cdcb0ce0e7e2c32a169016be1a1b45ad139e4a20484c682f105ae0739960fcb0835c9e1e6e585c68789614588e243b745155848879b961500f40d1e728ba333fd16bc440c7b430f3702d70ec7cd0dc3cdca1e2584a42d6016b81d5cd8451d750f371d8f8eab879b9342849d49afa1455342a0f3c57f96c1d87e187f583fbebfcc3ffc0f8c8f8f03e55816879fd839a684cebd879583cf81e760fff2c13a29dcb05c873c073d03b28b02c1f1a64e887610783839c81e5c07600739d72787ff9607113ce0538079d239cc0f2c0761079703c1c1ce55c721ce7606a0c835cf21ce4327443b09604d0ec80f0e03e057f9878383cb80ec15fda1e6e0a6a0537814e83374a01906cf2367d0da086d243390339c19d40cef06798341819ee06740344d6b3864ba3cdc0ca88c574d15079c03cb15c9cafdc84912bf78798a21cb4f9d0e3c88c658215783ae8b3c242bf401e61a55c8eef6833079982ba15e290c8207984777b5ee50a200a8602a201458145e0f2a43ca35f601d3cbe44a5ff093e464ba3cdc16365792250d13e214d7e86ba46bb235dd1af486720673833a819de0cfa0350036981a3c0d3a068781b4019dc191926890ed1120560a7a432a228fa71ed5e65163657b5421853e9879b92628af268bf2135fa1ae91aee8d7a4339033a819de0cfa0687833b832323b44673194ce01e4ed789296ba40351cbc86d606eb83868093ccd9d12770e9e5f2212f54aa908a7e1b53c568a7d7503b879b8f288794c0a4f0c8c95245ae905338a0a545c5ae7b0f372495a1824112e549e26d54e61879b81e581e760f3e03ce15c9caeb60e9e44c395db4aeec8b1b274bd73d879b81e65a1ded73d4320828a8a176d6df6b6c3df5828802a1c0a88575e03ccb43bd7982b635036c95b7c1bac070e071701c68ad2c1e821e6e0b1b274bd4d5823301318ae9e85100543015108b064f88481ea2fc80db23cbe9979573d6ba633e9c79b428a89f508bf22b6ad2fd828f029e9a5b33666ae768510029c028a81e5e0f3e03ce01e580f408670ac870f2f079f01e58ae180f3b03ce15c70ae4e572a42a302a1c098c0e9e6b96158943d054b1ca1b61e66ae4cccd06963d2ae866d56d18e4583a791e4e903d535801b64201a06d803870947a2ddc279809e809ea053b941889f108bf2074f23c9d1e4c903d535811110797c06d90806cc20821815bfd08cc04c61db22722c1e4e879c036c25b216e4806d90806bb83879b83cec23880e9e43ce0261cadde8546054395bc10c820cda296381e65a7a743b6aae01e82adbe07a0433815ba10ae83b862a4d8f3683ccaf3056c6a06d91b08837580e1c0e2e038d5695879b8190419b452c703ccaf305a15e86d9aa990f37028951e685458ecdd770c06d9a5f30f37066b019b014d40a6f029d014f03374a01906cf2367d0da086d14369219c819ce0cea033b033bc19e60d0606ad035bc1b140cf7033a035dc1aae06892b5907a0ab27d6b183cf56b088f6d692879f95960acb284912b42d6a982630732eaa1d5a95098c07984797d650ab4303a7923da56925d9ba1b641bac070e071701c681c8c079847978f8e1a1deb61105b9816409f463cda0800893e479b9443c9cf24e95046ba23599eb2d57a049f8255a8e942a1eb22415982448565c2b402119ab08d41889720d65a4543028b81e548f2f074f23cd9a030d674458d2c0daaa7353b00db206e12b3483c9d7ca8d66b22c8879982ba0231e9f3c24f91ffe0f3705b981e65aae654ef457301860213e90f45db2cf8685c39171879b82d2df5d43cbeb05d1716b22418641e5e3bd76b2991716b21d593c1d3c84c627cd0f368200224f91e6e50ee273c847b411ae88d667aca255820c8eeca1e5e560c4233039ccac4a5543473903cac1e0e56352b1c155483cc415981dded4da1e6d049104c3958bd0ec00f3b0797561183cc21d801e76562a42184eb99d9c0ef35aae48a270289511184bf8262c20d4bdf5437921b640db80732079583c1c1ce40f2e03b003cec1dded61103cc3536caaa0360aaae10f3702b301638a3ae086baa890e730795839c8ab8c84912831155ed3916b6a7074f289711e0e0f2e03b003cec88e4d5f903cca2c6aaf1c3cdc16e6079a680c12a9d17e41aaa435d235dd1af486720675033bc1a0c0d0f0677049a0244851cb28e681e519ef43caa0f32d5d56aa721b641cb40f365f5da1708a02c871e436b01ca08030540b6e3b0f3703cd34060954e8bf70d5521ae91aee86720675035681b140d560368066eaac1555d4aaf6a245073983cb81dded5be2aa687988200a1598ab628b1a2ada2222811160446073530eb83a043a791ddec27b0f330e9e473983bbda8145588265fa1b640db00dda2ad10dc581276ce47479b34862140c10050c9886d806ed0dc58093c893b6ac69564c11b6897602160104111ee0cbe3365064c46e5236bc1c740cbe02588b7b8200a12c808384d02654a88aba0f40f305776206d906ed0f6c879b43cdc0c120a9b030e218482ce88ae676a70e73aa870400449f23cdc20cc08af7807098b02630e9a830954efaaa883a79130e0f2e2ab32f8e19d7686d90387038b80e340e4691b7555b48352f7d50de486d9036e039181cb407321b088dc0479b43cdcaa90d5536532b3a089cf254d52756492ba32a0799aaa68eef8263361d87235546a8f387a09efab65d828cbb46837081c381c5c071aa7f353fe479f5543a417ad8418e9c3cde7c0c3c1c1e5c54f144f3813d013d40a76029c03cbc1e56553608e221e12a4543cec23888e7203c201d80aa5c0eef5d9451ea82489546d172c8f37241021b640e340e46072d15470a0304b9068eb02fc80f28864a464b217e0db35544832644711904086d9071701c681cb4064c43c2154411e6cd011a3bd0590079b920810db2071a072d01e101e4e8f266a7992e41a3ac0bf20d5521e510c948c96435d218c0148c0631062f019c834c227fa43cd234181e548430a39b501868f00f36879583cbea76c17291e6f169e0f09538a16ed3efa1e6e510d4c8ca1a191a1e86894339033a819df311aa9124820436c81c381c8c0e5a2a6c8798821836daa8073150a417ac74d6c2254081e6d05ca464ba3cdc130e4e792741143c59d6c54b72a48a47b50ce28ce6433a219c819ce0cea0350035681b140da606958343c0d200d5603681525c09b4109f2a4c501f82e523cdc19f48cfb467f233fd0ce40ce7033b033bc0d0c0d1f0355036781ab60da706a30363c09b45497084f9407d0c388bdb0607a4aa879b81824112f40ce1e4ecccb455f4f9385edd44682e523cdc177605de1035130a453d43cdc11ae88d6483301124112c08af216b37270f3105662a11151301e760e7203b0151d90860547d25c8340610923366217e41aaa46bd233bc19dc10b22a2a0e9eaa32a124488be54711e6d500b9b310f3728070d0187bac891702448d088129eb604453d889f1139d4a961e6e501825c822fc83554879a4777a1ae91aee86720675034181a1e126828e683ca9a89e3cda9040a6db1744a1b641cb4659218f43bb490411b9d1df705922a05150a41e760e722a228eef922436f0aa1e81d801e6e0f3658a303a79130e51d79f030400479b8219810d4086b03b0010290ce286744677219c819d40cef06c501b401af41aaa085f0de2099ac1e66a84f5026a3a03a5e904086d9037082dcca8183cda0b1c0b1a241021b640db006e10723039c8a82e4b9045f9463282b41504999beb71628070eafa80c333e976f2d40d05b98fc785b994f9d118d119209234746776d2082172cb701463b839790bb886d602f481c7815bc859e0b9353be421801e101e5653ee0f41040145f902dcc1e6c859002e102af80b428ade4215020dc43dc33681e0e0f3e079d94f929f4427aa9e743cba9c941005a2b8c00b9a2b056629f023cbca78047121e5e53c0073901d80a79e0e9e69e903cb8a7a2898703cca3cdca174d0cb77670a2a0777aedc43ccc3a791e6e0b1b0797129954d7e86ba46bba35e90ce40cea0677833e81a1e0cee8fc53b644ae8482085cb34ed11e1e0bae02ec01e49a3ce07894617117e241043c1ca70a538829d503cb8a7240e96075d247b899c92e421e6e046604f514e540fb40e96077583fe80ffc0f9603f1216389a821abe03d934e5d092209870435cf81879b94aa478343368a71cd39128f3879887d70db70a2241f32a714b6dc03bd2edac3e65479ca40a3bde151e0f9a68f38fb68200a2e591e6e0566296f94c58a6c68a8f02a502a581cf60ecb07bf83eac0fb00f566722a3ed91decd2f744f382c6c19b43ca61e51064649cc63d02699c141510a280a2603da265e87b9d4d801ddebb691d3d046604f501e8119b40f2b079d81001a698880f07478dcc14d7e8bf2035d2ef100ce40e7f4679033e8163740ae1e5c0f3e079b81d801e4e8eef5baaa2fc84d7ebbc406bd21e657c700cef1e530f28819dc19191da23398c127c8f3705f982fd84d7e86ba46bb235dd1af486720673833a819de06a006ad036981a3c0d2b0348035580da00cee026d1383114cc0a6b222f232189bae9674461781164197685b60949530603ed03a581dd60fb607fd01ff81f2c07b244f394c1d08cc0987295a343ada58d43b2662c336814540e72297994bdca5fec5c30ea94f8845f903a79207a86d9036c01c381c8d180a08028b9642a502a5a964427a8a5d68a8f076583dfc1f5607d82963ce45a97103cb89f108bf21de203cec1e7c07602963879987bf03e380f914b76139c0f2ba5af0a2a04c393e21906aa6bf48db06a083b001005172cd2c1454781528152c0e7b07d581f609c8a8fb6466d14b0da58e19ac1d550f3704f502c6c130f3a5e1e6e52aa1ded0f3b295683cf81ce40eef695d1163874f4119813d40987295ab43bdf1c43cb81e6e52ae6741139e40f40a6bfa1e350ef0f330f37024883cfa954c3ceca4120f3f03c203cbca442375545f903c1ca530bb3762c481b64a40a8e9e4387039187789180e1e5c520542b30ef100ec011c4074f239c8a4ca84a8049f21e810f328cda135fa1ae91aec8d7746bd219c819ce0cea0677833e81a3c0d3a068781b4019dc191902522ed119cc60f26452503cd9192e864c5a030d048151c8a4e052d0297c1e54b4390657adb100cb00654431a4e3a83d021d800f328cda05fb09afd0d748d7646bba1af11af486720673833a80cec0cef0679033e81a340d360350036980d180d3a068781b400d340cee0c8c8ed119cc63692266da1e690db206d806ed124a4093c893b44750241c1e6c84004200a24f9192e891602448c8e10820d027020881e51099c086f62de948949a2408470211019510948a057142d0a3e053d227e99a2494ea672052165a030f7596c088489053d8253d67348dde459f3263a4cc8da9899b686d906ed039581cb4049e449dad81114f60a5a052f5204879f83cb80f0851f676d311ee6eab064c44a7ad0d51bbc86f2436b01b701c1c073205472297c195ecd44462db6cc8200a2e590a940a96054b82068a3d6d1e707db21f45118f00ca8bbc3e6a1e5eeda60b928b86a3bf0566a3950400449f34049125c890a0485b81f9c10819310b740b7627df0caf84f5134b53554d01b1af509ea9a7d44714d55235e96dceef9aa24822fa16b73622092231454d90511b8289145da0114289dc144190419b405fc078381729192e8fff079b946490c3c0c3e061f819400ca40e8f03a483b980ee80f1f03e481f601fdc07fc05cd02e7c19360c9e07f9b46900f02898b28d303add88e285a42893cd3f84f50163a891c28a8169c155419f9304701b2e8d9a436732e410ce40cea0677813180ce2067e068583add0b1d3e961e76518d07ff83ce90f3945d209220a2a05a7145e4a30289ea02c70261c10d60e721b3d09ace7c2c3ffc1d2e073403aca3a98a2f0408f287d075682334f8784f513e1c74f424b908f072ce0f30bc2403cb1457d13d4079e079f83cbca2c20761073901e101ce64b904777a3cd91d3cd12726baccea82d2144a074f43bbd1ce60761a2a9046e432621b910dcc86d606db039780e4116aa1e7e0e72079794520a29485a428a621e127dc41e109b1144de0f3c24359721058e058d145090b480b562894339fa89e23c780f14cb9045a502dcc78b544dda25e4b906898133b667d544c89720d02445a51449c75743f59169534caa25c8b731f974b90689503abda24f348e49ca37161d3d04668881100d6676adcb03984212824a54458190e8d9746cd290850ce40cea021a4d808200224f908e2047224140e9782d202d3867dccd880f030b4e76cf07945e158f2aa54a32a588f6d265c21644f56435d235dd0ce40cea067d0343de08c261c10d73af21d568eae474d22d2e0224193116e60b7702c84cdda87b03a6999f8503899a7058e281d336ac169c0b731df50b1b04c3ce8483cb50eb830cce95866d50c087f94ccea871a33580a8c06702666343010f380bf2797d50e14543d0dba868a1e70797c8641066d02fca8604f7d5a19c86d9032083368a18086d803870391817e4ee369998079c244c07a09efaa1b64779a1e820b4c26bf435d235e90ce40cef0683033b823da092f423c473f83ce03cb81e0e0f37079583cbca16a8510051501e580f093ed61e7c0796a15f040142148215813bf346ea14689e604f501d84a0c43bb11e60a1b640e1c078408e23419284c41e10a1040761284b13ea112fe04c6079d83a790ec05076a0ab43220806c4eba8462f7d50db206d80387038b80e340e4605b994211dc6cf305797c86d90387038b80e340e4605b981640a0921d0a08600e72079d81d84a0f80b73a0c75073283a8eec4a0760eef44c394169dd9c25fca0b6eece0800893e4238811c8a0d6898b075db419e59752e417762503b075da169a18c4262c7762d8fa098cf7f6a0c284c61d3d4b905dd8940ec76c80e9a42d30eaea82bd05582d31415d832047b60b4c419096770e73282583cbc1dde898b281e941340f093ea208604a5b0f330b1b1e12504785cb22af9edec3bbda08087ce5e8c21b640e1c0e4b92a1503d03c50ee027d44eec40f08363e9f51058e92e344711d550a2a20c8028aa81a511c474bc4891f53c29b8323286864344219c80cec0d260348a6978200220181014086f21e50401447d811f0ae9c17f097208b4e05a51348c7574172917548bfa5da886ba8677833b82165363e0f348b4b1ddf064a464b231dc0c74ef4aa02035ea0c75351a19de36e680454d0d66b29401a7fa416389b104ff567ffb3435122e06d9037f01c101c5c071a072d446f83e2133f81f8ebcc15dd881b640dd00dda037f01c1252143cd90c98cd0d527281b640dd00dda037f01c041c5c071a072301ca41cb409f302c810cd09fa04fd944b313f7d67821c7a0b928b7a0258824e99ada0b3e6833064c67df0253d6e028caf46ef21b580e3c06619f95040145c381224876285a1420d44618200a2e590c9885c9465f044790c928bce059f028188762841a120d0e5e439921b580db8071e0379188c82c71362016941e6a1dde898b27d8239cc0ec2ee021ce6076124c508d0d96c6be29436c82a2dd9bd32ee5c84131849caed9213d40987907904015dd602af87a70bb505c1aa31e808520976091d24e52686aed900db2070e07230d845ee7410050ce04d0d5da821b641194070e0723010416c22083715bd4cd2972105fc9a1d054e20890cda02fe121b4811f2cb21e7d3de6172c8b86031d019a90c28105b191f47f99d770400449f26af89eae8a6a0537814e83374ce951be9280641b3c8d9f436821b4911ae86720673833a819de0cf30683033dc1aee06890d5512a509eb2893f04ab022f91094da5a0800cee3127d4eba9ea346401e21af0c811acbc1711af0799479781e109e0e85a42744a2fc80bf81aaa435d235dd1af486720675033bc19f40d06236c2343c19dc08d6446bb21c80a20051204470f03c0f3c064c43cb03c9d0f3807a043ca23ca992560f26452d019c0148c4f17054722e3c20d48dde46efa1bc90dac0daf036e0395c1cce073227848192118bc0caf4615866a87072383d0e1086d606d781b640df00722072f037d81cb44f090324231794b34193118ec475a9dbe85100543815100f3c0796032633b790c8205180793a1e700f28bffe438f21b581cbc0e662774a6aa917ee06ba5df333ba10ce40b4b036403cd918aeccd721b14ed29193064c5e00a19601e6cccd7195f04a4444f212d81054da5a9db611cc03d022d3a744c19c00f3c079603ce13af50db20e5a276893a251696eece17e41aaa464b219290d748d7a4339033bc1a0c0cee2761a2d2c1e6cb6fb0f3546d86439014480f288f2a43181a6f83784e8685a5ce899efabcc1a736cc2c832622a280b653abe9cd44eac48f6a19c50ce40cfa06c54dd383cb01e7899961e620b94ce6a03048225c8c80061c446ba17b019f48cfb45d5219c819ce0bbf26d02347c0d540d9e06ad86a7540d426da9d0426bf9d090a6a0537814e83374a019036821b4919d40cef033a01a2423daf0466cf4486d2439480b871f8f7d4836cde2023db219a0d748d7746bd219c819d40cef067d0343c19dd39ba14d40a6f029d066e9403206d04369233a819de06740344847b5da246aa91af490459b1f0d264693a19c819ce0671067d847b5deec1824112e4e572724a19c80d740d9e135f86a149c70cdb826e7cd998200229ac9c92867203388347c0d740d9e135f91b6d684eb40c4211126344db433e89c2f38e20ce04d060c93040145cb21528152c07d403eb01f3979663e6a094886341b6212224404c285a0800846a446ba108878848827020a138910ce40d2606ad0362894a0bb55430e226d90b0206924573233bc3564347c0d5409b625282349d0d288ce706778362c0d5c061c5daaa16045734100119f40d2606c5082fd08d4861c4457813a47884882794a1093e464bb38009bc68ae602950295809488654444b0303c0b6c2bde080088b60309011a911ac889602248f109108e042426f4a19c80d400d8a030e215d8181e31a45db1a1ac10a640cef06973682849f21a181a3e0d2a02522136a493c1001127c8a7a66eba1164116c08af025222b98081484ae020a31928200211a92044844994a30609044b81871788e11aa127c8c974299014a814ac04a4432a211280c104dc002352273c09d404e24c03061c867da33fd19ce0cef06938363c6c4e84e80c39093e464ba14840a40065442522184408b2046a44dd026f84ca2966d0c390b4a92e306864687a1a250ce40cea0677836281aee06d2135fbc4382e522eec177e271a0802857142b8220f98a7d267c53d419310b644d8826c9a19c1b58c47309720cced18a83418835d235dd0ce40cea067d0343c323334c21ce4079603cf135e897880f0726bfa1465b53419c6677c3cec9a7e11cc25c823cfa695c3cd99aca4d7508e602dce6ba49395b8b43c1c1e760799479f03cac0ec00f379acd040146ed024e90854091726a1a20d8806533f874f419c00a32064c66a59353c6d2a86d906ed01c6848468401439921b700de40b7604a7a12248762847e059b1350d10aee0d60c98b716436c21b65b4a418e89a9086d99a1b071a072d10cd10b3419266784a7120802bea9087d0eeb269f0eba88e64d23a67f26aa90d748d7746bd219c819d40cef067d0343c19dc10b28fc544401d6d44401d4f08d65a1201161e05d2a5821652a521e560e9e43b001e811e6e058e267f02d2a6784119888e2cd1443cf03bbd0f08371652728f368200a2e590c988c2e02150215dffec106443f41e100f3d33ca192e853402948f96832a42d3a23041bc01c7e07307d5705a68fa306d9038d0f4e03f941cb953fc86dc037729ba8200a36ac1bbcd99a32389b5294cab78821650e9a45a70eba82c702c6899e88a86074f307b621dd33c499c23bbe99d43bbe16963bb30f330d0f0c8cc922833812f149788d06299c88a861d9bac5400db24cdc6831314612b20f951a0c510e984f6db026eaac4316d814334195f0dda8b1b06f00384038ec6854253e1856dd4699a6c29b05b98f5a85b98eae82b3132ec99984ccb0f413bb105b9ccc6833807a09d9baee180db2070e072345a2a5dd8fe6a41021b640db0070e1de692f1c75d41bc01c7e07307dbd06d89791064126542279813ce04f40326247111e4e8f2653700dc908888100d124aa17250dc886d606ef0944079b53241993e07995dd882dcc0f3485a6079b32f18777c15d07c70cc9742d303cd90f34a4e525eacbd48777b2f350a880a8b25e2126287c52f90698868574079b83cac1e7c0760079d8de20988e4c7d42d303cd90f34a4e525d78f9790db2070e07234c158777b307c979a0e9e4c8c8ee1898b091be25de2100108028b965b2eb10e00db244394387038b81c5e0e46038f330790dac05560557116b00e20071402ee210410ae08ae7021082f9c081485884224a42f8793aee189778b65d621c01b648872870e0717038bc1c8c071e660f21b580e2007140573cc0fa52c0c9786c5035dc0da4f10e1e6e0f2b079f01d801e764c3703cca3bbd986cbd231ea606465ec7d30d00f32cc221d3d046604c38f6a40f32bdae479b22af80aa8f2ce94744a9608f6ca91849f2325d0a64052a052b0129176ac1952865c0b739811070e8b774bc51e6d040145cb215c515bea2c0260a015800bb8859198253dce4200b2e605cb410411796047e1675040145cb21558155c05dc42082232944141005172cbcc15e5f2eec46c6a06d9036f01ba00e1c0e2e038d113ad0b2005410543115b46c10cbe902ee28b010be80bea055582d190820842c05bb816f00afc113711b7040145cb21931179605e605e702b7d0ac4041042288108116ee05bc02412db5933648b8722bea17250c7c62961516dcb66cba86d9038701005157c3b504c6996219dc30ecdd8b0286d9054301c384db716ee977685446daf05440806a39790e608732436b01b640db8ec861e6c8b9642e1017250e3c8e3f436b01b640e2c0718039101c380b2125a2201a8e5e472fa1cc50e6486d606d7836d80db80e1a071501c480de4040142e102af816e618d3057382dd808208b0f4232094f82e102af862b8bb504c69817d00820842c31a30400449f32a9d19ac05440545840350ce00e5e472fa1cc10e6486d606d781b640db806e00372038681c940e2a036c01bc89660cb374233027a80b1c4b58231792d9d08e2047204a30251c1d7c0770077303bad965c3d241d7707a0479d81e1096c4c92988190f3e25ae23cac1e6e419008f6caa8879b83cac83203d24967f043024a801e100800893e65a4a11c408e4094604a381dc01dcc0eeb64b212cb875dc1e811e760f3e079b92d0c76f52bf66c7c440c0795906401dde89871f1c2eecd0800c02e020531cfe383d2c4a59a41e6188e247120f084b09474f311c5f2dc3cf80ec12cb6130f209e1e6f2c86145409871db9b2c80943c9652061d230ed0ce43902035d2b1e879dcb1e8515047b642652c5113ce09ea079792c5c0f30c4602389078425842ed908e252c1896208eaa6238c95083c212c259618bb641d3d4b0a62300e9e9f2d8eab92b20e9e874f29158793c3cac957c4a652566b2b4895d64afb03c212bf092623bde6c7c3bbe6e9837db6436927f832324a1e64eda19c80d50ade7435d0367819d406c6061db293c3d04261c0f408a2a0c58106408e1e48c8236c2d8197cfa484c2443824bd0ce4471d6423030e9187686ba06c3036784a6abc3f1b9fa92e9d98c1005172c8a96054b92a824a841005172ccac442a502a58152e07ce5e5992a807cd52aa5130e07a043cca28a816e6f6aa08600f2f2554a47b50ce28ce6433a233b95d1090d7174932a580ce40ce70675033bc1b2e0d870368035e86e7e1e820f083d241ddf45fb2485a12441e7c4970079781e12523d29386e9837db64368115893fc05884c8c8306c5bcf276e90b2172a0dac371a94f04a3a242b010010b94c635046b2116008b43c0b253e219c81b140c3a5509230781b3e86d245d52339c19de37ba067b81a26533410010ce20cf603434a668200219b00a7819ba59e0118d41b3c8d9f4369219c819ce0cef067d033dc0d1208d6422c011688ef4102a6f104a5b429e066e91b3c86d24339033bc19f4068976890c976433264650d0c86895b68019c819de0d8a036929c58423bc42830484e1a51005ca829e066e91b3c86d04339033a80ce9287a238849b542181272494803a7a7ffcbe0192c54a1c4288014e40a7407602518ca35867d233fd0ce40cef06c7c846879583cdc9262c866939505ca6436928790ce406ba06cf03cac1e6e374c25089276d0d50ade7467501b18187687a057a10b8b05d5433e81a9d276e0ec00f3794333b866c7d0f2b24ec928550a332852942249722498aeec641d4ed140f30b8091beda470c6e98486d022b03c9d0f32bc221e60a1b641bde49fe0c8c8235d93dabc0f9257040042e521a191a1c8d0f43390339c19d40d4e06c50352c1aee0ada6444030e917bc04260abd49db46a7219c877ba3ffe5f0083c990e3c8721436b01b701bcc0e5e073301c2888a48a7b19d3a4af856db249456d414f033748d9e436821b490ce40cea0677833e81a9c0674034491fb4768849315dd8879982e52325d0c02060206530329c0ee0075a64c2830dd1f7c8d8a46c7aedc40ce40cef07e5219c40d0c0cff8fc536b1428802a180a320a2f079d83a7993588cda8b8b0f3703b001e810f288f2b24b88edd86744991903cc28fb47be43d8f0f3306a046a3219c80cec06ba06c737119b02229ed257c19c50ce88cee5749219c819d40cef06c501b401af4f0fe09d2040a4413b35386d5a74492d9086d6025e340282e52325d0c02060203b801d69186e8d8a43632363d483486720675033bc086806860354033fc61bc2b6e0f408cda55f13b37436c81b600e1c0e2e038d0392c92ca3a7a7a70bdce42fa315c82c7495b87658d8f876741c790e4286d6036e037981cbc070a928d4948428c925400f0807985f1c2ef656c7c0b7302c80f72879b41005172c8c2e02a502a580bac0baf20178f9a879781e12499410059260040142082122810ac0429049d324e508f8492f44a7a29f88ac4193113e44910429711194195e8b7a120d36b15b1f0798820d492d823e040b8caf424e9091041ae1e4c89eb1e4f07a061ff23438309014a84ed4100111aec7e711ad0400433e019f81a1e06c2036201b1811ae88d6484e0ed10781e060a061bac678184c840a5a12477a8200a10412076848a042b0a1aa419214401e7c11c4246b2ecdd0db2070e071701c681c8c0eef479d81d801d3c8987058d8163891d2843008f6b18bc0ce88cea036803cac91240f3720c801e817c70879843c20d845de243cdc1e5648e1466d066e90f40c60d028c0794a46b81e818dda3e3843cc21e106c220b7302c80eeb079b50642458c1729192ec8c94300818080ee0075a477fa30dd9122098706c52553642643cae46341a817b2321160ec00e9e4777a261c912c48a3242283cdc8db0c8660339019c40d0c06ba06cf121301876bc3f085f11b74915ebe7d2443a4ec83d021e650a3007945c142341d77668ce72351218a818ac06c10c15043008f6a21ac1e6e378820c801e101e5e07a043cc21e657788b6356c23489348f6a699644943cde437c3cdccdd41729192e8601030101d691dfe89ea20ac11ed9a938400a13805ca8200224f990ee092f44972242c1214040a4475812910d0c867206cb8322919168c6a4a150d0b467781b381914c7ce19170a271dde0ed81c14466e929331b620ce28cee4339033bc1a9c0d8a06bd33b1864bade2090b68672067d0362876888c3b4344adb40181e4ffe0d0c0d9e8db70cee57442deea165464650d0c8d0f4344a19c819d40cef06c5035dc0da4a9820d8c8d8f4675033bc0d080cff90793d37187506a04351235190ce40cea033b019c40d080cfe0497320b4497c1e810f328f2b066d106423f3424f9192e8a3644890784079583cde414c39181cb4d97a080088d7446b220a8bd941d82412c1639c7a428a88e1e24ae8fe08538029c814e890323bbe0e100e3f02e4a1931768e91454334a476851501448144e47f7079f03cbc1d3c87a0479d9202c0f28879847952ece1e15c1001127c858e1beda470c6e98367a0d8c2235d127e106404ab10850628a884a0205222f96796339a0db20e5a8fe90430074f221ae3eb432590c948630062f1a61879f03cec8fc23bbe0800858e1be92235d15b68ada4415b7ff858d8e17076ec1a850c8cbb44a3e7a10c01d3c89ea0435847b50ce88cea0368066e8832047d36317aece038741e818c12ecde19b43df27b4311c48f9b0c6a4a2f04004200a1729192ec6f423a2210080822477c075503ae919b418b0201711c3c0ea08eae5b2ea1b640db00704020831e8d24d086864687a1a250ce40cea0677836280d900d9706bb81b4819168c8a5278819514d6e0cc620228c5a82e52325d7cfa092f449721d4511d6090723c4a1a191a1e86894339033a819de0d8a03640365c1aee06d20645a322949e206544b0b2331a022c24f909488eaf44b3824280ea48a5a04d78287d0c7c1c8b0ccf8dbb04a7c261c8ee81e82127c84a444478419108d0858c117d0400449f233683160470f1f3e824bd125c84160415023ac8e98867203430347c0d7404a444db012d808d08cfb433f233f919fe8ce70675019d819de0d27069f01b241b340d4606c78322d1914a5355278814894a30585a127c8cfa236c211a10b1804b6045f2cf3025243a79130e473f1a1c1008e398c10010d748d7746bd300890ce40cea0677833e81a0c0d0f0677024b98e58102a0800c710020531ca58e1e1e82127c8484237904a48497a24b90908090b03d02f9f48e0e471d4339033e80d0046f211ed093e464ba1a181a7e04a444ab91bc90cfc8cfe4675019d81b340d46491b41900f410d064685a94c80ce40cef03670322d4a54943a0b94c7024685a94c819df011a127c85ca4497a24b911dc0484025221a190ce40d970b3c83229175485ee24cb0e9e44c3c6e48200224f912ac08eb0bd904688200a2068103c07ce5e60a1b640dc2070e043dc62fa32983cbc8d9891c3236f22c6e302d19543cccab416cf4e08a192ebb445ba71a858200224f919f40d06046ba2359125e892e44ab020a8109404b6216b0f27632b91af933748d9e6306819c80f288cfa2338a235d11ac8a461e0b8f26a343b116477cc460d230001e618d5807995bc411ac8125e88ef77ab0d064342219c819d40686033f3b4482ba0d8d47982b611036c839688ce80c9643120eecd127c8c974479024bd1a0c8d074342219c819ce0cea067b01a180cf406a4035b01ae00cfc06c6046ba235918768c3a55090f555127e04b81efe089e83ca319c5148c0a470793245158c8006d9061da39181cb4060903ccb19d00f30aa7815682d9e80b24fe5a63a6b61123250c968200a2e598cb007995d9b01e613bda221205472297c768e86d9070b839181cb436da58e9ad844192c86300318817710bf00ade441b8ab682de24af82c70f8e10f30b6358c6d4631631d918696c6a3cc1436c81b841e5e463676f30b9663201190c0f28863002ee231dc79b4ef988c1a19ba78870d8a46c7a19c819de0cff77bb09ce07979181d6c6a33c65b08c63282c6022d8237c235a6e123cda8c26460c8c55040145cb21528152c0adf1f35461a5e60a1b640e1c0f2f1b1b83c9d0f3089eb02c706c611e4c844a046baf0c119aedd321e4ebe3803cca27ac1e4c8609044bbb33a306866e88c1846000797916403cc4f9d46cf4470c1e5e4608436cb6da9e608f8e00f3290d308df3b3e9f21a15c58b5815c20b1c367a15682db7d11e624be08cc447103c245f4836c81c381c960bfe673907600200a2e591e7c45c842a502a58152e054c040d020780bac0baf07cd31778185c3b37436c81c381c960ade601d8bfe843d02b7d33588e1a470da1c391c3c8a8604f701b581b5e06d906db037781cbc0dc706e5838fc1bb605c9424f212c4ce0d166d150c45c40f312a011ddf4583081ea9b6c0db206d80387113ae2ddc303c147ecd420802864c5744a2e280b880caf45bd0253d1bbc86d606e301b9011be88de53ed3dd98200b16a05cb417250b746652157ed89a186e8606030482ea9134e432208028b9660182d844157e05601b220571a23f1164913cc09e703cc2dc9c1e4ec58e62c4bb64a239458fa0fcc3499de60f36a2c5079884e7309fa21c110e549ece11a1e6f16120db086d91da3a451514be91e68b04bb2776c90f2b8a97372e453f013d88adb15a2172c85c942d1216810e3c8e3e448d8246817d4056e036b036bc328843e842ee2389c8d8ceec4798286d906ed01c39f03410050c98bb271d9bac5400db20dda06f78385c0e1c0e56049da12796cc63e1c1a1faf879102c08f7041f0ccb545800dde426c01b584994871c063f232a85bdc1e811e760cda22868322d1b2e8d9a4339033a80d0c0d9e035101ac80d8c45265d938ecdd0db20dda0387112cd192ea25c4e45a1824186c8611032a2f8e40a42079a4ba72d98c0b6c0eef4838a49a0b81c325d1ffe07995dd882dcc7982bdc203cd21b641e4c8dda0387113ad3916be0611f6a3bbd163c92680309030d96c940c0e032a313188e4c17291ffe0624225e81e656c6a3bb11e5f22dcc7982bdc203cd21b641e4cbda046270312c0c5006e806ed01c040e1c266603ca2f8581ddec4eb42a08722d89c818b0493b82c7989a9006e0802c21542de015f808a2119c1ed28adf82e521504391698b0493b912f9898c44d4094902ea924d006ba46bba19c819d406d02f93040045cb22f5c24ca05dc493402f380a0888ea0495a21183ad4841102de0481849f214c80a4009bb0c55a1170094892652d0914a2323d36b10777aecdd0db20deb038081c100e1c0e4622590c51879b42e5914fc054104f70897139168609093b8f9440f28c4914537014842944191e45dd031382d3005dc43cd2322945808abf063302ab80ae084d205f58db590a088a1f44750241c495c24f92c1c4482061b2307c2524250e4934019c81a4c06a0053d214a809d02d8c09490d8a43390943917aef30e88e4079843d028d0d68728514051503bbd7c881029436c8d975f1bcecec3cc415981e7d1182172c8c7a1b4ba19250c948bea19e522d1913e486310b210a5b221c110e516ec455210ae10421e77116a765110c614cc0a2604eba63bc4d75110193a41a810d4486720675019c40d0c06847051064c5ddf82a3914940a4b04a7a32bd0b8c0c2b04bf219a909e4a45c028629c9836c289610db2094a48cb04c622121109c1ce440440f3331461f8f31501f8f25c00c990e5e439921b580db8071e03790f94c2e4c2d7c68442c7e4cae240f56c0886d904bb81b606c52253e1d0c07e4458d3b2a82ba10ed90a20076103cb01e781e7e440a4338019b819be0f2f0200a19310f380caf439821b640db0440e44450222e01f50ed58816ac8214543bbe0f08dc5a0f3843f7473990fed0a280f2f21fe81e10486a3cc1436c81e512052d0e60f08243583d1078403d022d7c877709ee1dde8a2a02890289c87988a7e02a081e510f080f2f079521e811ce6415621eb8f36838f21c810dac0db606ef01b988032253e7982be011e1c0fff90db2071e46eb01b581cbc0e6684cd0b9642d50ef3918f405c21b872f0e00db2316245f382fa82c550edc1ce63e011fff21c811b6c06e60b1230eec0f080f2a4835a296c118c0b8a08b890cd423741005172c8a96054bc20a8dac07a0873943b3854590c44806c39cc0ec30e4a0a3224ea1274bd191bb53d18436c8385c1cb443a2046da1b910dcc86d606db039780e40920e872e8daf071f0920d16e60e5e612c81b581c4c0e4e211f8afe87138393c847e0afe45b9c2598200a2e59866e89e604f3813d014ec0a7721c022a58152e07c103ea01f580fb20f5648a48231e003c1e108670079e21a410d1d0f2c0f3703b003c9d1e560f3f07932229c85c043701f7387a08200b0d5110ec08360777af9f40f288a461ba022e590c9886e446e521b581b5e0722072f037d809cc8c16060b81771195e8614052f83cd9170c0c7b49d104015ba121b581b56371602082118008dc86e646db01c8082a6fffa08604317079f81e587d863ebe48068fff90dc886d606ef01c300e280e661fcb904a0793c16c832641e701e570cb208a300fe172c8b86031d016810c948bea62c50a8b2191100da169a335814fe0a8b0338019b819be4319421801e5a18dc39790e6498b9436b01b700dc806f27ff3431103cf42fda17e430b85b9876a838f21c810dac0db606d581b9a185439790e6486d6036e01b900de458920f2d0c26831e10061e5e0784217fb0c1083fa1e820c98b716436c23cfc0f3c67de0f3c2564079f900d876d03c681f160fa707f501fd8202287f8472f2397d0e608732436b036bc0db206dc03720379c0db006f212b230b7d6e2c0b8a03bf2253d820e88a60463c03e8200a95916e2c077e6083a231c08dc8451045301041129e842a12fd0f37214fa10c0854007960200a2e59852a079e85910cef060f1b4c83b001e101e7e04015dd88f3050db23ffe5f008f0e083da871e4390229f8150c04f6036b036d884f60728037303bbd24488674467501b403374419003d023cd9848085c21b8721144114c046c200c010412b98885e0b15417c831b41ff03b0109d50f2d0a6a09ecc50e501e040145cb2f0f885228a96054b81f580fb3082a0f0841ee4543109fc8500427b47fda1fc17d76bbce438f21b640dac06d806ed037786e2cc7d654003ffa1cae86d606d58dc59e11ceec47c02119b5b8b022986d7e253e0f2c42122138b05f20cad09ba135c2b696f2cdd4e16e60eef5f5d079aa114229f8150c04f603c242558200a193111b40b7702de0d9c4195e95cc48fd810a862c4863a063b091f8200a2e59106e34210ab5079e211e810051e6c87a05de72faed0db2071e439021b600dac0db606ef01b9884808451045301041129e848c2b993f9711b710cc08d0111e846d03cd9779c85c2036c817251c8c0e5a038f21b580e28072803d02a8006e12c01802c522b1c62c48b3f02de15cc83cf01005843287900206010387982be011fff21b640e4086e106db01b9810fc589283da8eef45b98ff6c3cd462f446fc10018412172a08028b96454b02a5c0fac07d9077b305f022570812162e37b720208deec6ea82b6a7c023c3804a7a231817142c3e19b441f805b981d800f34bea71ddf08c7825b049103cb01e7883c041d520f301f440fe43bb103c60dc587d7cae8942de01b911714454e6e2c8f3f77633bce436c81b601e5e07841b8b3146854303cd916ac3bce436c81b601bb40784079783cfc6e2cf6ca83a00e722047905f516ac3f1e839a8eee45ab078c879f83bbd1e5e41a41f5f295900dc88dca437321b581b5e0db606ef01be00e1807140391039981b760df6070581c247f2e0b96432622e3816ee05bc2094032bd129e84dc02980573123f623e6449b012640bb8845120c90a8e9b8b212681b5686d8436b01b640dc806f003980fe5c0c98846e44530253d4f7c64fe3a2a3c1a1dd68b5f1d7711cb0c948526a0c4c18c846f2925846fc90d4777c172919dc955c369b05ca4338a33b90ce40cef06c50365c1af40c8a4645a93c40bc0509a80881df209220f2b82f305aa0f890f0702e52325d82ae85d205d303a2c0ee005cc05cf01938193e0fbe60b5105647fd433686c4818e546c52362d0d8c86720673833a80ce206ca036481a101b34122406452637c645c16a87efceca461bc39ca09342368118c0461447f08c720a821b5a099410050dc8046e422882298114e403f442b82158827a8e5f4398a1cc91b5e0db6036e01bf01be606f27fed064c45c702ddc15f60caf4587a297c18560e2b427921b706fd437780e180714072f0399a09441c817fe68db6022881b9823741931171cfb2a0b948c97608522e9c0ca20ee603f0304700ffc85aa0fe30400449f2336867e4955406cba1b392cd886720677819c40d0c0d0b0934024b90fe285a81f460fd78dac01e611e6f041a31c01eba0f3c40fe6080103f11e1e07c081cb0ebe03b240e583c903e5e072c336881ea9224514a05570813e8b1a679b408f204b2fa9c816a40ea42d403e7c1dac07ec078b03e1e056c1db00fe407d103c603e2a056d033d10cc086a03b003cb80800840a4338a19d119dc86720675033bc1b2e06d006bd066e80f4085ca514a05570801c322e811e40966064b01540ed485a81daf40c1454781d981f4c0faf2061216a03e8502387cf502c48166bea7205a902e10b500f9f076b01fb2056c1db00fe407d1815b07e942d407eea0571016c7ed433687d740fda42d40fe6866d062c0813e40a6427b100950b503d6e0802be8a204c9010d1eb484210c58bedd8338a55700ce413a746cb90260645c16a079b41729172e50fa1f360fcf43b4033687d4e0fc742d40fc682ba40088200224f90b948c97602da15200a9207da42b62336876ce8d4e435421aa5162e0b1a0c62019c819d4067607cda1a181a3e0d2a06cf01a881a140d9b0934032291916892f44972312c11dc065442522198814ae0cc604b3894d5096c0c36493f057d013b4094f4e4581ea9114cfb767d74405720040fa9c7e7c15d07d4e1e820800893e42e52102408e204720775ad9f46cf88d064685a94c80ce40cef035d01b388ec4178061b42c69d8fc10018024102a162e37b77d8118c808030a8b0806ae114237437580e3407d142e10f4e10b42c032463d02318247417085406faee0b5cd8a217fc2b7a08f0166c20110172919168c4e062582ea94ccc596a1fb4c01c1eb518b00f4106ba46bba19c819d40d0606879658866d18b085d5246d8358c229846dc2e590c988c2e05f3900018b142dcc76b50035801885741fecbbb38a1f0baa9fff900203ccc17084b128564769b0b1a766b046e437221b581bbc0714072f0d9c4587c333830b4ff91dd9c9224836c2d1d0b148cce02fb0616846f2237d117e4b7e136e094f452f09df8200a1c797fdc86d6021510ad838f21c810dac0db606ef01b9808dc88a604a7a2978ae6411e00aa0092f46832341d0ce40ce706b381ad9c33c1e810ce0ff420984126843432343d0ce40cea06b5835bc0d68feca0802bfc243c801030081c087e437021b850dac06d906ef039781c7e3eab0f1904005fd6a130824d086864687a19c819d40d6b06b7819d00d683fb20205210841e7efe8e192e8fff023c01540163e6d4a08008f3f1f9cafe087f2c8d064339019c408148421079b210050b543ebb5dd8892240e40841046db011440dcc046e4463106b85cb224bd125c88f20483872cc6e260f2a479b231e80b543cc1436c838b80e340e5a18b121640509e8bea0c950400449f21729192e8402023c015403652892f4b3e034191a0e86844685219c819ce0cea033b033d80d0c0d1f0695035281ace06ba06cf019e00cf40d27069f01ad80d7006c9035101b180d52056c5fa3813687e920baa5fa781291089c052a020c229e9178c099a0291232e82ccc24f9127e08bb1328a2dac0c5216660b948bde3179093e42e52325d1ffe055e458f8fc6117bc0b2f42cb222ed186c8659049f8b72820023c9d7dec0f265f842100808f005500d94a24bd162e0d064683a1a111a1486720673833a80cec0cf6068f834a81a940d6706cf0349c0d6c06b8036481b180d52045e02b6224f90b948c9742af22c7c172e0bde02f902cbd0b2c8c36432c894b10c58895b026610219f8321145f7ac10010802beef0200a24bd125c88f20483872cc6e260f2a479b2296818f405aa1dd8beea8453bee78463811b90dcc8db603900faec79b434190ce40671020521084c6441041798288566e3108c7023721b910dcc86d606db037781cbc07201f558f3683262231c08dc86e446e5a1b990dac06d906db037780e180714072f039981c6e07201241a16c10b8405bc05bb8253d195e8a5e08fd84754ae6439794d6006d64d170b17055d0ada846fa237908c295ea0b5441ba0800893e429e066e91b3c86d04369219c819d40cef0683019d00d12092f5f46092e8326216a9288c1041205a1b820800893e5f4b0322d1b2e86ce4b36219c819de04780477019c40d0c0d0b02052129124d069020800893e4625831384ccc13a74aae0596924ca153c423c023b8a54c19311b568dae436c2eec50dac0daf036c838d81c5406f0039802dcdf36c325d7ccc3be60645a93500c4c065452df21b410da486720675033bc1a0c06740344b82882d8217086dea8b770657a30ac31603d6a1b2e86ce524f219c819de04c003388342d34b41e690f3085ac6cbb3b640f31093e4313028fc181e0cbb42db32789f29064c85bb107292dfae89914a049dc4c868626051f8322d1b2e86cc46cd219c819ce0cea034326548c8e8eef82c702c6c7dbcf8e1207a86d912b201b600dd00dda03873e2a85b53e208c8d07999f19040f50f2886d9036c3e29854581e517c2c8dd746ed21b580db20dde706d3dfa7bd10a2f1b97240351cbc8732436b01b701bae06f2773f0c4b0290974e9b5f812c5a1ac23ec08f8334a436b038581c34d0fe145e049e449da23ec08f8334a436b01b901c2c0e1a038f0f8150db206d81228ad0fd1516f6e60de007301dcfa4035ea741bc9491286dc0399100d9dd8bb64853d21970d8f41510201a995c449da9f3472f419310de005b220d505ca464ba365d1b348672067501ae81b3c06c61bb88c3a8200a19315d128b8a02e2032bd16f4094f46ef21b581b8c06e414c18237911be85860455a20ec56fc1931127698f046eba2e180dac0caf46ef368d8200a2e590ae2b6460ae1315c4200a2e5945808bea02fa02aac62dc2d1a114e09ee046fa4671129457c215be8aaa02ee217d1e9c410051276919b42288104110bc057e15bf0401449da466d122c62c614543d4c093403a797b461e6a21ae11be0869847b5e814237910b610420b4c3d9e0645a312c189cce1e1b2e8d9a5ec9a19c819d404780477019c40cfc221c08f688d686cba59b10ce4067123db3d73079f81e700f3c3bb11e60af2f90db2070e071701c681c963bb342c9016401e6c840145cb230b87aea041042b102b7d168c8aaa02fa0bfe855582af856fc3cfc1e4e879c03cf0eec47982bd56436c82a180a88053e028b028bc093006de03870391878440f2a43ca2eecd080286281e98030e97a5e0c1b079329171dcf41e79e93424f90b9484a45b4da223c5d1885e1154d05c9425e1d1282e52325d0d0c8d0e4687a1a250ce40ce70675033bc0d800d8a06cb8361c1aee06d2061d230ed787e2a127a6b05c2681b06ba06cf2a129b9c018291754865902f706449dcd3bab864ba30e91876860806070d00567ea0ccb0a4db6939e9204035b58cd01879b42738796a0f3b03d02f288794c19191e81210c01ce6f4560db20e3f039804035241c2e590c98bd051e87a2ed81956f3ea08028b965e8321528152c07c103ea01f5879661f3a0f3cf3ea0802881f03b93cfa849f2235920cc08af02522f02c20c826bf2de7043003b083cfc0f38078403cca10010802bcc0084981e5877623cc1436c81ba01bb4070e079323bbd79968a8602a2015000a2c0a2f1e6d011a90824040a42108104147648bc208008401449f21164115e04a4420522dcc491204a8020882418129e84104487849c8200a24ed798c0410448b0f36855588b007984315c1e6d0a8b47370730795b0bf203cb0ef117762100d472f21cc10dac06d9070d03919dc6cf1751e76f2b215be8e1a438721b580db20e5e0806bb6e83d02f28832320cda1e510f28119f491be433901ae935fc343d78a4434e0800893e5e47011a908b208af02522f1090a4008261e4906cdc6e2285b46b3d26bf435d219c80d14f17a0800893e44670112008943c4242522211c0a543c6e464ba2fcc17ec26bf4e05235d91aee86720673833a80d400da6069581b40203409db44eb21951185e09ba053d23219e2fc6cdc48f6b71144dd013781b148d8b43390339c1a54257646d38276d213e8c4a02da0cbb82da095e9e28a3fe919b41b2e46c52363d0ce40cef0343033fc3232ef7623fc9afe789a20bf4d538ef588df4261832329ab74687a33a81aeeef5a0b94909f427482efd28c4f0fc61dc100108149d6710df3c31192f0dab436c21b580db2071e0378106d838a238a90dac0daf038f0397d241cf06de184f06cc124325d19f49a85433901821253c2e591c8c0e5a18e9ad8440c781b66192d098b1ddf05bc53fd0df7437e21b581b5e071e06ef8397db8f4172918748c3b43071b4f836821b4919d40cef033a01a25e07c235d11ac8400449f21128089088620800893e46bba35e919d40cef0687833b80948906408150400449f2325d0d748d77435e219c819d406760679833e81a0c0d3603500343c0da0069a046ba23590ca8a68a053d228f80a3c04a4444f212d906cc1ae91aee8d7a4339033a819de0d060687833b9c144235d11ac844a0224221c9de22edc4777c6aa83cc43cb9de9c10017778102a4d7e1e82172c864c462f818b8d2ec1bc1b1ec1c39b1bc88486c6e86d90378038fc0b928b8605c3b70a9b1a8edb9776206d903873b8d83262337819b632be0800892f44972e099109424990d0d06d90370bb79948f864a85b9879a8bd90494836c25b210db206f0039836719dd20b96864ba36290d8c86720675036781b34d0ee157c05c2056f216811554db46145edb1608208aab118f022a8210436291b1686c646c7219c819ce0cea033b01a181a6e0d9a06a30c6ec32241005172c857142b822aa8155636640bb906d84b6421b64171406f01b45bb499b1f21b612d9086d902e202e29da44124408028440440b087f8343293110ce492ee14540b4e2c9b363e436c21b640de00e3f0398371e83ed217f1db44db61a6fcdcb9ba9428a80bf8d5b612b616e26c361006192e8a7a4b9e11b5849f21a191a1c86720673833e81a0c0cf7046b2ecc8497416d865dc1824112e2bda181e0b6a15e706721aff0abe02e1017250e3c86d6038801c5149b4686432641bc1b854db6c8a2c262c3bbcd95a0800893e446b2235d089208964431093e4833043a846bc88486c3a3637436c81bc1c1b415981e5c0f0776571a8511af04b6117d093e4366259b119ce0957069f0522993a23cddd8fc55346c54dc591b5686d8436b01b640e3c06f06e1b0dd7037938469d1ba279813ce04f404f5029d814ee0a67029c047110ec007610795839cc0f2c079c079f81e780f080f2f079323c9d098c3abc42180eb350a88053e1d5ea1729192e864c5c29848917160086a03d0219c519cc86744677228b80ce40ce70675033bc4ac808c70795233cc1ab40daa06ab01b401af408de457301b910dac070c038801c5015ce26700657a19600ca8bad905d521539bf8c100517ae0c6b0307019990b7c0b7a1744a2c3d2b9885aa042f0acb83262eaf570a607a0433809590118e38f513ed21b910dac0710038a02b9c4ce026de195f39ad1ddf3aa245dd0153815b68d4e4354ae22c0ce4067603d0219c40d0c0d0a03380e9d1125c892f5c1a0e0980f34879445ad014600c62111e436cb65d82002172974e08d4e46a7a1aa5711606720673819d80f408671034301aa81abc06ba06ad81ae01a14067005d522f5c74e8892e4497ae0d0704c079a479b21e5116b4051805230e9ec0814890b0795229682274da5e127c88eb1bf5a41c515cc896f025b35708777a14645372b8f56e2d05ca456da2b6915360a9e03cd2e4750ce40d0606c50365c74ac0baa46bd233bc19dc375d0777a3cd916b605c20c6d841886e2c38b242a2356e8200224f90b948c9745ef017c01576061a464503cd908148c0f03d0217080b500ce6433a219c05d1296c80673833a86e2c0d7306d501b401dde865444972199912dec5060ec0040042e52e635086039e11cee22e5c1774060602a702b590848040043b083cac1ce6079603ce03cfc0f3c078407978e0246f100e9e491201029098c0eef420882098082408271cf58e84519b439e353730b96461daa890716e8d8a46c5a1b190ce40ce7067501a181a2e0d4a03550359c1ae406ba06bf01b501a2c0d5b035b01ae00d7c0da706cd02b990bc88f3642c00189016ac313903d0219c00a3233d619ee911b912e2722d366e10d31cf18e3c97394385e5a530a6f0ca419ba86a7219c81b3c0f2b0cdd377b87958e0246f101224074f21d841ce6079603ce03cfc0f3c0784079783bbd098c39bf1cdd2e6b53916a25c430486cdc18768d8a46c5a19c819ce0d2a0693b8c8866b033680f408b5f028cb6b182002e6a008148a9e04138e6b53916a25c486981824366e38f25c2dad89879b295900b840b560806ae8982002172908480847056b22a6c0f34ad8905ad81e810ce005191cc8236290ce406ba06bf02ea917ae3670463302f99213e36ae1e4f0c3b430488971475c10010b948c975c8c8e3d81e5638091bc40ddec15b68ada454d82a78156e391d4205219c8157604280427810980d00068a06c501b201b2e0baa5512030ed18748d7646bba1824181e0af205778b8582ce80ce706750e455638238160e6701a301a740d0f033103328199639481bf1028580f408e9e473981e580f380f3f03cf01e101e5e0f364777aa2f81e548670026301465b95424f90a2005390535812e80948895e5c97a1448144e07a0474f23c990f2c079c079f81e781e4e879a479521e510ce004c612588296922f411e909f4051111a1a3a791dde8e7303cb01e701e7e079e03c203cbc1e6c8f2a43380a2f8098cdcaa080085ca433881ae9c0c4335c0cd839080795810010b948c97432a2de201b3c86d04339033a81a9c0d77056dae06456d4153815b68d4e4339036781e5666ea0b948d4e435421aa50ce40cea033b01ae80d8c0d9b05d52528c61d41538b414231dc22427a810d6da026ef60c3b46c52362d0ce40ce7068f834a80d3806aa06bf01b281a4e0d5b035c0369c719038dd454d8e22415cce2de0b94b8d442a70e2fd213e0baa4299029585b56d02a08008ad65c5ba109015cc85801c2b21048104e057c480c0b360c044100114cc0a6b1c5f82b590848385642090209c4e3410010a9c0a9e0e052427c70ac84d4021109db820022b5967608412021238569271a2dd9270c1729192e92244433021a80ce28ce6433a233b96f1086720673833a819de09e7027a033cc1a9c0d5a06c5033dc1abe06d006bd0e1950a9c0ace05d5230780c348c0f057902bac0ca8b79242c122df845d4dded0a70dfb2080085ca464ba13d00c12377b1b77a2b591b148d8b4212015700ce40ce71c2b2a8900d0c0d17068f835281ace06ba036501b501a4e06b6041301048104e0b1f05d5240606d062ea40ca905b4058f8596856b217290ab80baa43030dfc50b00186a13ce385b430334fb864ba9c11193433874627257d8200210d93ace102a2448886a0338a19d16f9086720675015386f5e0cf306ad0355815ccdfc616b6dcbe31001b921b568dae436c21b581b5e06d90372038a80de00711023722b9c08a426706da70e3f6e1b05c20b430a9b056da35390d528672033b019c40d0c0d0a7045064c428e028e8547424b9125e8400449f211d811de52a6703c24ba0c740b860b41144a08150400449f224bd11dc1b2929530a9e05d522aec2054100511ce047403a623b590ed88776426302d680b84067012c4a43d82d0c100113d4378808590dff86ef637db456da2b69153c04260815053c0cdd236790da486720677833e81a9c0689046ba2b69112c04492205093e43030411121e8895b1135376e0b95040047ff82a783652082a047582bd90af48c0f0b710c975baea48906efeb6e506078bcdc32a4df25323286864687a19c819d40d4e06c5035dd9d8c14f033748d9e4368219c819d40cfa033a042c846b4dd3046b417290ce286744677219c819d40cef06c50365c0da00d7a06452dd885d54dee167808c0b5d2512246f2d0d4e43542b79d0ce40cea035d036780d8ca84a0b948c9745cb8de7d0ce40d4e06c50365c19168c4a02f0017880c348adb43080943c912419c424483796435421aa519d4067603630366db454100115b68ada42a899af82e5219c519cc8cee43390339c19de0d5a06af835e9bc04ba49181e0c97433a2cf355d108cea0307312e9b9936e9861daba481b14965c6ebb05ca464ba35390d50ade74339033a80d740d9e0363030ed0c0c0c0f560f0d4e435421aa50ce40cea033b01ae81b3c06c606cd832296eac85ca464ba17b818ce313a0c350400491202b6d15b4854e054f058782054da285d54d089af2c1570824415705d54d089acbc2e1814be063a0cd50c0f1b560654867d219f919fe9a854339033a819de06ba03540363d7984229c0dc808c708dd05ca464ba28a86e700baa42f701839b8d41729192e8b9702f003099198c1912183c055c160d372e0e6d36b0093d342269c12564201b06d9036c371692728245c6e2cb1fa6c3a22121b1c10368200a1cc14d6086d9043b810e4b104d9c42e4c1c400e280ae70b130654432c8644850fa1b64382410050870087608210a2e028c0f66861da30e9181c427e6c6adc260b9285c405c50db6c4a7c17080b92871e471fa1b580db20e5e072d01929192c8b964326218e818eed832172c8e46072d01929192c8c7720b705bc04a7a4419118c0afb0b13313a0c390c3b461d2303d9cec91d90c98b3c11c1d0baa430310f48677833b8912429d824d08d0f5b68233a81aee6aaa3630b67a0479092f90ff0754923d064c83870d8dc3cc412c4cae4d018806c1bf80e0209f3140d24ce452f094f863b85dc83432da890ce4060648f9064c437821bc90db206dc088f21cc9a11ccbec24f41001127c8486025b342698a80eaf85c50231831e09062048781279080285c94b6401c8108208db6020e01b9846dcc54079b4a7f011f4253e09ec342269bf0cff4ef1a33bc0c1c0d8f187504f61d3d365d436c837681cb4d9820b9486864687a19c819d40d8a06bbaa1482002235d08d48422117d0c7a62c509870929064c43982423831406449b2ea636c0db20dda038736638c7822e1c16f4253e0b948c9746452322d0bc0250e4663061a862b0b2f8309022d84edc3aed6cf8b67a429d36428495214e424b434190d088d0a4339033a80cec06ba036301aa59d8cd8b03264c79c0802b16258f701b641276849e4378023e808fc094f44878410856304109b1f0127968b824ee093c88fa54193611192d064c4378038fc0e6005c942dd02dd9b154d8f8445222121b1ba1279127686d90378038fc0b9284b1025e094f864ba32680c10240f186d056102b101771155e10420a7819ba46cf2585d359cd8e8200c38fc0b9285bc3117043a021e0410836c839181cb4d8660c988722472321b580db2071e037801cc00b9285bc05bb8447c4a7c9f346ef4d8442b84182027141771155ec54a192e8ca6065383a2c0ee018e54d3112688200a77780872087708210b965b088c74d192c857042b8a17e00bd2177236d02e5a172c864c431e031d80bb88c5b195f0eef42890f2a83f42169877dc261c23da24ba53fc1145436c81b600dd00dda072b012791276aa0c1ae5210050c98b37a5af321224485c0488025e024190b92841c071f236bc1c1635e74655032fc6784190253d8149a6732253e69c0359f48a2a1b640db006e806ed012791276b5a4466d0d7486ba6a9fc04a7a37790dac0e0e6ae535b46b970a7b04bb8d6b9129e858e058d8459c7dbcd720151ca3a5498b276718a80d0606b7c078803e603b380e7c33991a80894f82c701d500e680e97074d8ce64129ea42e048321045203427a86b5c35b053b38e9e8547266a074f429ec12ee094f46ef2459c0dac06e4122883aad16341d5a0fc48b1a02c703f3d69fe3aea6b2e1e82127c8d8a46c5a19c819ce0686068b195f866d0d5656b1c0fdb03e203c5c0fa0358b44f5357798ce0d5b969da376a6ae2094f46ef21bc10de486d6036c81b701bae0e0e036c01cc86adc0fdf03f883ee90e840ed71ab92d5d85b643abe0c98a24807ada297d211cce645474d3b54fe430780ab8161220a61006080085ca464ba15200a920f7e03e903ea80f988ad656f3a35390d5086a94339033a80cec0d9e03630366d23ac10010b948c9743b00d4cd174e05d4061f030fc0c400651032903a3c0fc08fd759f70321d1b2e86cc46cda19c819ce0676033881ad80d523535075bad3fc0fcc8a9b0597a2b5915b684240413040a84f50cd45210cd3e81e0e350444f3813d013d40536079701e610f348b4a079bb52584230211c50b445150db206d8037403768093c893b44750d4696694a7cd1d3d05ca4483210446a1086280645a365d0d98867206738359c1a360d37035b027f9099c8bc7058f98e183d123a790f50a6de4f2f31501a0c01f41a0fc90b86710241a228aac7e4cae246719004303d9c3c14e00a280a2607838d3cd1eceb4f01ee534ef43db23ddd69da40a61e5c34ec436c91458200a1b601bb4049e449dad38568308916048b8104111f63d9a6278ce3262a2d356207a995c563f21b640db00dda1228a9d9c0dc8a3a522a734d358a807f188a2a1b640db00dda070b81c381c8c0e56024f224ed68b834570200a2e59687e8411020e0107811f6083e116008cc015beb15002ee22adc0f880bba1a578471069663438691734b1466d34ac87e7a2c6c75d4ba2532780b8a686b07d007ed83f7c1e0e34a21a1aa12f05d120fc7458d8eaf92b50cbe11bbcb399036b0a70c686e04e6070701c78151c85c945270621d0b7c065819c20ceb50ce40d8a061b2ce1916363f1e0f4087d007ed83f7c1e0e3475597c23779673206d61a1b838380e3c0a8e42e4a2938310e85be032c0ce101874966d675b040042e52d0d50978097611d2ad0ad0dac0710038a02b9c0b128c1b061d2ba201b148672035d035f817548f765a2f01d08205431a813542f9a0802847e020822178166e2b7e0802b15012448253d665a04bc04bb8243c0b928410438f238f90838083e08cf01b581b5e2330056fa31fc1c4e0afe45bb82c2927441005172c8410442f3415832a218d032242898795433683d04122014b457f60802894f46ef2377d0dac0daf06e701ba8120c88160921071c68510a5e05472c7743264225d9dac23595ba611aa216469e618bc32be12ccceee0bd205e6192d0f1707ed83ee90f8807f1076bb20594e60b9687f323ee916941fa20ae08adf42f30ab683842cf810db208f706ed049e855f05a083048225da03c325d0ca8967449451a8508d50e5e58e821b58122c0dd712770c9759fa819111b2e8d9a4339033a81b3c33eb436301951199430ea192e863418ee065482e52325d187c0c3f0c8907fe47eba2d283f041729192e86ba06cf01b5017548654430701999675a31d40f7d040147072410c384410051cae872e436b01b701b5606ee207f072247232391d0dac06d9036e0375c0de00db763eb1dfc0b950d0e46738cf785cb218f00c948beb143d07600793a3cb81e568a0622342e5a0daccdfa192e86745744233a80c20c4ba0962049e46ed21b640e1033b2151d0609061da60182714ce0d93a4bcc061dc30ed15ec967d1b1705ca464ba1ae81b3c06d40a7e0baa832622de80b780caf452f87ac8645a3229189ecd1e1f74858e1d5f2bf7192f0570455f078c91d2b36e8326237790de486d6036e01c780e6405c942e2113b84b30cdf4151cb38353750a26028a0c99d20523daa0822901e5a54c5be1d3e86090ead16741eb7064c46eba41890dac0669072f1927838421b641bb4a6ea0802896608a2aa7f80db206e806ed0cd81093cb34f040b0a83048341931129e914554ff0377922ce06d90324a1b581bb4071c024f232f80b382dee08028b96432621b601bb40729072d0c5890820849e4324a2eac197ec7c20c120897301110b23655062a4cab049e4280819251cae86d606d583778485c253e18cc319118ee01e781ffe32ac453f8caec665685b1078d03f9d20228670072f21cc10e6487f8436b01b640db8326206eb81bc81eee904d024f2cbe049dc19311ffe331c45b302d9c0fe8b27d033803fc964c407bc43f72245c1276b14e0b45040145cb23ffc661a84c904cb03c6d0ce0100d43c92397d64c40daf03c32381c50dccbdc64e886700806a39790e608732436b01b640db80dd7036c01bc8093c893b58ef8cbe065f23f9a485c047c129f32621eed31e020770fff19798ca0d0ce0a03a0b94864119310cb6d0bdc0c67061d2c9d1201a8b5e05ab02d6c1cbc8e5f439823dd90fd086d606d781b64481e86e4070381b6196643ffc62de8f3a4806a2d781cbc8e5f439821b581b5e06d903720381c0db00f2a51a1a39c865880a1f5231acb01135e22471e4f04014245012204526104208028a1f5231a216811bc3a7a172c864c47ff8311c0ff4867007ff2c9881ef6b2b045ab07f283f92245c127699110a1d0b96432623ffc65128bb70623019580fec07fa59460ca5854000ffe593103ded0fe48917049da375d0dac071802e105a2872ba1cb90dac06dc06d5837780ddc049e449dac77c3f942d7816be32050fc3327a593e8ca111ffe104d1fcf328164e90ff645ab8fde85af02d5816be32051f750fff03fa22d583f741e700f08c9da0948852820573203193983ffc79d41729192eb26105d521ae91aec86720673836281b2c0c3a4663326583dd23ddd89f418e164c4c70621b81726144cc67e0b948bd702f7030e91b148d8f4339033bc0d0c0cff192a0c94d18d41e8262a01d0a6408320503d021005192e864c4633819510cb03212591bac8e412768dd7436b036ac0e2c0718072f032bd1e6cb21405c3010410b44847e0b210f36448b8f2a8326212791bae8dda436b01b641b5606f6070301c601cbc0708081e832bd643c07524757a14b8122e0b86190a0287d49d084d844ef316d8200a64641e6c8f2a448b8c8500a5c04104547225998d9c2e180ac42d1e0c9887ba47dd2245c12768dd746ed21b580db20e5e071f832bd170c17260accc4fa62a03f6e0c8231f818ff31f3836c81b61228cc70517ae31e718f7024ed63be3cda0de086d918f8b162824f2c77c49dc127963dc8bd76383047e047d863285cb2375d0ddc86d6036e01c880e5cc57e172c8dab46dba1b580db80e570723b15f824431c28200a24598e2419845bdc17291b3c86d04339033a81b140d7712110c3a8635b1c1872d0c58917f6192a08028e5e439821cc90dac06d9036e0375c0db006f2024f224ed08208489047b894f82e52325d1754b1a3435d23319250c24f9147e102b4315028280a5004fe447984a485cb212791bae86d6039103978634c85dc480681158155e046a44472b5686ef0622c870c116058341729175486364b510d7686353180822c022bc613436ad0db086d6036c8375c0de0049e449da23e80912253e089215ea0b948c974288014640a2c0a2f18bf82ea90d748d7643390339c1b140d96061d233180c6c8f3762df05ca42f7030e91b1486c64339033a81b3c0d9a03d02325d18d40c670645a3ddc2bf43d9a6280325e122c10420c9886f0037a01c200e600caf452f82e18216e0a8e44b3094f85cb239181cb405dc432522f2c324c2e59157c05c2056fa15c10b9285e6038f217710dac1c8a0ac010421dae85c26299085e08210718436b0dd7927b8170831e089160244891c44a7c1709744c21ac130e24aa4db6258e49070fff49f3312f464d313d83cb313c969105ca873903cbd896c303c32a4bb880bc8ad89528721908189405390533029ac58f8199a597cb3220da01952080085ca464bac2510c000601030103018180e078e07fb81730173c064e064f83fe9186e8cda06c52362d0d8c8d8f43390339c19d40cef0338833d80d0c068e0695034bc0d380d4a03650349c1ab606c903540366819fe30dd427d014504afe859218742c3b015b68ada586f02ae80eb4840a47efa20ac105e0a9e02d4013841f94a6db16d909b482b9a3bfe244810b2077fab6cc3ad4c38d2164309c03ad2af8c7af42b6d61bc075a52c7096247efcc354200410011edc89ef185b82b6d15b4b0bf1869264644834882b11af040043ad2c321619430cb4213010a0276426b8adac2898149ec3021ebca6a7429209bb9149c0a5a07bd2289821f8157a08008aba02052154018b40c874645a289831c41001244810b2077fa1d696142b0a445670109008148fdf42090209c16ac04e1057b01e991f9488a723370400456b210515facc2701ebca6a7446389b7446f41001612a0ad6420a010290844084709d92d11080105ca464bab9f80f408cda1781abd1560dc8d9e4368219c819d40d4e06c50365c0ce80d77061d2489060f40baa565f21780144c0c8746632c1e820021729172e306905ef017b815ac8c8a420a02898081484215e0905ca57cc22e5c5f46305960cd0514182b2557085941729192eb05b42f7018380ca886590643a365d0ce4067160b52e8808590e9e82330c1580f08c0b60800893e42e52325d0a282d2a525da55705b12a4ba064d019640c10067212078322d0d0c0d2f034e030e90d988d9b45ef02f7c0bdc0ce7033b0346c1a6e06a9056b21050081484ce0423091314a6e84f84479828590a501292080085ca464bac0445fbe8c6a05130b4a94976955c06452b6251934067206cda903c1a5e069c033b030e913de06a905ef02f7c0a148ad644230105020541001192e90d7060f8b79c18748d8a46c5a1b190ce40ce706750347c1a540d7206bf01b500d8206c906cd0bfb50c1006544633829580cccaff3056b22f9908289476127c85ca47ff817c84aec89720b8105ca464ba13685fc88659062d21829495485f25d0d05ca4643a322d0be20a6613af0c9757eb218380ca8865803040bd2c0f3c26a71e4f2de71744030e924480d8a46c5a1b190ce40ce706750359c1afc06a4035b01b241b342fc403cf2fb7820021729192e8ace0212017c008148b1f0643a20980cb20c5a42da059682002325d15ac841402052211c17cc8c67032a22c7c181e06590304032dc154e8eef57a582cb9486a08ea32b9040042ae030785bce0c3a456b236290828067215faa1aa8858410010b94af8216f38ba2018748d8a46c5a19c819ce0d67035d01ad8175485e102f002b5908480b1f020522098165e1e6a080085ca464ba1e695ed68a9f0605817800ca8ac1a066302b59190e842406cba1b310ce40ce7033881ad80814882602da0599820021729192e8baa435d235d91af486720673833bc1a9c0d6b06cb8352c19dc122417a8a2b380848040a44130bd5058fe1952192e8659065b8599820022b590828040a42108bc21783c1ec51ef68f4e47b7a2968148c9bba5c582f371797879a82e52325d17bc05ee030702b690ca886a9432c819d81b36321e1b3c86d04339033a81a9c0d8a06bb8ac7861d41729192eaf23056d235390d52ade74339019d80d740d9b17698baa8200217295e368abb05ef0b79c5d101ac815b7040042e522ea90d748d7a4339033bc1a9c0d8a06cb833b815b68c3a42a80102908422f081333228a9783cb86464bc9999144c051403c2191582e52ba4818768d8a46c5a1b190ce40ce7067501a181a2e06aa06b3835c80d740d7e06cf01b501ab606b6035c01af81b4e06a806cd0bb8c15b6aee5173caba088d5c6464560a906a0f34840042e52325d5d7e0ad6454d81540153e0572020522ea90844084604238bb3d0c1c05ee032a2312c643c24f9192e8fff05f32afd418ce0654538222dfc189605390533029ac197684ba05b584a48200224f90b948c9747ff82b380848040a420902098104e2ea505d522f780ab805f0057302c7c19148af602cb294d814cc0b72432a224fc879c31382f2424f94a3089c644db229b80a64052003088129158e80666458f857e132b4845c0637a12e9141c95da0ce286744339033a81b14209e1877093e44ad825582ccc96382e4c19c55c2019d2181e0a9b056b2b0ed6f3c100131aa9680455d9ac882c90ac905bbc2e3016f4a1001127c85ca464ba3ffc19b40c3b4c6aa5a011b148d8b4363219c819ce0cea0338833d80d040686068b8347c1a540d72035d01b280d020d16069381ae00d920d9a172082ea9178e05e202a7015442ca48c874205214e414cc0a6b051501450144c084f02140109808f42ba7031c22db84aec0cc704db2ba9820021729157605f00205232294aee082b0417020bc0a720a660535828a8144c09c6026d2c7397060b7a519b42e2642e52302c0bc205e0056dab0696f3c1729192e8baa435d235dd0ce40cea06c501b201b2e06d0061d2b859193424bb45132c29864ba19514ccc8cc6028a03168643c19c819d40d8a03682de182e52325d172e2df9430c018380bdc0bde056d235390d528672033b036781b360654432c8303c190eaf8a0b948c9756f382b690be02de9466d030e91b1686c64673833a80d920d9a0643a95dd60741e485bc03aea1a9c86a84339033a81b3c06c60cdd0c3a87f3296392c4cb2d45b12079207fd83ff81d74add24cdd21b4119d406745b6b041208152dc116dda17295b968b9716dca59d15fdc172916e60fcf43030182417548d7a4677833b82448a6e60b94865816dd0b6ed18161b435b172db818772d8a061d236290ce40671091203c1916b610364cae21b6411f406d806ed0938546ec10015b468ace02120157008148ae602090af6820022b590828040a442301088108e0be646372b64413b61da04507a26d84e0484e244fb815e065dc24f90a500a4f0252226d80898138a0c10a6e6183e9e6a080085ca464ba33685a528b970aae0b4a9193424ba125da19c80d0c0d1f0695034fc0d540d5e06b90b59517bc05ee064521b311b348d9b4673833a80cec06a4036301aa418768ad6460781050553c1001127c85ca464ba30e91b1686c646c72339c19d40676033d0346c1a4e06a406ad81aa01b340d4606452322d0be005f10635019640c4c065a056b21050154e840a44cf010885a6cad3f480c29c0908985cd6127c84da0276014b1127e0973044d0161015cc2bde127c8fff053d2276c4e042d2c057ba2b990b08896b0b83093e4254889a8a4c270582e52325d597c2cc8464d092dc5a3e0baa53330928435d410010b94965216882178019168d9746cdaa99c0ce4067606a501aa415ac84240abd040042e52325d1876942606c52362d0d8c8d8e43390339c19d40676067b01a381a3e0d2a06a501aa81abc06ba0693834f81ab606b80354036681a8c26b7056b232291916842406630331c0c680bc6020521579135c0412166aab3600af805720583ab3754954968d0b422148026d424f9136c08ba528c024fc291424f91ffe04ae0b71093e47ff829e9301004da087c8b328160e857242be212a82dc424f912d422ea0b948c97432a292ed0ce406ba128702ea9191691b320b105ca46cf21b410ce40cea06c50365c1aee12e818770539029d0299814d62b1f160621450144c040042e52b18c18768d8a46c5a1b190ce40ce70675033d80d040686068b8347c1a540d4a0355035c80d7406d4068b0349c1ab606b8035f01b240d500d9a1601210080824041404130209c138c0ad6426d0b1cc175485e44625019084a1cac7c0333218402af440d922f224ee127c8fff163a0129112bc8b6e457b22bfc57342df82af424f90b948c9747ff82e5c0ab805f00b0982438190e845e062d219681934095e05bfaba8820021729192eac4e420a0178457c28d4e46a7a1aa10ce40ce7067501ae81b3c06a4036302ea9154e8c3a4607ab06864bab0350c0c0c0f161aab0ec18748d8a46c5a1b190ce40ce70675036780d920d9a032a2316818ce321e0b948c9745ef0183815ac9a7a0ca905ca464baa89017548654435d219c81b1406c806cb830e918b4b04a0b948c97560f02ea91aec8d774673833a81b2c06d0031c2c1182e52302c0bc016a6190f0c9746a721aa50ce4067606cf0366c0ca88cc6190f1259190f06d606ef18d6832c8c5a85b9879983c903fec1ffc0eba478322d6c4ad4270e03df214443dc4af840f240ffb07ff03ae91e0c8b5b57f52be30f652bed55f121825495c30780c20ac9608008c3a46c5219c80ce20d5e0205210885834100108028c3b46c5219c80ce2040a42108657131b641420b749a9e16e63f3e0800893e42e52325d1ffe051405130ace50ce4067103430345c1a3e0d2a0355035781ae406ba06bf01b281b3c040a421081090108c0422042382b5915342b91061d2276c1b1686c644db0339c19d40681068d81a900d700da706cd011e8572a099b15d2a2e5c0a9c05e102f10321d574e065445b70331c2b7e04ba09490c97464d0638849f21729192e8fff05d522a9d17cc8642063381951181e0cbb42db02ba809488b0621592b920553a26792534ae402e54ae38777c1784178e9282127c85ca464ba2d6c56888bd705cb8307c0bdc060e060f026d80ca88ae6129981960094884a815bb21964181e0c874553a5998366430ed1b1686c64673833a81a360d2703520356c1b34099e0553a321d438805b6031202bdd111c079e15b0a445c3ae4ad7911fc2b570f51049e46eba1b581bbc094f43c20a8595ab49a9c3a8c1005172c849e46eba1bb11bb486d606d781b641b56072206dd8382c0e10041042ee22a39239c10820b948c9745d5217840bc40c3b4363233a81b340c8746630638820021729192e8cf206a3836280d900d97021b230ed18748424056b21784154e8c0f062d0321d198c05ee1512065488e18a97c56362afa4777a28a83d04172915b69aea15b5093e466d014e80a7819ba4783236790da086d25386221ac0ce40cea06778a9e019f40d06033a01a242dea440a1754860e0ca9040042e522b6d15b4904f041582ea911ae8bde067fa5a3861d4ab401e0caa70421a0abc90ce406860c8caaee86a7036284976104f4e0b05ca464ba1ae855bc0adb435421aa519d4067603630366c18748c8a4645a33180bdc943a080085ca4b29020ac175488d7433f233fd19d40cef03540363c15b48bde18750400449f21729192e898704358a9e048340c3b461d2aa8c556086720338834fc0d740d9e0d7ea1029127e2ab342f08587817548ada430701aa10ca8852c48b3040048e4221288f541001127c8cfa068303538551a88d6446ba24bd15b484b802130255885ac172955300adb456d2178417bc161e1540278080ce40d47154f0d4e435421aa50ce40cea033b019c435fa867e06850833446bc24f919e60cfa068301a801a9c08d74497a29e915b689be04ab02bc844f410010b948671035d010291754890b02f091ea8b2b82b6d1a9c86a84339033a835fa867e20c905ca464ba908448340c8b461da30e90cb205e04ccd0d9746cd219c819d406ba06cf01b18542430ea172c8b5b05bb0a921176e07b1552a0253d14bc2a19424487f28200a37790de086d6036c8375c0db0093b424f211f8082089160fe507841521aa7f10db20e3f322d040143262253d3a240dde46efa1bc90dac0daf036e0375c0e3c06fc0399024ed093c85c9423f016e80820aa1d4217010b054500caf452f819a122e42e590c988604060504f082e5236790da086720675036281aee455e08028f0b0208224587adc24ed1bb486d94903242a452f0f5f85d52183861d41729192e8610060f0195120b02eaa53f8094f46ef21bc90dac06dc038f01cc854041726336a1c7a51de19320a321e82172ca9f60c990e5754fa11538200a1b601bb4093b424f2243c828418840c4419261cb4872e436c81b701c7e06ee02e4a12f049dc1005172c864c48a2a1b640dd00dda06f781ca41cb423c0049da1279121e04bc0244025d8120c85c9420f01c791c7c86d606d781be01bee0e5e06fb032bd139484dc54e4819250c948bcb0c65064c431c8333809b213ca4f3019520c8019260df48df6436b036bc1bbc06ec07078253d46f024ee0962127a52568544029f0150053648ffb428c878083262a5dc0f240f0647a7a3ed81ffc051605178a5f4531c894a02290237d0dc88dca437321b581b5e0db6037c01c400e2807220395039781bec07200ce1a2d582be00ae705c702de852cc91a318ff2989449b0643c4fb495f92b991036436c81b600dd00dda14988100511bca27f0208224180858127216b61036436c81b6016ec24e14fb50a2e028c81e080ef08ef607770a57d08a408df437221b990dac0db6072f01c800c989d1533870b964326232bd0b8824e84613830ac873ca4d516b405aa06470a564321e9f6a0dc88dca436b036bc0dd20dde06f301be00e200714072f037d81c74094f4463010050c98a93c0657a2e2c12fca4e8448fa2ded10bc08a70587a30ac15f441ce080295cc448fa12f010bc0b7705738b0f881b21b640db027da437221b990dac0db606ef01c8125942e590c98a91e1484218840c44078247ff219c016be10364324a1b6472d42e590bb205da07fda1e010ce00b5f081b21b640db00dda049da127948a284b1037221b990dac0db606ef01c804620253e0c98a89d14578a3ad1dec8fb647cfa19c0517c103d536d865710db208fa06ed0396849c2093b446f225d8129e8dde436b01c780b9285ba02ce032bd199e192651b886700806a3c191fb48e5e439822d6c0dac06d90cae21b901bae06d81228893b946803c191e9e8fda45ad840f532b886d9025881b601bb427674fad28be081ea1b640db00dda146201de11e96995c449da23e849c291465184a7671ddf28bc42588657016ec3bea16b40b5f1df528b0077d22d6849c219a8127182379151c897a04a7a89f10b74621e16be9f5a172c8bae02ec01e491e2c8eee433802d6c207a995c436c823e81bb424e10cc2824ed11bc8976129f040145cb216484f7a2888420601038175c05d803c923bb90ce00b5f081ea65710db204b1037402419474a19933b75284d078321de11dec0670140d28808565030a82c44100550e60a8e470721c250dac0db606d5837780dcc094f446f289fc8094a1b84fee08de446fa229d3fec10050c988c2e06550a1514922097704bd012f811bc86e4436b036ac1b7e06f8038801c500e5004dc05bb8198015ce23ea02082162523e4185a44b0094f46ef21b580dc89f6a0b540c7a168d0b96541e21758175e0fb6433802d7c207a99a80cae21b64151c8dda049da25dc09621985129f282b07a7a19c016be103d4cd4065710db20a8e436c037681276a45144bb81b910dac0dde3a170401540da40351cbc8730439921b580db206dc037201b600de408de446fa89fc08a4404e50128452046fa1b911b9486d606d781be01cbc0df6072782de9406c2d7c16ac3f9a0c98a7fa0657a1371145410054fac8b5f13f709fdc11bc88df513f8229c4ffa0a8e53888e0e84bd0253d4af8377a0c98a6b0089626ee832621b910dcc86d606db037781cbc07091263894f85cb21931185c0caa13eb8643c4fb486e4436b037780e20071403940253d15ce249105c5023180b12a497161f0401446f289fcb10c15d13e5c40f532b8a3a5036c8253d44b00dda06ef224ed0dac06e448a3064c47e7a451c11bea564037221b990dac0db606ef01c24129e8a8e429811d682a1029ec4f220792077583e580ffc07f807fd03a580f220f0647a7a3ed814960a4a08f7019314f3208df437221b581bbc0e5e04a7a32bd12ce0b8b13cd89e700f6488c611ef23e684e726a784f389a9c3d94229d38c4303c61dc40f532b89137036c889fc0dd0241a4ec685aa081ea9b6c49ca06d90374037681c5c071a13be09e0c1dec05904eeb04014cae29d9d0960081a03d2229184834100508180f0a477722928148c090632b90401432629d9c0ef08a4b0525032bd226e063a05c30237944fe05a2421604108cae224ed0960274d48a3040153a5a2d7c207a99a8136d865710db204b00374037581bb40e5a049da9d3411bc88df44bb010b0083804904cb7090683262198489bc1de11dec0eee0525829280c98a74044e709ac04dc026fd195f040145cb219314e32077c44538237d0dc88dca46e5a1b581b5e06d906d5837780df007140391039781ccc0df6072d0253d09b80caf45c585771118c11fb02ee2472c182c041044e522178179c05ea02c523338324415d016f6871c471d21b581b5e0dde06e51015836b036ac1bbc404e11fc0b5b32b90d9e4368219c819d40d4e033a0489056d4999861d43368481e30ee0800893e44e321381088426da118e26a742e2023794dd085c94372229280b5c06d60ae621c300e280e6608fd91d5924882a39364e87094230036d92c5466a50dc886d6037c037dc136e08c7061584f1838f240b5348c92550dc890494ce90e5e439921b580db806e4038f01bc8819c3bdd0b583bea0c98903d4cd409af40db20caf436c0297c4d220a8e42e4a25981716113704a7a92541bbc8526436b0e0a935a85ca93590fba933a216e81bbc8f4b436b01b91271c172949a88bf605f98baa928e0ebb9275016b03f4439790e608732436b01b640db806e4036c01bc922b41005172c864c4463823790dc886e6436b036d81bee0710038a039781ccc07090806a68684db04e28200259b1125ca49e447799b3838f21c810dac0db606ef01b9922b44b843d0c24f90a640529052ba6468657a9a0d152e99c20c988caf42e20297c18562670527422a3909e491fb13370956515ce850c04b315dc832622de80cc22491129f05c4061585898200a2e59099204ca0785a231c11bca3eb09e105ca464ba996c0ca88d9e4368219c819d40d9706bb8908864541729192e860e066302ea94aea322a16d432ee1a5e0d370351264b864ba34a81b3c06544308829584ed424f924d00a7a4527814a809f004a4423b04fe82e52325d31c0a62945cb8313c4b3c92920645a184824d00d9746cd219c819d40d9e035101b180ca88c36452b05a1c14f492f2451f01170b4243ffc2ce825f70645a32294b7c86280339033c80d1406a00358835bc0d800d8a061d230d94c2c17024bc5040042e52325d1ffe0b16030522db80a3c25fb032a2367d0da086d24673833a819de0d5f06bb81a241754926802f805cf149ea2500423b02118495c295818ce0a7a49491268864ba365d0d988d9a52dda19c819ce0cea0343036780d8206a20363049a00ca88c3a461b22958162c0a7a428f060a820021729192e98e052e6819511b3e86d04368a339c19d40676067b834ac1aee069105d5213680be215af421115b5852b0935118ce063406bb235dd25240ce70675049a01a5606901284904a82e4a16e88a54325d0d740d9e49f1093e42e52325d1ffe0d9746cd219c819d40cf6068f834a80d740d9e036a01ac80d8c0baa432a230e9186c8a56063382c790c120666426d059c131de097211770c9747ff8313c19168d9746cd219c819d40d9e035901b180ca89056430882c790c0c30da0e40a58746db011840dcc237a0b8405a80b93071e439021b581b6c06e6046f2237d118c65121ff485144ae91925192f06d6038e0b7b8200a1144114c65160a28322a340c325e23481aea0b948c974300818081ff487ea47df233680bf806282bbd04014cae240f50db2103b420e193c872f21cc10e6486d6036c81b700dc806d803790237948684052118e064c52a3223790b8406e4437321b581b6c0714072f039980e40058a4806832bd0b928b3b052f866a83262231c11bc86e4436b01ca81cbc0e66063f84034195e8a5f48bb093e464ba28dc27c418984ff4312c597c24f9096852f61ffe42b20b948d0b4939233bc0bdc06ce19150fff05770b7282e52325d1a0c86844685a19c819d40cef035d01b180d9c24f4191518bd4957084708150400449f211c408e424ae181c13861a0c8d0b4339033bc4a1c86ce499f05c945c39c978d32865482e52325d0d740d9e49ab063449bb040042e522ea91aec8ce7068f026ad135c88472ee30400449f2102910dc8886022202c5c583415702e04935032a4172521b8377a49c01002198c0c6709738c3682e52325d0cb20c4a12110c368795228ac3ca416a00b521f720c988e5e0733248a912822e1cb64440d92ba092560b7444de11d6095e4209092f82e52325d1a1e86894675033bc1aee06d208ff8baa82e52322d19148c4f06338baa831a0c8a832621c200e602482151d06fe0382027c850dc32bd0a602a3a22a6383a192e86864344a19c819de0d8a06cb81b48283a30ea4900325e192e865c065b164f864ba199019960c8a48d98c3a883905c98326290947074459c129e8a5e08ae239f92528401864ba34a81b3c91261b3c19520c12928211bc88df423018b186cf259b461d430ed300c1382127c8d974b36219c808ec745e0ce40cfa11ad0bee0c2d046131630401446f289fc08c0104214bc0462054728e3c46f429e9191486640a59066a195f0dde437921b580db8071e0399065bc3264292c657c232cc9fc36281b2e0c3b432c8c8b86c50c3b829524478398192786d5a1b581c1c0966151d0c3b4645a3229198c49660802864c45ab08940082088f7024f2375d20c48b7a036b02e18d10c372c0de066ba080286d806ed0104111f624de148c2a3a0b8819aa0802842e021604f28675019700d4429ea080288de446fa118008c46506080288de446fa10b0083810420a280626051f89fb832a21844864c325d08b204c104eb234a91a5686720673833cc19f40d8a06cf811a918769056032a21820181e227a16ac3cda080288de446fa1184113e104208ac11aa0802893b424f2243c811c193112ee0530049da375d0dac0e5e02dd0caf82f70baa82002365d1b348d9b4339033a80cec8fda08008d8a43632363d0ce40cea0677819c40d0c06a8067fa3f2864ba36290d8c86720675036781b3411b20ca90fba4757a16381ed6851407ed81fa1080086280645a365d1b348d9b4339033a80cec07c4033881a180cfc06a90205242c832320ada421308d686cba47e06cd44460372489fd08a00dca485789cb8200a23790dc886d606d5837980820890f12fd0401479708e68473623be42a00292c228a9137036c889fc1bb4070e0723012791276841e020e020f8097805c9438f238f90dac0daf037c037d809b809ca519822818866018c888f48bf847642321118781370452c23b445c38122420c412721d5e91c31f7523210200a8c3c09b82296118c88c4d0dac0722118f01391138e883b46611145436c83768127684bc04bb81725151c8721436e070a82a1232c82d202d7c16bc0b5b05ab08e41201a8e5e436b01b91198c8dd91c6c1c251b6c1b9a46ee0eaf513fa1b911b948dcb437321b581b5e06d906db01be01bec0dda038481370452c2379429f024d8ae6424dd12ee2a3a08cc8a56127c8a3b02a0029ec148c0a4b11ac21198238611e34c8e23da919b4051403140322d1b2e86cc46cd219c819ce0cea0343034bc1a6e06a202522646411e6134014f5064c51a083abd44fe86e446e521b581b5e06f8038a01c881cbc0e6606fb038e809b80caf45c588d0116f684992bb907a0428a079482280eaf919d824dd1bb486d906e5a33185cb225d8452aa27f46e5236bc1c740b7b48e5847ec2ee489fd14ac2e590ae2a2c005e505dc82a2040351cbc8731436b036d81bae06fa06f98127909b88a5a1bec8daf071f19168200a2e5909a0083f116005dc8387238790db20db6071f8376d188c375c0e3c049c425e05c98200a19310df08df3436b036d81bae071e03988172509780b8b024e232bd083c041c033004e68326289fd08a006e446e521b581b5e06f8072f037d809b8100d04e5a198089bc3cb81e7e04014326289c445a2094f46ef2377d0de286f2436b036bc1b6c06dc06eb81be80e3c06ea06f981cc80b9284dc114b0127109208b860657a198009c8883a1397040145cb2115011ee22a2115ba1b580df00722026e0271d139684d0041f81771457a228145cb22b7d17d415c6185c0e1b46d78393c0b780b7a0c190c2e06eb81c781c9c049c42e4a16f016f422aa026e0271d139684d00c19064c46f9237cd1b5e0db6037501cc4332812420c9886fa46fb21b581b5e06e9072f01bb01c7c049c42e4a7258248489f8200c2d79140c5570910c39790e6486d6036e0375c0de4094f447b8172024f42e590c988c2e0655012c80b7809c744e5a17a030641e6123863a7a08a0237e0838041e138f064c46ef2377d0dac0daf070701c780e0c0a8e42e4a19a4298c10050c988c2e112c0104108a008df4372237290dac0daf037c0896d1bec0e4f026e032a8138e89cb4268057c0306427b8793419311bbc0e5e44930dab436c21b580db206e403780237d08a4253e0c9886d84b6421b64170c06f003980649c4a7c17f08e0c47b823821e6213dc3a7a127c8c97428d03e5919b429ea0c821bee0ee5227a8443e1dba0200a19311dde8b5f0e898104136c88dd7483121b581bbc0e5e04a7a2de8195e8b861e6d0dd746ed21bb90dac06d9036e01c881cbc0e3f03971b6c82488261c1e7c885e0800893e433881a183530102a1e548512079581d801ce488221c34870e470f21b580db20db60391039781c7e0e5b36d90f071061a14c814d40a4f0294814a04354a1bf079721fd82c707cc8200a24f91e6e0784100403cec421221ea420881120082088d7436c233e90db20672037801a182c1e253e127c85ca464ba870d1216211e45cb887550ce40686069781a701b3c04a444f7819510894050a43040235d17b46a16127c8c97467d034681a4c08d744cf01128094886884344a19d819de06910369026d80ca8860809c104004205242d5379a19c608008401464ba21ac10ce043103c203cdc1e5c0f3b03cc2102941aa90b542d7077583bbc0674436b012a04328104208008401464ba831c419e218d44358219c08621e200ef903cdc0f30840a506aa42d5082085ae0eeb019d10dac04a80675037fc0e3806d00e01019510cb02dee1e5c20080200a24f91e6e210910ba21044082086d84f1021b640de0094f4254012910d0c8d0f4339033a819f40d77046ba6aa80892783e080085ca464ba855c081490b54338a33990ce88cee43390339c19d40cef067d0362819ee06d006bd0235d11ac8654444b022f940a89aaa061d24160183c2eaa127c85ca45cb2242c423c8bd7109ca19c80d0c0d2f034e0129113de04a802852253d18cc05ee05ed037790de08c3a436b01b642df88e570723016900bb886300c93093e464ba33cc19f4068006830356811ae88d644972125108b0095602522227911ec86884344a2c9c164c067606778355c0da40ae6032a2303c579c24f9421c8672067d0341811ae849444ab012911a1c8d0f4673833a81a740d96034ca10b869781a700d9409ef031b050a8200224f90b948c974505883a441b0884b04d50235919f48cfb433f233fd0ce40ce70675033bc0d0c06ba06cf0369c0d080d8f025222ea90ca88494482c2302c095805de197704004200a24f908220410436c21b640de0094f4254012910d0c8672067d0341811ae882a092905ca4fb9a2f6cf24410051b560dde02082253d0822768608029fd6172d0400449f2419012ac040a448584948200a1e381ebc9e390f4d2053504e03cdc1e7682f611ae844a35790f2e104e86af80f082054505707ac1414089a60338a19c819f41066046ba225885ac1001080284020208811243c160410446ba784d19f48cff45f9019c819de46e608009c893d6106d03375058e40ab086b079701729192e91ed4338a33990ce88ceb4677219c819ce0cea033b033bc0d400d5a06bf836280d180d2b069d0343c0d200d56036801a681af409ef079b881d90c040c0702e602e7813b48bfa046790d782e5266e814f4a05650300136840a88b1b103502ea9213e0bdb13af05ca464ba2eec177c061c4308818480ca88ae6065d1044849f2325d0a400521025221951121404590284a331c25d4435d16360784400d0c97479b81e101e76200807970809110d6086708f6a10c40ce28ce6433a233ad0ce40ce70675019d80d400d7f06c5034781a740d96036801a68337409ef053d280bc3c900c3b461d214210cb850720b948c9750130142117b4063645fd23318177618720b948bdb09ad04014feca7fb8082084110f58280494008844a02900235d19f48cfe4339019d81b3c0d460cdd0a7a8200217293c9089aa04258235919f49a854339030388e141638163607984eeb07998200224f90b948c974f5822f6c3ee6890b04258235919f4867203430345c1a5e069c03650129113de04ba4284a331c31b436ad0db08db7436b01b640db8071e072b81bc00e600e470db60253d0f3084a802c707a3517e41aaa4e8521690d6ec1005172c9fd0426401328132c040c0785a78b0785410053eb08bf20fe021044082086d84f10274290db21aaa42c7016900de0094f42541add8200224f90b948c974fb722f6c3ee6890b042587e8411ac8cfa467da19f919fc86720673833a80cec0d2f034e01b281b3c0d3e03420351813de19ba024a229e93f0a1426127c8c97458d816300c321f7a433901a181a2e0d2f034e035c80d9409ef0284a7e0808d08cfb433f233f919ce0cea033b034f80d080d46024a229e912ae0522464d0636849f2325d1ffe1f7b0252212e9198e2dfe3de824fa127c8cf3067d01a8008d08a7a44ad089e82002102909ac8ce646738d1e820027ac11636058c030c87d8c081486714339033e80d407cf6127c890b0e4e219c819e60cfa068301a8009288a7a44ab9f428200210053d9a858e058d816303c400410420887c9c3812093e4679833e81a0c06a006b707cf51216092e424a27cfc113c046844571ea487ff823b85a7c1001127c840a4673219d119d68ce70675019d819ee0d3a068781b400d3419ba04f7829e9141e890a045f0129112b411a2080085ca464ba7c40081486714673219d10ce40ce7067501a800d800d8a068f01b4009ac99ba05cb82f7c14f48c36432e060a8200224f9121609aa042587c110ce40cf3067d0341808d09bcb0929093e42e521a181a2e0d2f034e01ae81b0c0d9e04f782ea9337405094f72011a13de0895a04ab029e923fa1252127c8c97444f212910cf484ba46738331c1b16065446130302c61b424f919f6867e467f2339c19d4067603408346c1a7c06be0342035181336092e424a229e912ae08f6429121650164e0c0b0bc904004200a1729192e9e8d0f100104108221eb04f242212c121609aa046b233e919fe86720677834bc0d3806ba06cf0363c13de0baa4cdd0142520b0141c1875093e4f51a242c39388672067d0341811ae88d6424a222b812ac1ca809490400449f210290ce28ce6433a233ad0ce40ce70675019d819f406a0069d01b400d3408d74cdd027bc14f48a0f44ad1c0b820021005172c9e7542010104408208dab436c236dd0dac06d9036e01bc01c8e094f42540783d36309e0242d202f5c0bb8863033b90400449f279603cc6890a048581029216a8671433a219c819d40cfa035001b4011ae99ba04ad0a7a849f272710ce40cfa03400341811ae892e424a22d2c12ac23da080085ca4f24210a0109609aa046b233e90cfc9a854339033a80d7406a805d52178456bc10010b94840a4338a33990ce886720673833a81b140d1e03680135933740bdf187509eb054725d101c1c86d606d5837781bf6041044a7a27cc133e08ff0a0509eb054725d101c1e99f34503236bc0c620dcf06fb0120512be271e1b5686d846dba1b580db206dc070701c781cae0730072382a3936d878463a1485ae3baf0f5744f58f4a8d8c22d2c0b780b761f8d0400435d235e90ce40cef067d033b811ae84490815040042e52778c11ae84490205219c50ce88cee4339033a819de0d8a0368035e83374455e0f548f4743e6227ac151c8e0e438421c290dac06d9036e01c881cbc0e5a03909b6c82e5233e9350a8672030311c285cb236dd3a1486dc02ff02fec1c8e17720b543eea0b78094f46ef21bc10de486d6036c81b700e3c0e57072301cc8db6476f0151c9744070721c250dac0db606ef01b98129e9b4e43a7267cd12be237e13cc1d9c3a63040145cb2193109900996077722d7c3440094f46ef2377d0de486d606d781b701bae0dff038f01ba80e64093b45032172509208c5e332904a8216b0400433887271108c102a0c988e72078381d801e7c0f2a4e45a3cdc1e5c0f2b03c20293c3b160eef4e8e22d7c37f06d92092205120ead2104408008c97474f23cec13dc0f264eb2875a9108c09a60e1f01088141e9c9c44f7a19c80d30869943500339c19d40d2b068781b40203412680cdd019510a4229ea0800840a4437219c50ce433ca0b948866091226d2d38408cee42b50269c19de1c7446bd1b4f8200a10411b5686d8436d236dd0dac06d906db01b701bd40dff038f0395c0de0073006ff0391c36d8094f44f981e610950086a043304891369690b54338a15a40980090a033903418125688ea02812281d0c600e9e44f704d28200a740c0f08041046d5a1b610db486d6036c836d81bd40dff0378037f8129e89f3074f227b836b019ef02589d148200a3bbd16be1d1203c20410834304a485af816a877dc134828142d7c1b5686d8436b01b641bae06f0024f212c44a7c36ad0db096c8436b01b641cae073032c9040142060104439c48dff438021b581b5e0dde0391039780dd80e3e03960253d36c81b6c073903c1c0ec00f3e07952722d1e6e0f2e03cc2293c1e560eef428902dd80f348b4b396f1cc80795839c81e0e0760079f03ca939168f3707970293c39aa851239a71cd245af8eef8e68873243ccc169016b41cb70f351ccb074fa27ac3a8413d813dc1e860b786d9636b005b40e0101e6939320e72078381d801e7c0f2a4e45a293c1e6e0f2e0795872550a2404004e59872b1394472260800890b048501029216a867142611bcf8e4e219c81a0c1bf246872343d19ce0cea069d01a64e4d419c50ce886720675034181a1e54c21a5e069c04f78a0f879587250e4ac253d170c649e37f43bbe16960798473903c1c0ec00f3e07952144839141b381d3d1c881d3d09a60815040045cb227b81e4c8f2a479d83cdc1e5c06090527871a438e8040a44d30712517f605fe02ee239193394464e192e8671433a219c819d406a006c50343c0da012680cdd1b5785f9010010b949c4a44d302f6c081486714673233ad0ce40ce7033b035ac1afe0d3a034d035a817f489ef02a9017781d3c8f36479b870ec163e064a42cc23198124c14261d3c89ee079b23c991e760f370e102242c3876064a4633028590d389c31433906a0872ba396d0dac0db606ef01c881c3c094f4cfaa15842b8424f9192e8d3a469da339c19d40d0e06cf81a5824d019ba053d214800a4204a4432a222dc80d41001081486714673219d119d686720673833a80cec06a0069d0343c0da0069a0934066e813de0a7a4507a1480121442d636a810020ce40671069781a70081489ef04858a0f8240018c416ec050444a7a13440de086d9223d1b6443262375d20c486d606ef039783384253e092c892e447701300838c100536b2094f46ef2377d0de086f2436b036bc0db206dc06eb837fc1c1c071c038f01c901cae06ea06f70381c1cce06d8072301cc8151c89e60db10104136c81b6c37950672047718d4833901128d31c255844f419310b681bbc0de2032bd16ee1e66172c8c760ddf216a8171c091e36e105c94dbc064a8326215d037468c5e033006e7109ec1ba545cb216a8123c1bad03242287d17d6136208028b96431e019180bb884d10282220f85eb4192518f43cda0c988caf45bda31d80c620b5a0c930b4b0fd1064c473903a790f308eef43b003c1c1e7c0f3b079b83cac1e5c0b1b04c3821ac370205c94cb222fc836f011c10657a3c9d0b7409eb03cd269fc7934169016b405aa03cd22a6c36f289eb0d218f268d638f2785cb231d8170c0649448f018c0143e8beb0bb9066a450fa2fbc09dc1362172c85ae02e4a659117f605fe0bb906300bb90b7733650b5f047d849e8200a2e590c9884c8026482658140c8a1b462f1a078d2ca16a879b429e9186c8521242106710c77040a82cb22cbd0cb42dca181c2eaa364e3a7a19de0d7a1755076007390172936828bf702fd03bbd1e760baa482312248777a21a810cc0e72074f21e101e6e1b274b79813d8793c325d0d748d774339033a81b1406d0082b0609087741729192e86010301061c82a80adb823c01540cd8c2a391c1c8709436b036d8328806e611bf0d0648db1aaa820023ffc0892082b041502dc82ccc1001127c85ca44c386bf50ce40cfa0340034181a9c0d8a08d52235d15b68ada4213020ac216a84b6022d024a9125c88f6429d02a7c18748bde217b093e42e5219c40d0c06ba06cf0129133741ae8433f233fd350a8cea067781aa01b1e0adb456d230e90bc20bde17550400449f246a911ae88ae025b010291056082a056da479449541001127c86ba46bba35e90ce40cea0677833e81a0c0d0f067706464094888d6446ba12d8115c040a4415024a8777c154020546b01130e1ac2076b81d088e0c2fdc0bf46a5e0e6c0ebb08e0a69e0d554235911ae906604578112085ac24f9192e90d302522419919f48cff4d42a19c819de060806cf0363c875c172917ee05fa17550400435d235e90ce40cef067d033b811ac88d7445791cf83048225c11ae84e14d320cfb845704a48200224f90b948baa435d235dd1af486720675033bc19f40d060687833b821e4109c4238811c8495433e919fe86720677836781b1e68fe16960a9b0cdc22b6d337494991a9d045a11ad06ba46bba35e90ce40cea0677833e81a1e0cee21390b964617018f034c285dc462f01c89192c86d607250bff885986d086738d27867d08d78b36868685cb2193118ec063c0657a17710e6086d91c8d19d607978100534768c7602de012c816ec04b10d22a18c00c9299dc439621b581b5e0dab03800104109a21412347c86d934110609044b85a842be41210497466e861dc2e591c8c1a170bb91a2d05cb2193116f40caf472f21cc10dac06d906ff8395c1c8c05dc43181a0385cb219311756063c02de012c816f40b760258832bd342e86d90e610e5e195f0eee423e0127933e690ae0dd90b5f02d70ef7839806820657c1005172c86d8036f01c101c2e0e5a088f210410c948beb05fd8286d0ab2050008410e3f31110c76195f0d2a06cf0406832a41005172c864c45bd012c40a0884d105e7010410c9086d8463b01b640e6032be172c99ef0bb9040145cb21320132c140a08028b964318067710dac0dab0ca20104111fe04d1028221c010e048daf06db01cb01b7c0c9642f3042085cb237fc1cae0c96425882f3828241005172c84c80264826580f188c7a050da38190dac0dff02588502832621c891c8c86d6036c81c780e6005c945bd114a83262253d12f60b8b046da32bd16ee22ae192e8cd721410b1a030482a6cb4041b580e282c3e0908102a22a4193215b691e5125f0aba0815094f423108de881ea2b7d0db21c3a118e237a1c1c8709438521b581b6c06dc06ef01b980e4240ce0c988dde437921b580db80e0e038f01cc8151c85c9429202e18657c2d7c330a197246170375d1bb686ee483121b581b6c06dc072f01c980e5c65ee185c0dde437921b580db8071e07250395c0e6405c945ff996485af02b7d1c348e1e436b036d81bbc0ddb024f224ed08f8649a22fe172632d20a8e4c43a285c18bc19260c9885240280832bd18ec19260c988c964325232f8199e32be12bc1292151c89ff1435049e48bc903d87ff836291b168672067381aa81a360d2706ad81ae015cc0af7457b243d015360a9e02dc2267880c43679138c86721a4d190f0821040146d5837780820889f129f06f0037a045604a7c237d0dc886e6436b036d81bbc0de6072f01c24201a192e04a7a296c091057260c98896605bd02a390a5c32be09a2055808410b7a195f0488129f05e446bda1af90ce40ce706cf0362c908c5fd82e5421e83cc42d7816b61f7216363a7a127c8986026084a485c505c983ce01e781ce60f3f32150dd7436b0e0686d5a1b610dac06d9037210168200a3cbc31fa88e6047381d791d8e876c47632170814560b560831093a8200a3bbd1e548f3643ca228ac16ac05c2048b841882d90093a4895093b8831093b8c730400820021729192e8d2a035d02ea9213e0c070b0a09da82e52325d0c020602186d0c4e165f0f37316104004497224bd2c3e62ee0db096c8436c82e280de00b76129f115b18770d06125f05ac05570adf82d482af8168e8718438ca1b581b5e071e072f905c8208236ad0dac06e010fd0fff03632363d19d40cef035403598c5d416f08ce417c8adac5858205415b058f410051cbc8730436b01b640dc806d8046fa1144208461d5130e05340c3f839c8c524325d2ce0867206cb8322d0cb259da21ba32be0b94926843432343d0d1286720675033bc1b140d9706bb81b4819148c8b4c4a21730981c1729192e988a4300819640ca88c6707970baa82e4a2e1c4a7c30d91e5c427e0b8817260c988a5b02970253d195e86f2436e0732836b0e5e820021729131c098f07378202c2b8e92684309043a4687410010b94986e44038202c0b9c05d12e8b05ca464ba612c309e185a0c22a1808180e05cc05cf030d92f628d8a4363219c819d406840497224bd11d65e0e0800893e44430221c1d160806040505bc42e8a8c1f08da15af82e52325d0c020e72308b040042e521010080c0b9b02e8172f8200224f924ee092e4497a606911d6047604ab0255c2de217b1460f855700814884e0427821282c508c670c11a60b10ce40d2a0c1404ec864ba365c191686592e030c97468f8367809b486080ca914a7461b219c81b168d2a0673813b11a36099e30190400464ba5f412fe418050b9e058380ca8977c462505cd1105404160bc40347c0d7404da484f82719186c904b1a4f0400449f217290a6416040af505288284c04a44b65812d81214040a441705ac42ce80baa461b259b435d4325d2d0e17e6432e026ec24fc8d1f433901a781b2e0522427e0c8b849f21729192e973c0be4a19c80d0c0d1f069501ae80da804a4426d22ea9213e052a025b025bc0c1009db432a217c433345e992f86173c0be4a19c82f068c0b2f610c9743500365c14f48c8b452b1259820021729192e865c0bd8219c80d900d970645a13f00bc00c5a4b3a011e02f62955c0ad7a212820545dc4b8ac24f90b948c974343036782f0684a4432a22e5c096c4c5e0800893e42e525e3d2bd404a44242012d8121412de0bcaa19c80ce21783420522e5c105c5b0a192e8d970a538322919168cb62d4d0c974b9e058380ca8977c462505e0d0ce406a00a53829e90a545a12127c8686069501ae80948909f029514718645a365d0d988d9a43390339c19d4068606d381a882b7429ea080085ca464ba202c080c175e430081808193e0c3646c521b190ce40cea036501a101b34092e4b0f8c8a82002172917549277035d235d9125c86720673821381216084a06cb834ac1b2c101a2b9d0c974645a365d0d9886720673836781b4e0cbb0ca90f072e5f0dff438021b581b5e0dde072f0383c20d4573e127c8d9e4369219c819de06a003449704829504a4864ba312c196c06260b8588f68200224f90b948c974b8b2203c110c088707458128017549277098b81ae91aee892f4339033a80d000d9703680322d0ca88c4b031308f68797010010b948c974205219c5244286720300818081b1430da127c86804340a19c819ce06860350812910a5429ea0c122c7a1a0c06c80497a23b808ec316a127c86c646c7a33a819de0684067f824bd12ac235e080090d7081505ca45cb8173017340b9b02e7059941e6e12580910824b9125e96cd4200224f91014090b0b65a255c2da60c8b46cba1b311b3486720673833a81b3c0da70351124f82e5231280bc016980b0705a98645410011ce4102a0800880a0242168486d5a1b610dac06d9038f01cc082e424f90b948c97492c024b9125e88eb0b42214a8096c090a0b58a1780181616870645a4c5ca4dc5a7918941698064525a990c220c3646c5219c80d1c0d2a260b0c97432a218e11b3e8ce71b2d08d746ada339c67dc10011916969243672105819de59fa1b2e8d9a4339033a81b3c06c626070c8b42f221b3119ce1afa19de363e127c8c974251014a808b813050ca905ca42f003038b00c24f92524129216340606056da456861dc342c497c339c6adc2c5c25b0915a15b7068006cb84bd0645c59d02b5e4bca192e8611084fa438c32a434a80d74109f13b506721b150d974367219c819de068606859658867386a48200224f908100471023902518128e07700773153d833901a189344499424e41268125f04004417020ac125e91a711af05ca42f101784191691b318770400449f2325d23d491c8456da12d8110c0d4e46a7a1aa10d5286720673833a80cec0d3f033d019f80d4406c606850366c11ae8c3a461da24bd191489560663020a8113c89be053d228d80a0c04ea0a590c8a45f32365d0ce435fa11bc88df446312df82308410836c0410848586388200217291576084f05d5224b90d7486721a0d047804778c5a842589d782e522ea9213e05f213af04a809490a560308830d91b148d8e4339019d80d0c0d4609340a7a864ba32d80a420c8b426d2365d0ce4347e129e8a8e48910dde83130654836b06e487ff81ad80d700b720b2d064c437921b700e64475a13dc08a7046fa1b910dac0dde20d70c97434321a250ce40cef06c50365c0da40c364645a1844196c1952186c91b3191704014ae621b580dc808df446f21144118c046104a7a10410de086d90db1100d151d063819150f072b630dde06f30253d171408c612fd05340260049a11a1c8ce7067b834ac1176408a0cf40d1606938257909c0226e127c852a029901291095832ee127c84ec44eba12e045dc523c1ce4568a0b948c9746452322d0be20c670276234a91a56867206738529d1b3e49660800893e42e52325d1ffe154c44330555028e0955c0912211c408e404a103b1249dc183e092b429a055e51b2e8d9a4339033a819ec0d1f0695035c81b3c06d4036304b60186c88bb04eda27690be204da4304017000ccc19520b948fff06452322d0be20c6702f80559d0ce40cf6069501aa81abc0d7204eda15c80b82127311770c9746c50529d25b00659032a2367d19ce0cf70695822ec4edc325d0ce286744339033a81b2e14a74368125c82e52325d187c0ee60645a48911b2e86720ce305ca464ba54bc2a881470461f03b982a70322e0800893e42e522e7c2a78847103b1249dc24b417292a6485ee06452365d0d9c8672067781a181a1654c224ca12720934092e8200224f90b9484720a7d051c129b48b970a8ba19c81a0c0d4706a70365c19148c8b42f7017c024ca056c4934024bd105c0b2b154f0c97433881a181b3c06d40934052f024e4092f492e224f9192e86cc46cd2366d19ce0cea033b01a900d4406a9093e8129112dc096f053d219700ca88c670ccd040042e52325d187c0b9a05cf81ec119168d974366236691b3686ce43390339c19d406760677819c40d0c0d4a035201b180d520d0b093404b60125e927d0834212100abc49d6127c85ca464ba51c1172e14a24a53a19c80ce206860934052f0186c927206c5a1b191b1c892f4673833a80cec06a40354036681a8c127d0645a1291196c096e14f50400449f2172917bc05ee064521b311b3686ce4673819d819de06a403548342c0ad8892f4417049f408148484094905ca46c50365c186c85ee191505ca464ba5260186c85ee0307032290ca88d9743390d9e864ba36290d8c86720675036781b34065446338c8a849f21729192e860103010301c1d16077002e603d79186c8d8a46c5a1b190ce40ce70675019c40d0c0d2a035201a100d5012240934024b9125e927d0252225b8096c276a192e9386073b01d88274e943e0645a365d1b348d9b4367219c819d406760677819c40d0c0d4a06c3036780d4406c603548342c244812680497224bd289e9449032a23099162e4162080085ca461b230e90bc248e211d612920800893e464ba184019960a7a44ab812910908040a441713bf820021729192e8c4a02f001788178c0c4f0a13048902832941b02052213c0ad88d4e435421aa50ce40cea033b036780d8c0d9b283d0c974338a19d10ce40cea06c50365c0da00c3646452331832a4100108044ff6192e9409433901a181b3c1268032a224b90d088d0b4675033bc0d8c06ce061b233186454325d1a0c0d8a06cb824b9186c8c8a4934233180d128654467786d2864ba4f6027cc13f04339035381b140d97056da15b1186c8c8a458b93c4849f21a181a9412680252225b814f486a2467501aa0940c325d098408eb0497a34190d0886720675036780d4406c6032a229e9199630da127c8a6e09e7a255c12b4092f420c2341d19ce19e2192e93b6061b230ed162e13bf4339035381b2e056c4645233180abc865446a5a339c6cfc325d1a940d860613233180abc0c8a42b6247906cdc10011b148d8b4363219c819ce0cea068f8349c1a7c068404db01489125e882a09c30400449f21729192e8baa435d235dd1af486720675033bc1a0c06a006a3835380d900d970687833b8191692680912024b9125e927d0252225b809080a7a4205232d809f8047818b50fff0949049dc2442137f074503b7896b41001127c85ca464ba1318260212f644070110408840886044381ce00e78074604030202809401317032a24d90175486ba43390365c19168c4b25eb12e606058322d1b2e86cc46cd2366d0ce40ce70675019d81a5e0d4a06b381ae81a360d27069b81ae00d7c0da7035101b180d5210ab496c04ced267c8acf0493812480bc893190271029e913368a4f027c04fe897aa2a7c0abc15b21ffe1323024b224b914dc04e2065da1ce916de8b2a04f70229c11e405e4446fa39dd132e06e446e5229180dac0daf037c037d8881c3ffc159e05e4498c813881976899b45b7a23c8163e4c560a420a3f13370a56030892f287ff8312818160c8b43662366919ce0cea035b01ae01b4e06c6065da416116de8acf165f1019431a09ae82e52484c64bc17291b3c86d04339033a81b2e0d770645a2ea9189c12f503b012d685b9874186270313c47b4172913b48d2a4695a19c819ce0d8a06cb835d8186c8c8b42f00baa82e52325d0bc00c4a096f0654845381b9046fc22984a7c29580c220c3644ed236290ce434aa0c240b1718750400449f2172924d012240497224bd2564867206a501ae81b3c0baa495fa1b311b348d9b4673833a80cec0da7035101aa4943410010b948c974645a17800bc40c4a032a21844186c86c6467501aa091cc1001127c8c97434f01a801a9c0d8a03640365c248e8c8b449f814a809080a7a4205213f0196c047804170148918b48adb42b623038162e055e461b2352d0c220ce706cf865482e52325d0d0c8d0f4344a19c819d40cef06c50365c1aee06d2242b124f0252212100814882e056da15b1162e157a1376136a080088eb047701029154e084f0ad91258460f92728205220b82b642c5c2c14325d1a0c86844685a19c819d40cef06cf01b180d9c4976127c84c2026004a4864ba1a190d1286720677836281b2e06d2061b2322919168c67032c865482e523419236e85ca4685a483d19de05e003670c8b849f2325d12ae04ac053d229580ca88c4a2271040042e5234180d400d4706a70365c19169236467501a981aee0baa42f102b6d0ad88b1723e70400449f2325d1a1e06d0025221308125e89570475823b814f4840a452b0213c0ca8856c46250aa782002219810d4102a0b948c974338a19d119dc86720675033bc1b140d970368035e819168baa42f003128186c86110ca905ca464ba34190d088d0b4339033a819de06ba06cf01b180d9c0baa461b2322d0c220c4a0ca90cea1aef0684467506a285cb24369184e46b20ce40cea035d036780d8c42fa109e157a172c8aca042fa2fbc2c5447303cc41001086208670815098702c7021ac125c8adb4685219d8354c1f680ff00e9603ff01e441f2c0ffa077581f891d7491c30f650baa46270c8b85bb8caf8200a30ac0b14866a442f02cfc565c11202054134409a0149a0bf81e82182c04d013950a5614f5058e0435846a9234c2b6e13d43a7a0b1c47060d742eaa21081093084e233e919fe8672067781ae81b3c0d8f217d0baa433906ba852b0654861b245546cd4312c645c2e590ae28adf45e502c2c57f417e033542a7c5d54261c10d6058e11ad11a50d0906a84675067e83390d9785cb217e00bec2c3a0c988c2e21b70aab055f8adf85bb913782de0100523228438043b010410db09178036c81bc04a7c461420c405c9449da1c790e4086d606db037780dcc094f44bb08db8326245f8129e86f2436e01cc816ee452a12f604bc046da24ed1b9686d91bb5064c46d5a1b610dac06d9038f01cc0890c10050b92871e439021b581b6c0de60373025f90854237a0c988dde437921b580db80e0e038f01cc8151c85c945bb912985bb9128856d21b1919d41aa2171425fa1754860618770cea0d8d071e4824894f84a7a37790de486d6036e01c780e6405c942e20caf83e72229c3d243f3d114e3d3e0c9886f00384038fc0e60094f42e4a12f817160a8e43308caf836c81c205474302c65dc19310dc886e6436b036d81bbc0e5e03900253d195e8b8b0b930a5f195f05bc0f9d041a08210669195f064c45c5812f8195e8a8e472f21b587074172516ee0b8b195f0b964723039680bb8864942fa0c96836b0df785cb21931188e0656065701d281dd407ec47b7a3d390f0488fe0523027b8140e9106436c870186e581bc0202811ba09b8271e0800893e420521291084c04c111ad040042140213c507c1848157409ae13af071e436b071882a70af682e006668200224f90884088608d30c97482b0428061dc415832a422582524339c1a56275e0bb884dc04e5a17a04e3c35dd19d41b420c988dde06f30397885cc39790dac1c7a0cbc306a0b880c270b150658195f05ca464ba19c5219e424e0b948c974343242110ce406010301102c85cb22f28179e325a14ac275e20ac0c3a4852a29a81b3e86d14673819d81a56069120951056215705ca45d52157920a835da129e8caf4244814c04bf41001200a24fa19d419d20800843220990aeb0ae50daf1bed0daf0e010dab08210b7f097505ca464ba42950c04109f482c065482e52325d186e8c3a4300819b032a41729192e860220e90400449f24220081488af02190235920cc0986094905ca464ba19c50ce88cee4339033a819de0d8a0368035e883cc24f908681064083304a482e52325d0d0c8d0f4344a19c819d40cef06c5035dc0da41056032a219b020b00c3a460f8baa826e09cb85c5094f849f23cdc1e5612920b8417260b928b8a02de094f8262026284a7c24f920b4325e0982045911ad0986044788d786eba37690dac06d9072f038fc201a172618be17720ca206520949066c06058c3b866b8184461d4339c6a5c24ed093c8916023f0410821a0154456dc2d587edc10d02054339c6c5c13684ebc1b586ef42ea908148d7a46778cee83030af3836b01b641b560dda02082245849dc1cc0201a40da080286d806ed01041091424ee1b9606f0071f8237d11bc85c944bd812c84a7c296c4a7c1b586d5c362861bc28fc0a2229ea080286d806ed024ed093c848a047d841084f389d6864ba13d02030051e032a226fd136c8a56030889db8304014844e341bc011bc88c6129f094f445f841082d883e2c1fd407f60800864c8200a1b600dfc07010208227cc11f6140a081484a4433a233a8687c19b819be32be

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19311 23406 == pos 20 ||| neg 32 ||| pos 43 ||| neg 56 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 32 ||| pos 43 ||| neg 56 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 110) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19311 23406 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.conC 11 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 32 ||| pos 43 ||| neg 56 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 110)) (b20 : f 20 = false) (b32 : f 32 = true) (b43 : f 43 = false) (b56 : f 56 = true) (b77 : f 77 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b110 : f 110 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 65, 86, 113, 155, 168, 193, 207, 208, 221] := by
    by_contra hno
    have : (pos 20 ||| neg 32 ||| pos 43 ||| neg 56 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 221/2=110 by decide, show 221%2=1 by decide] at ek; simp [b110] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b110 : CertH5.Sinz.extAssign p w 110 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b32 b43 b56 b77 b84 b96 b103 b104 b110
