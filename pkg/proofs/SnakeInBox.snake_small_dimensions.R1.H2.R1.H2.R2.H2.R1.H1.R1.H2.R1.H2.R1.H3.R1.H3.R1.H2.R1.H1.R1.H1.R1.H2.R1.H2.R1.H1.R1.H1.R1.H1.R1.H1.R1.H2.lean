import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (leaf 1275158531)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 10939834499) (leaf 9329238147)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 118482109704489460334379140))))) (.fork (.fork (.fork (leaf 1138699) (leaf 8247209713667)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))))) (.fork (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 24740957888517)))) (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 112711552966797)))) (.fork (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183188135269071143044) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 25840603766799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25840603750407) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893927177397289094) (leaf 1187857))))) (.fork (.fork (.fork (leaf 9346855575561) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 79724190736521) (.fork (leaf 114908697059465) (leaf 114910844559497))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007)))))) (.fork (.fork (.fork (.fork (leaf 118208171532423) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 31337759301653))) (.fork (leaf 31337759301641) (.fork (leaf 31337759285257) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1946378259) (leaf 3959676955)) (.fork (leaf 3959644179) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 10671579275))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069837)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))))) (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 52229017165851)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528088969221))) (.fork (leaf 29140078338053) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)))))) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628003266567) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 127005875298439)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))) (.fork (leaf 128104984289417) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 1417261) (leaf 59926403964965))) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59926403964941)))))) (.fork (.fork (.fork (.fork (leaf 59926403915789) (leaf 59927477723149)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))) (.fork (leaf 103915460059277) (.fork (leaf 129361999467265690067828876) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 34637770743823)) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585039)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783081))))) (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766697)) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 64324987412517) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 134702859460787)) (.fork (leaf 99517816152213) (.fork (leaf 134702859460773) (leaf 134702859460757)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322675) (leaf 135802505322663))) (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))))) (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630687899719)))))) (.fork (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 127007083520135) (leaf 127008023044231)))) (.fork (.fork (leaf 137221566992417901101244610) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 57729259986953))))) (.fork (.fork (.fork (leaf 57729259970569) (leaf 57730333810761)) (.fork (leaf 57729796874249) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107132035209))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403999518663131274))) (.fork (leaf 1679437) (.fork (leaf 59929625501773) (leaf 51132458639373))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 130306155323589) (leaf 114912724033677)))) (.fork (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843418185)) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 123709085556937)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (leaf 140244250453817950360633488) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730))))) (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 51132995624981) (leaf 46734814781461)))) (.fork (.fork (leaf 64327135158293) (.fork (leaf 51133264076869) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 134705007206611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311307415701) (leaf 134705007206597)) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232775721031))))) (.fork (.fork (.fork (leaf 47834326425623) (leaf 103366625961301253300994070)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 122609976631495)))) (.fork (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 122609976533143))) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142057860602721072089546902)))))) (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241)))) (.fork (.fork (leaf 48933972287513) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 68725718556701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983244)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)))) (.fork (.fork (leaf 105785658228184424664121374) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)))))) (.fork (.fork (.fork (.fork (leaf 123710025179345) (leaf 123709622460577)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7181492323) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 55531981545509) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 62129454243913))) (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 149311710749391465442033838)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856946257) (leaf 62129856913489))) (.fork (leaf 62129722695761) (.fork (leaf 62129722695729) (leaf 70926084186193))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926084153425) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 113039213253971786519593046))) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 136905775554777) (leaf 136905775456473))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8389615723) (leaf 8523833451)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332411) (leaf 8255266875))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 17114816755))))) (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 141304358969537))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))))) (.fork (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))))) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4342047)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4358441))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4358443) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (leaf 4358445)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4243763) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161)))))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4227397) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (.fork (leaf 4211027) (leaf 4276563))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4211055) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))))) (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4292991) (leaf 4358527)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4407687)) (.fork (leaf 4473225) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))) (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509))) (.fork (leaf 4489661) (.fork (leaf 4555197) (leaf 4407743)))))) (.fork (.fork (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4538845) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))))) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4440557) (leaf 4489709))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1335435) (leaf 11677319179))) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 12214951990)))))) (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 14227767307) (leaf 14362001419)) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9663832080)))) (.fork (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336))) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 14698020880)))))) (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 136349106503696) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11677319187) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13691412556)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))))) (.fork (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10939990040) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))) (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13691543628)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 1794083) (leaf 1794211))) (.fork (leaf 15033720928) (.fork (leaf 1335403) (leaf 1925283)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686)))))) (.fork (.fork (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))) (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 15033172027) (leaf 15033917536)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876603) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 1794115)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))))) (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))))) (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 14698512460))) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 136353267253326) (leaf 117661971955796)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 14698594390) (leaf 123159664394326)))))) (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))) (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))) (.fork (.fork (leaf 1990763) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5b1564c210416a20ca89164c2d7410e20b1b0f8d85bac3bd60c1b0fbd85f6c3b420ab90bbe825d24e931ed5048a87a4a5693171d0f494cd262f921d310b0a8b526195208e50f6a49526149a1d969ca4c2f24103217e90b1448526638215c89f24c200418260b0b0a95857745542168313b8857e278930c1304418320c184524498ecc854e27093151d06544a1262c8e0a3c9824c29cc3d9120498b5c892c416060a3c9bc4c5fac3f0d2789860087f1c184e16eb0ef582c6c2bd60c7112c4c7d44108139898f01828f253131d9d06544c62614d6237090c4c55e418462e8999208242a6d131621044049a26179215730585854ac2c522aa10ff28c5c2691308bb065d85bac13d60c5b0fe3859ec404233709b84c594c3d2527098eb28315276133b7106384ac2618f20c549984c20045ac208809e84c2bac2bd616eb0ef58761c184e3ac09884c7ac442131ecb0f1982eca5c13173305d54d82669620baa9304c75342abd3a098fff854fa54131e330f654c82618261f4315508838416253409851987aaa48130a330ab98c9c2501332710f644c026100217410ea087b244fa21eb093f8c20043d920ac9064a858843bf13df1843a832243bea0cad15208252a53e30c011f88877ac2bd608410fa8831c41636089b0b7585fac3f8e1f871b884d3c614660bf29278c200418ea1d210aee85b242a562f718519829ca6ee332110f8d49dc63c4209f89db8c5bac16352b718e868563266e32c010f6a48dc610860b129eb8c28cc18652d71993885b226ae31569062a495c611020b090b144a5c614660a6a98b8c25a42bf12171844087c245ce308f10b144d9c6162617330ab54e9c619a20ca89538c78cc1855327185e487fa417d216289638c200414c20b6104404e1c63e860b129438c2f24182615730535858a416261fe90eb2820542d920c550f39854cc109535b185ae85af4656139b1840085e843cc2088090d8c30642c9a08e10b6485fd4756309730e9982d2a656309bd0b2948ac610821ea10ffc4b2c63f2208809a58c5ccc10e524b185ae85ae43efa17389858c7fb4135120b18b26823847fa23bd10bfa49cc6120a17050b8b4acc62c9a39309998c54ac2bb9233185ae826d412b20b8d0f9e85ae2726331211f9088a8442631db30439828cc2e66152b053582eac54c132318519854aa446308010499879cc11020c8905644e0c6183208e11fe8880c64fa21ec89fe8c306411c2164d0b5849f4657a21e729de8c752c57a315330bd94cf461466098a91e8c5bf419713dd18f218594a5ba3089b102885fac3a3a29d18fc38757263a30aa10ae4487463bd6165b06544bb463bd6179a9b68c228410e126d185098316c12b616eb040d829ec3b0e16270f6a875742aba1d1d1548483462f9209e9194887b543a3a157b0eae8206c108d23518420824c44aa12d518aee82e0c124525518af0821c272a31539049185fcc2a6615aa9f28c890419512e518be48284c2cb61e7b0bc38309c7e220ca90aae827a4173a1ed5052987a4a60a339910f6a481462f920a13058d8226c2dd617eb062d87f1c3f0e0ca90f4982e742ab925918ef587c6a73231d150f494a64618020b5d0bea820d43e3e0b1d0eae8b3843b192a91856987a4a652317c9050982e7413d21e930f6a87f1c2dd60a7a9848c77ac2f0d209185ce87a4a7e23178706138dc4658021d5c9388c2d742c8e1dc7051e88c462fc60b7d04094b4462a9a09de9a88c300416ba0c990ad387d5c3a1e1d8f0b3b85a142a223b810b9c8c8463bd617da9108c2004179208810b14824842fd216b09408c300416ba09c705e385bac2fd60aeb062387f6c147a32c10fec82ae46bc315e106088210273c3080105e482a442d220cb09f70c20043d6216b1064882a3c49c12ae186098c304754209229e70cc30416252ce196d087fea69c30a510b14493862e7e396116b0824dc454120e18595854cc3cd52f618fe38dd862dd61d8693b0c30043b0e2b410b7582f842c2235a096b0c304c186621611f904e5861826157318908858614660883064188a026cc30b5d0f9e82af410252a6198608968264c315dd053a8fd043a552c61858a857a268c308011a0082f2270c31db30439828cc2e66152b053582eac6182173f11d04ae86100208611d2048e86151e25a09ed0c2d6412712da184f582e1a6b430aeb04204968618263ea106418aa8471820b129f50c304c14461e2304418ea862ba60b129550c304c190628209150c200417923521044085f4410c216b11ae0820642c513f218609830cc12660b330519854cc2e661eab0f3587cac7841352185e485584738229219ae0858a262430c130ab982dcc3ee60a330a9985ccc3d560b2b0ab58f08661820b130ae98e3043c4628218ba185772604332c10f9c480862f921619048c832a26f830c5b0b2d85bac3bd609c70b238f7066582081296e0c7e443d6135c18bf487f442d6139c1840c85e443d6131c18ecd85e6c2dd61deb0fe385e1c75832c010aae4ab063f460a3c9960c2d741a061603051e4b30617920c13051482c4a718315d30ec18248a618309d30fa18788a7e831e330f254bd062b921dc905c48ed061012084095a0c2d743b0e17870b75877ac15d60c470bcd85f6c147a1dc90b0189104157136418ab082cd42fe93a418ab08220254830a3304154c9063c6609aa9120c5bac18b53c4184408b1063e56173305994910618020b5d041c87df4108215c10b5c4be061706088c9bc0c2ea43ab927818f0182ae277030c2716008960267030c010af585e6c10821d890ae4496063e36165b0bc38c60618e208710be4855743aba1ee90fd4832a255030a330b654ca062dd60aea9140c7aac14453c818ab28249418a934818ff88210249030c1306828ec043cca0b13053c87ae46e0308150fa1877e27603084305b2855e266030c010be482d742cb21e59051e8311c2c8e1e470b75877ac10360b1b0b2d87fac10e232018654824c410813c018bc1855e25803300105094d006110216290499854cc16e5300185e987f4c3d25) (ReplayFast.packedGroup 6 0x1ddb0bed87f6c78ab16eb0ef585fac3f8e17871f8882f1c502920558609858f4127a16230fa182c4c2a1a179317c048e5610fa16d89ecac76cc3f660a330e99829ac18963069062a48656100230950f588214411023a958619824cc16660a330a9985ccc3d561e6b0f958c1a45aa130958ed98ba6414660b8319984dc5619060a22938ac26643f2225190a9c4cc5616ba1feb180a8206c12060a031c8ac791c1479291585268c7a2622b1e330ac5484562cc208809f0ac2004186632e5041082202742b0801044085b84442b0c33051982aca582b0c13059187c8c1989381585d4832a2502b38290aae4c05615d615eb1e8485bac3bd609c706138e0a47e2133e59a78824e247cb0c5b0b7582bea5bcb0801044485c2411023461061987fa46ec93ee58619824cc14661533053982dcc5ae132e58f858262c3d0a08c49672c32a42b3a2b489272c2ccc110138e5862b822142b9d30e59e328200241cb1fe91fb2c54ac6a4a3765851982bc460913b6585e8831442c51336585908220246cb0a130f498227419c60c630bb685f8a52cb1e6d04b6832fa42cb0b5d0476875742aba38291d32c280c12060a3c9932c218c147922658bd18c5a278cb0c331f248220268cb08010bac8f6842bba24490440481962c9a155e9fd2cba945ee231a49bd2c200418261fff06448552411021d350efa822b44b4b1dcd0be68764c2c3931a58b6487b243e1223a89752c2f2418261573053585dac2c523271183487c243fca16c90f39854cc109615ab062a82d9416260a9d0fa185d4c184609631e92c5e0c2bb92d2585fe8a7a26a4b0bc90a9582cac14661533053982dcc5b892e2596388b10470f126258609854ac16560a330a9987aac3cd630c111b88ab82704b099904404a0961826088306418588a7f8b1d350bfa4bf163de21d3515d449f1670f230690bfa82fd412461d3d123c4b7162c5232710f8485b22738b080105e4857543baa0bd5053385f5c3ade0b77058f85a7c183208e104fa8252c3a960a330a99855cc105617b30b1485ac43e120b6906564ad163e0a1f4e99a2c29cc468b32311c3c4f5163ffe0c89043a85b24133a0b950b568788c18fa0b629722c579c11ce0ce71cf0876cc2f660a330a99854ac3a9638791e3c4e116100217f505fa8f1e43a6a08751e204de1610020bc9060c8fc1414661db30639829cc12961eab1fe887ac42fea0bf5049087504110234610599825a42e6608c90b6487cac2be20b951e3c854d43c460a7d19304fc1617920c330ab9854ac14d6162918348e8142f660873174c854cc2e6629058ea582eac420b17f505fa8788c3a7a0a7d0aee4e81610020bc91fe887ac417a20969044087504128217f51d5882322400b396116b08288c6c1222a093fcc5a9c2aae389895fcc76cc2f6608730519854cc2e6626890f3982eac2d920b950b114fbe64ef2155e977cc5ac43d6235c10be887e4468c132f985e48304c72c216291ae0876cc10e62e99051985ccc10860a6b05d58f3824ef308011edc8219c13ae1e0f0eb78553c3bde0c9704f78306411c230791c3c8f1e412961d4b0519854cc186617b315dc4f1e62fea0bf50a9a891e63f6a15dc9c3cc5ff43bfa15dc983cc20042a561f2b051985ccc3b660b3315dcc5ac43d6217d116584f6e610020bc9172c85ff43bfa26390e8b85a5c3c2e1f2705cb85e5c2e2e15dd13cc854ac3a560b2b0f9587bc414661e330a9985ccc129616f30615831ac16e60b331938858a458e208810f8487f9410ea08310fb4827d4153a1ecd05b182ab24c730c19047082a3c487132398621859443d621e79148c82eca4873080105e48db64169e16cf0ed38235c159e15dd0a9582cac3e5627990519854cc2e661ef10ed982dcc166608810b588bb6617a216289b6cc200417923f590aea8775414ce17d704fa8252c3a960a330a99855cc2f6629209facc2004179215dd0a9582cac3e560a330a9985ccc3b660a7305b982ccc73c222a10b38879c411912e598ecb85d9c199e0a8f044f824dc726122598e9b8239c159e393105cb4916611c20b6105308745c2d2e1e170f938cc242e2d279985e4854ac16561f2b0519854cc2e660a7305b982ccc2c523271163887c2411912e998ed9821cc14661733053582eac5ed122998bd18594a79330c0105ae83264153217389c4cce4c4513317fd0efe857747e33152b059587cac146615330b99876cc16e60b3311504b4663d2635198b8e888624a3317f315e887ac252331e3304854c46668121572908cc2d7414260ce30b71898663d260a3d0613877ac2c8d22198bce8797278330a130575857ac2dd61deb0f138309c6e1120198b5d885a43dc608249bf4c54743f3a08cd0bd64afa613860c690b6882d327bd3159b04dd87f14104a1ee305244a7a63ffa15dc98f4c310c2ca2310905464bba64a9209de9b74c75dc2bee0bf70a8b823dc149a1651062182a342d961ecb0519878cc14d609ab17b4cc1a4124537698ef58309a4ed30a131f88875743bd61d87138885bac2f461fc70f494e5a615da08ed0fbb4c5a619c61e9290b4c7a6c2d760a490fe24d9a618020b5d064c85a642a8932698be48284c19521ee905ce85ec43d261d1d0ae84c1a6182609d31d504fea646e20c2297d4c5b0c3d260ce30b694eea615e21ec895d4c5fd475621ec891d4c32243de2346096d4c2fa43e121f69057985bcc14661e330539858cc58e216c89354c57643ff13aa984768f4a255530cd30bce4caa619521d3104384f2a62f92171b05c3821c43dd2095c9454c2f2414d6156b051985ccc11e61f730b148c9c415e209a89194c33443b193d299dc0830346a531deb0f7d494a63b3a38489c94c29ec12f6157b0b7585fac10360c5b044d8211c63012a298ace87a4a64530c430491488a614260ce50f2287a4c19c617e29c14c284c10261fe304298ff263ea61e9297e4c284c10e215e9044d82e742fd61e9304bd833943da935c98ee48bb44770139c98f2c828f25393081b0f234c72614d615791f64c28cc3c152ec9860085f2415d6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15dd05a182c4a40071f910f58876cc2f660a330a99854ac3a9608010bfa82fd46c821d410aee87ac414fa087317048788a5dfb080105e48304c183208e11c5e8d03412461e23143e8f9f414660c3305c5854ac14d63f05044087f2452fa1d3d12788577417ea0b430ea582c4c142a2d8c94bec20044162162110d84f9f610020bc90ed9829cc129636bd0b5887ac43d920bf50eb4824842d523460943ec8ef42fea0bf50e9e829f449e22abd10ca828cc1496173491dec252c3a960b4b0519854cc3a660c331f8285ecc12e63ad50f584daf63b66178b158487ac2557b08010619854ac110215dd0444874f4436138bd980485fd412961d4b0519854cc7e0a17b31ce04ecf62f920b5d04e182e743dd239cd04dc8cb324a7b0a05040285a841661313d860082d742a5a092d04de888f418d209c10f46856d2447b0a1306298239414c5343d8aee82d0c3c45383d846c85772507b17c91f6e832a418b6095b0b758206c3b0e16270eae855746b3a0a1296eec78743d6a092c92eec2d7465ba0a1294eec5f24138e3cdd1f284fb76180215eb0bcd857243b921e891da04cb7611460ca30bf14f3762f921dc70be3877ac10361787042d8557415d215c897aec30045ca21deb0b4d85e6c2fb616470ee4824242b82215c92aec5f8c3fc608bd0b314c576513a0b1290aeccb042d713e5d9bc0877225cbb09a50f5287fda4cbb17c905ae85f743fba1dff0efb820cc15da25810ef5857ac2f3615c90ee48da345d3a0b1b044d85bac2fd60c5b0fc3899d41951359d848e858b43d261f530bf14c6762eda0aed057b4fa7615da3510974ec5f242b523b2c934ec5f2414260b1b044d85bac2fd60c5b0fe3825ec4d9a0ca8944ec7e0c1245309d8be48d7242b921da91b4689c761426089b102885fac14a629d09e8ec2bac18b632009a8ec300416ba0b1b0f8d85bac3bd60aeb062385f6c157216b9052c83164147a083904204b0766ee20c709a0ec313413bd241d840082f242af21679054887ae27fdb0bc9193887b242d920af10b1487c24625a0a7f043f8c1a26bdb09b9049d82d1c659929ed8ec38ca047d5921ed84f587baa7ddb1d5d155a855726ddb17c9050987a4c3a2a1ed51fb682e1c3f0e09eb0bf5876ec113609e50bd4831c27edb17c90eae8557410d20b9d1b364adb62f921d1d0eae8761c3f0e16eb0bf58316c113608710638874c474e12e6d8b3185f8a6cdb2fad0654499b63bd617db1e4c4a9b63f8e16270b758206c16361d8704ad8c60270db0a130b0a8338c4399206d85b6823b4177d2fad862d827942dd615ba9dd6c90b42aad2bad8fe38309c2c4e16eb0ef58206c163615eb04ad8e632635b0a890664486b63d7209789f56c761c3f0e16eb0bf58316c1136398c9956c7cd43c3a158c9e56c761c3ab92cad8f7288f32695b1f1b19c68334418e128ad8bf687e4a615b0c130585829ac16261f43040a857e2765b0ba91e46831c2665b0bc9060987e9413092d2d85e487ffc133a1e690bb483152625b0bc90b348d5c27c5b1fff0fb482ab42d39262d8fff85c342c392a2d9fa685c6c5ba209eb058e833446099242d840082f242ce21e710664480b62f061e789fe6c55743aba1d9d167249f366ec20c5a9de6cced43b3a3d0899e6c799418a923cd8b8e8594a7b9b1deb1f664b73614f6328112e6cd784180139cd8509879ec184e21cd90a687b527d9b173b04dd85614104926cd8f4982c543da92acd9f28829ea659b0a050ffc833f415852ccd8f2987a4a699b1f730b14493362f9226d106548545441a225749fa6c300410e20c710a9889622769b0a6b1a048788a669b0a330ed985ac27a9b0b5d0bed8591c4091254d8a9882102729b0c1304618fea2629b1e330b39485362dca1e929f26c30042c220be10420499363d5609229d26c309c549b2b491f884c9362f920aeb0af585bac3bd60a7b1f888a13610d21ed49826c756c18d1204d8be48284c10d21ee513c6ca8a43cb93b8d8adc82792571b1df104204ce362f921f1b0b2d8caa25b1b153305c98212c18a9398d860085f2410e20c710a98874c45591368d8600821c418e20aa10b6082102451b0ad106384f236113637890eae4d236180215c90ee487a246901308d8f49824743cb93f0d85e48304c10860b130535855ac146617330f0587dcc2c520c510eb2829e2521b0c130e898579c3d6e3c490f5f856ac681a15330ab0874d4781b1d4b0bfa4b03613de22589a06c20043d5615ab05d5828cc2a6617330619855cc3a960873187a4afd614d61e6b0519854cc129609331c7a497d63d5615ab0519854cc18661d4b1c7a4bbd614261e7b0bc387b5414a6095c997ac54ac3e560a330b998252c166638f595d08e11251eb17e511b84c3d611022ba11ca48bdd617ea09210b5849dd62cc627109dbac5f245ca21deb0bcd8572415d20ce912bac55743daa297584238206c2af5217585ae8243474ea1f3d051e499d615d2155c9d3ac2d74181a177d0486489d63fa216289e3ac5f2415d615eb0b75877ac3b361d870b2d87724702a1d5c9bdac77245da23f109ddac59344ff12bb584f582f6a676b17c90509857ac7a121deb0ace8596c184e3f1115a4832a27d6b08010bb0884526d6b08010fd08258411012ab599608e0a2656b1d9b0bcd8216c2dd61deb040d8311c3f8e17870be3885927e6b080105e4830cc2ae63b35976c82202566b38791c984ccd62ca20c4304bc4f4d65a4a1539174c8788c12722935859e8c4d62cfa15dc909ac2bec3df609fb0b75877ac2fd60c470fe385e1c178e2164961ac5c2417ca08c4921ac30042f920b5d06548316c2cb616eb0ef58326c117615eb0420832642d3236690ea28318c3c1139d58ab982dcc1466153305f982cac5a4a1538936ac210c2cf13ad5840082f24738216a90440822243e9134d591aa876cc176608730519878cc2e6630e5048582eac3f222b5594128265412f123558f58831445df12d558f358c1a26aab088f0b818c55272ab081b0f238cb0262ab0c0105ae832641532088f065c823b454ab) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3da30fd482c7472d6173105d84e5ae13860b4c94b5c2d7414261e930b8e831a45d922a6b1135828f254d71da31b308594a44d73e1305718f68c57d1346b85098e52c6f56171313c587d8c64660bf110794deae55962a2b05098e6ac670217890ef58261c2f0e0c27168c4e6ae46562f2b0b8e8baaa4357231105ae4faae6ec20aea9755cb2ac171226ab93b08580c7d961e5d0bf58561c2f392cab86008210449570aeb0ff585bac10361ddb04e38fc2a5e570a131df987a4c2fe21fc710a18772246570a1305f8877243b360b9b0b75827ac16761fc7065d876146c571e930bd182d12745739490f584a8ae18020a130ae48766c2f36085b0b75877ac10360aeb05038341c2d0e1fc70bc385f1c10821e930b8e879742f3a0ae318e585f8c174608cc98e5c2b8c3cea086c9f65c300417d61fdb0420820e415712acb85ae828f443e60c4705238591c3c8e171d0b75827ac3bd6081b0ecd8761c3d0e165b0ff587724532615c89ea5ccf442d152d4b856e8237c521a0c569ca5c2d743bba278b10f98768c2e3a3a4b182985f8a74972e0b1b308594c78321e2704938549c2dd609eb0ef58316c2d8e0b9b19898842c3b91278b8be48284c2e263c53046987d4c3daa1e7b0abd877ac1036179b04238772417521e5c9b45c77ac4d1717db0b238c42a55171ed51945c29ec3cf616eb0ef58311c5215248b857587fac2dd6081b0eed8fc2e3c8e2d729785c3004138e1dc70be385bac3bd6081b057587c6c10b6084118e882ec2521717db1885c771c5ae5210b8ae48a98c13c52e0b86008271c2f8e16eb040d82bac2d8e085b04208572417121d8904f14a02e2fd61fdb055c4802e14061fe304fe8271c2dd609469df9c2d7414261e9310f987f1c184e1ddd0b75877ac118e277498f9c2a84176121f386008284c3d261fc704138309c2dd609eb0ef58766c3d8e15eb19c08eb0c2b923ec304f1483ce3b923f738ecd87e6c10b616eb0bf58206c188e1fdb0be38b5ce16ba32c11f2187f8c157216fd051e485ce13820bb49f39c768c120608129b39c2bf42c19267386218248c5d1209789939c841412452273849183234541209aa9a39c793413bd24738b2882ac270e71f1b0f1d879ec1762177905fc87b526f673b75159949ece160639889dd9c284c2f0e0c271048879727b672d110ecb4b6ce188615969ad9c30043b121ea1060285c5263670a130ecd85e6c638216eb0ef582b4c3f8e2a4c9959c30046e662e5114ee877ac2d36179b1ee98772455260c81141e824226e6717c90ed4821a46f692b338be48284c19522e5114ee8316c4da21deb0bf185bac2f361f070ec3877243aba08530b1682272646717c913e9877ac4bc60ba90a8e877241736085b04f58206c198e17c7173649f4e2f360ac70ee387724562617e29ee9c300416ba0a130af585e6c158e1dc71d61821043b9217e30eee8314c71c52ad38be48c34c3bd6179b0ae4833a415d21ed514ba8797261a717c90f3d85e1c3daa09e90f2e49d4e1886165110c44ad4e2f9232911529877ac2f363edd0ae4833a43daa167b0abd827ac103608870423822743cb92a538509879ec184e26cc9e29c5f24758633630ef587724175225e29829c5f24138e1dc70be385bac3bd6081b05758316c2d0e1787042d877242b920ba914c9ca98c443131938f118c60c4706340d15d08ff124d2709a314564ea4e3fda1f929549c5f243b921e450bf18271c2dd60aeb062d8d234195130938ece87eb43f9a1e5c9789c5bac13d61d870f4388862562717f10b314cc4e3b9235130ae44f44e691a0bf106544d44e2f923a6319c04e44e15da08be9489c77ac3cf60c2713a44f84e142617131a8c4d84e6ec2155c9309c26243b123c629509c25641081321384008dad43d621e390b588550418a23f349409c77ac2bd6368c9009c30042f921ea10f44832a417521da912f1877ac2fb616471af1ccb04157125e38509879ec2f0e0c270f6a8aa443cb92ee3858d8d4744dc716eb06238cb0255c708010bb085fd43e8215389671c772454c615c89271c580c3fc538e3840487fc42cc530e3860085f2419521e490ef88266c43da084095b1c56a41761336385ae8766c10b616eb040d8311c2f8e22c294b1c2d7415d61feb0b758206c138e1e4711614e98e131220229531c30042f920b8914114f18e404608409631c30042f920a131b9187934534608410f4482e2419520ba90ed4879743daa23a3856985e727b47085b16518206c140617c70ff14a68e2f920a130ee48572410121df10654833a415d21ed50f2e8f28e14a6089c9651c2d743b36085b0b758206c188e17c7051e8240c3fc537238be48cad45d853b2385ae82bac3fd616eb040d8271c3c8e3a650ff14e48e3a9a3b809491c771c75860a030ff14f88e180217c90fe38309c2c4e16eb0ef58206c3b3615eb04ad877242b92282384208562440471df106544ff0e180209c705e385f1c2dd617eb040d82bac188e1fdb042d8210442ba15c10ee44c70e6d6a093890e1c59443d613ec385c4821025d871dc91f8882ea45ca13ac385ae8591c3b8e22c3851e87f8c117a17e29a61c5bac188d24c38f0e87cd43aba1d8705c385bac13d61dfb0ffd8adc276870c1905584ad0e16ba17db0b238771c7c8632c1051e85b8c3fc5294384e2822542d8921438b758766a7c870b5d10ae8cb042b7a08129d21c2384183208c89921c74941189224398488797278871fff0b0e82f342e6924438f2982c4a70871e6b05894a10e100239491a06875043d612f838619824cc146615330f558b554124523838619824cc146615330f55879ac7505298385198c6226307094b0ea5828cc2a660a6b0ad58ea0e60d21e229541c7f041101328384008a20c2eea0a2104408543414820c8c9441c20043dea1e410440820843f820c210abe8f40c2ec62d2d06564f40e5c061df91f0a823143d72241d04bc82e143e1a1f929701c2f2417ca1de50b1487ae42aa209789101c29042c8215789601c96045da215c89201c242c2af138038fb4858a25007) (ReplayFast.packedGroup 6 0x39b78eed8271c636f164716b9486de7a2617c89f5bc5f247dba17f1065449ade10e630950b9982d0c17561e229e5bc7c142d0a17169a5bc2a743fa21f689c5bcae5c3bd6179b0ee38de5a7e6f3f73181b857226e6f157305b9828cc2a661eab05958d0f27a6f0b430aee4b4de3e0a0cce9a9bc5f94158925378ef5857ac7c9929378b0a87f12626f179b0f7d8c15a7c6f17c905098596c2f0e0c2706548ad243cb922378b758271a786f17c910a48fc443b3a171d06544a0de6cb60cb0981bc5f24131221d115a14bf5e2be6098b0b6c8231277af092d0ad68272267af0b0d05a648f5e2a1a22729eebc300416ba15eb0bed87bec2c8e0a3d1d3a8780c3c1a16750f7e8210417820cb8996bc555c69ae38d705ca8bc5a69af08c90eca82b2271af0a730f39825cc146615330e99854ac2b560b4b19394ad5e2f923c17050948d5e2d0a3c071f534b55e2e223a969aabc2d74562e1feb1d918206c2dc639149f2bc30042f923da314918ec8c3bd615c90ee48596c2fe20809122bc32a43d120840942bc59d410813057958b877242b9217f11d934de5e3b9217f1141e4ee5e6dce081295cbc5f241426165b0bc38309c7e22155d048e85474682d3197958b8ea5a432f0c130fff82ab4195a095304ce4ea5e2f9232b5109a8945c3b9215c90ef58596c2f0e3f110aae82ea415d20ca8978bc215460d20a6b17b88eeb2562f3d1706004cc5e2aba0b1d14c44f45e2fc21e1104204d45e3bd625178b238771c6bcd29178be48284c188e16470b75877ac3b0e165b06138fc442aba3c17858e87474682f209106544905e108609789c0bc7d641101281786098744c2bce1eb71e248c46464e127e786008cc543bc20a11042048f9e775231a49ef3c220419b215dc9af3c2d746dce2923040987834121a0afd04de828f26dcf3a6505ae49b9e10020c610eb08220265cf08010f958fd942e660c610eb08939271cf0b5d050985b8c19c63f67851e8768c3d2537678f17876bc13e231ac95b3c7bc411013367860c8e6c42d913d67860082d743fb217d91cb3ca84c1479296785ae859643cb222069f33c5f2453ba2e510ef5857ac2f361dc90ae48a0f45b4e32b314338d2345eb928678be48284c19520c5b052d85bac13d61d870f4385574175a1f530bce4b69e3daa3b7515664969e132e0c4d0acb4a69e5e820c0098d3cc41c3da921a785bc87b527d4f154d17288b00c6b922dd114094aa9e2f921d4d1c918d72458061deb0af585e6c6d1a309d058d8edd47ca12f278bda82ab26e4f0a3f05268255a764f0c010be4820247dba084106548268418b60c0d0b75828b4795921278509822744f192e278be48284c778e21871303832a418b60a5b04ad85bac13d6081b053d8761c3d0e16270f6a87454620e308c9de3c5f2416ba0a1304e18f51c15d20ce904748831c4b0e1e5d0ec382e1c2dd609eb0575830ec12760b470edd8d23413721ff904f28281419fa171305614831e16ba0a1304e187b5456a60a7b0b8985bac187635ec9ea3c30042f9209c306548316c14b61e5b0b75827ac2fd61ddb053d87c1c3b0e151b04cd854ec10f61e870ba3858ec137233870f6a858543a2a1e4905508d6cc4f360ac299c3c284c14aa2a071c6d8aaa43cb925879e838a81c691a32810f834861e14260c0911438fb747e0e1deb052982eec13c922878be4832a418b60a5b0b75827ac2b761d870f4389c1a7e0f17c905748890c7db9270785098302413ca1713048e888627a0f0a1305298a81c13ca0a87040d85eea620f23a305094841e2a2a3b3d0f6a8a81c3cb9260795a98247455a52a079e518284a640f165113394881e7d960a3c9e03c5f243c522a3a9a03c2d743e7a1ebd0b5c4a01e17920c130589859ac2ad61e330b9985bcc3ee6380299fdc793459f60c4705238591c3c8e16eb04f5877ac10361d9b053d87c1c3b0e1e870b2d87fac3b922c630ae44b3ee60f61d9b05cd85e6c3f36085b1ed185bac13d61deb0bf58206c2d0e1fc70ead82dec3cf6178704fd85f1c5cf61ed5159d877c464f52e7b8be48284c10d21ee51fe48797264f717c9050982ea43b521e5d12f187d4c77363e12983dc5f2416ba1dc90ae4877c4175217f10ed48e52c147a0a031f5d85bac3af60afb04e382ed46ce61fe29f5dc300414260aeb062d85a1c54c608410f508268461761e5d0bce8334c3ea6200a985dc2e1c2f0e09eb0ef582dec3df60bb50b064acee18020b5d05098295411a61e931f39828f443560afd050182e8c10a6160d10b9831a2747717a30f494a8ee2f920a13190d876a410d208e50f72877243b360b9b0bcd87e6c10b616eb04f5877ac2fd6081b05038311c3f8e1d5b05bd8781c198e17870fed85f1c3d262cdb05098e8243cba1f531ed1822fa79b7094d06384b36e3ffe28db1026854fa71b7253d06004a36e199a3f5b1d044836e197a08129fadc284c6e661e5d0fa988d6c117e255d05ae48d6e5ae6345a9eadc573c400a0c569aadc30042a9a0bb10ada832042e61215b846987a4a7cb70c430b288b16a6cb7093705e48cc2410621628992dc304c162632091da64b16e5d320ab09a2dc5fc46279245b8fe38f88c2dd60b89102dc766c2b913f9b84e187b4411a20b4c93cdc2f644f013b9b85ae82b8c5c162e9b051e4f66e188e16470f2385bac3bd6081b0ecd8596c3fd62ce2974dc768c749617e2934dccc6c4a36211b170d8bc6c56623d1a964dc23043e6608b30519878cc2ae60bb31d154fc6e4d562aca978dc239c14da0ce6938dc300410823fc312454cc6e2b7e0a6d053f4f46e2d9e0a6d05674d46e3c6615b2928dc27bc14da1dee948dc2bac5e261eea908dc21fc14da1ebe970dc2e5c14da1796930dc28dc3a6e0a6d0b9b4c86e117e2beb1d044f06e3be21dc9042d8206c2f8e1df10ee48766c3f3616eb0bf58311c3fb62d7295f5c300468d60c810ef8877243b360b9b0bcd8216c2dd609eb0ef58206c12361687062387f1c3ab609270f8d879ec180e17870be387b546366296b0be48284c2e26278b0fb1874544bc6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1616a020d7e04b6020cf6afc0c2cfcdf030c9f045f85a3c8d015781bc408327cc502168f25c082cfccd014b818be48284c192617ff041982bb44bba09c70ae38771c2f8e16eb04f5877ac10360aeb062d82a6c110e1e7b0bc38216c53461dc91785886dc2b520908b340c22fc8d03083305768a5bc651627b71255944046e7d6281860085f243b0215910ec885f9c182e1617041982bb4a8017881840096c0415ee163506828310c65be09230f7a87aac14420a33258087d2c148223d6a380c30047fee0b5cad80cb1c41a0a25dea580c200415c22215044058c061a0a257ea180c7db4613d7d018b1a85fd412960b4b0519874cc1866157304b98affab20317c905098219418ca1ed4a880c5f2414261eed04f685b9c3b1e099f0ebf85dfc3f2e1e5d0ec385e1c2dd61deb0575897344d1562018b649e0043d917c01860085f242b921dc914d18f5baa8030bb112c889a2a880315d9149b5e00610020bc9067885bc44ae17001848e82e8c165960018b238cb0470dd3fff8a888fdcc139137ff94b7892ac4f6e2f3e95ffccdfc2d9133ff8be48596c14761d3b0f3d8321c130e17870fa38cbfc4dfe2eff86548dbfe2a2a3b3c937fc5f243c520ae518d34cbfe142621770f2e85c4c3a2a382f044e4e3fe11c6159d0bd64c3fe2bd637691c9f4fdfe10020bc90644885c24eff2e7104404edfe180e0b4d15cb4cdfe10020bc90f6482bc45f8a257092bfc20044bbe247f1834829ac3cd60a330a998252c165617f505fa878d4126a2c7f8aee831d41101247f84008cb7c2fea0bf50f1a824d411020c750aee854ac14661eab191448efe106608be9edfc20042e0a25df15d089afc65be363f0bfa82fd4126a36bf8490822024d7f08551834829ac2ad60a330b99876cc12961f730f5882fd414a2085111084fcfe2c6a17f4979fcca2c6e7f1deb064385e1c180217c91f268d77c780e15c914d18915a727f0aeb0ff585bac103609c70f2389b7a6c7f33df1ca4855cc16e60a330a998252c3d560b2b1939490fe10aa30690535879ac146615330ed9824cc574216b09defc271c3c8e2e5e99efcaa7c2d6123df8be48284c3c3a2a6e9aefc2bb47ee525df97c187e0c182609331d4a88e0c2a660b431c2149b7e2eda32c115b74ab7e42de1fe2996fc304c12961d4b18c1828cc2a66152b0535856ac12460b830fc18a00a6ebf2a81061949d7e180217c91fcf874543daa0ae50654874c4767a15e905d88a5dc16f222b09f2fceecc19512e5f996089dba6cbf17c9056887ec43a621d0d065482b94163a0c690eae85e343b1a16430416876d27f3f17c9050987a4c739a16e50a8a8f63c1951239f8ace8745411c616d29acfcbb8c4519259f85ae8f75c16061dbd04864867e3bd62e510f148b8bc75ed269f8fc189adc16252a9f8ed985ecc10e62e990519854cc2e66152b14824a27e151216c8984fcfadc3b91209f8ad28ea5a7e3f08ed178fc9f9c426a351712c04ec7e3b6617b30439828cc2a6617330a9585fcc17563d34948fc7574623f2b570aae4847e180209e10408821026c3f0ca50b5287f3a743f15dd1ef78248c3c460843160fc2f24182615dd05a1859f412720bf30bf9828cc2a660a6b042582c4c174a17a5062a4f7be10021eab0ad5828cc2a660c330bf9824e42a720cd91c124dbbe2f0615991ca84ebbe12461e230bc18aa8245df08010a9587cac1466173305f98252c166609391fb7c2fd455c633649bb7cebdc1951276f8ff18edbe5ade081295b7c7f8c42de081291b7c310c11193d6f8bf88915a5adf0b5d05098238c15c63f6694b7c57ac7c9a268a90b7c2d7414261fa305d1899be147a1f630f494a9be3cba1d9d0ace832a43d26204d05d18f74270df0b5d0b238771c3fc6081305718ab026f5f0c8915b349ebe18322dc09dd7cc054575f25cd10974cebe10020bc9058082a443d2215e70ff38759c188609790f058242c14661e330a95826ac70f209229157c304c2bfa38790ff1854ac165609c705e3828cc2a6616eb0bf58782c18161e6b062387f6c3d720b1310ae87a644da9392f90178765c7c5e155e9097cda2c77013e2f8ea68b8be2f922135128b877ac3cf609870bc38fc442aba08690ace8c69a705f0ae50f6a4a0be71b60ae504dc480be6f9e3dce9fe7c7a5c3a9a171e9be7c98243b2d27cf84e382f1c2dd617eb06238813a7b9f3af70ef5857ac2e7609bb0f7d8591c3b8e26cf1ba78945c132d26cf860082d742faa1fd50f4b8eaa42e3d2ccf85098ca2c3daa1ee50f4987f1c576e0c269fa7c342469ad2f4f97b0875726e9f0c0105ae8284c5d3a2a6d1efb87a4c2e3a1ee50eae8761c170e1f870b75827ac2fd61d5b04938226c18d22a6b04388bb244ed20a3d0550830e42b0a304f8b7182892409f1fdb1fc7ccb04461e215d13c7cf59c15713b8f8f958d4942e66238f85998b1c27b1f0c0104688ec3a6b1f175314c78bdc42ed5298f840082f242ea61f6b0475833ac3c6615330b99858cc3ae6088b0ec587bcc2c5217090fb487b143e9235370f1087a142de208809d87ce1cc17620c5912a648c3e138e26e310874b43e18261553051887da2721f17db18db4a43e13e217cc9887c310c2c45210f860082d74142609c705e385bac2fd61fbb062387f1c3fb61e93055c85ae43dca1ed50b8a8ffde3bb20bd91cb34dfde13e2096d1dfbc5f343d92314d0fe548fde12da163e9efbc284c72522a6d0f4985c743dca1d5d0f6a8761c7d5a16eb0fdd85c5275ef3a4d05094abde5d3a35c8997bc5f241386165b0e9d87d1c19520ac30a8a8201261ef17c90b2d874ec195215150e988281276ef09c70be385bac10360aeb062d8216c59c525778ff58a72414792977977185d44176121779f1b8545473992e77849c8e9dc70792677857485e7274ef0801049c89124702d22778ab98dcdc14660b831326491de1426165b04ad877ac103627110b138e8ea6f6f16850ecb49ede18b6165b15dbc5bac3bd639b691dbc7934752d3db79be0832a25b6f21b70ee44d6de2d0a1f1692dbc7c142f9d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53b1b9989f344cb6143b185e48d7042fa2795116928e584b6a155b1aae888dc2cb630c010be482d7414264ad105b382a043d0215290e949a4c43d4d5eb18609876cc53062e98bb58c2d74705209c70b7587dec188e1d75051e822d4101952b185ae8591c3b8e29231b7385b8c64ca0812ba58c5f2414261eed04f685b9c196e1d8f04cf875fc2efe1ddf0f7b879342b4a0a5d0ec395d442f0d5731862d8596c2dd61deb057d857ac2c8e55e0b998c30042f9217810fc0855c43ae20b290edb821dc3c6e1d570f2685694656a09c8b498c5694426a32b50b8885c0c8d2215c90ee49ea443c1a1deb04c385e1c184e3f110aae8747470521dad0f498271c2b8e0bc7188387d4c2dd609eb0bf587a6c2d761f7b054d87f6c3c921d75048487bf419720a45041257f462e06080cb7e8c56944bba09c70ee385bac3bd60aeb0bc38ac5c3aba0b1d14ee54f461276153b0b75827ac3b0e0a5b04138a47aeba317b90b11557463c46092305a18f492f3a31e6b0ab5854cc2e6609330fb997d42c3a354d11d8f87ac42d6256d116928dbbc743d56d1859587cac2a66173305b982cccbea14ad1b168823dc2b4a2d56b168ca45c6dce4250be68c323c2cee1e4d0ad285c446aa954d19834829ac3cd6156b0519854cc2e661db3049987dcc81a31eb10b5897d4610020bc9062887e44766957518b75877ac15d62b17234856d46661239c10b1452d462e221f05154554d4652de328b13db8d77c49561deb0ae487724190e09870bc38b18af2a3080105e482cac3e5615330b9982dcc166616291ce082202dca3152b059587cac146615330b99829cc16e60b333100529463d6216b1062887e447e694251b5f093c42f8a30c0105ae85e6c2bb617db0b238771c721e3ac30ae4828f410261f050ade832e43d4217c5051c57e46149e6f918fff9b6442cbe38790b27877fc3a3e1eff0bff828fc3fee1edf0f52879342e22799127885b6462cbe1fff1c3c87bfccb231ff7067687b7af3230ad5160087f1c184e71918b75877ac15f67660a0c8c2d7414261fa305d1898629d2317c90b2d85e1c662e1d5ca348c7bec4a2d7a918f0e87cd43aba090d1a9485e1aa5230801060982c4c14d60a330ed99a0443d6216b10440821e43f720bd11f865a2462f922135128b877ac2cb617870aae856743b3a376ea788c7934522e68e125f0877ac3df679e0ad88c2d7414260a0706838311c3f8e08cd051e8b5bc3f5a1da315145d446142608130ff182e8c7f9179118be48284c2b3a1d9d0f49832a417462caca088c5ad43c597e118575857ac3fd629630b75877ac103609c706138791c76dd6a119c3c820041792152b0595828cc2a661db3340882dcc3d6216b11db28220288231e9320088f9cc147968118ed989eba90231e1d17a789b7aa0231e1d0f9a878b280230a130be98774c3d256fe1840087b242d9278010b108cd342ae57be184b6859b416bd6be1a0f092f862bd63d090ef58596c184e2b571f885778619821e08b6f0c7cd442ea24c2baf0c2a945b6d55e185ae907844f6679e1860082d74121a1e0d045a832d4c3c32857051e5078694c20c00bf70cac5c3c9a15eb0ef59a382edc317c90b2d8f97acdc30bc904fa8752c169615330e9985ecc12e61eb10f6485aa499c239c4b670c5b8c64c94ce185ae8e1bc15c60a9f051e827c410c60a2eb470c596c2f0e0c27188f8fc42c1c30c010be4822fc52de35df194589edc3bd615c90ee487c6c190e178714d189c6c3d120aa115b1832a2fac31d4d157b8aa9adac30a130bc38309c61195561864687aa4143945619dc09e5863bd659618f7d9d982d2c30bc90ab9875cc14661e330ed9829cc2b6616b1305085b22ecc3259f1ea6559863ec60a3cb330c20743f25466186218594419195a618fc185fb411194a618ff082444108152618519832aac4c30c430b2887ac442120c8cb630c560c2c454c61987f8f932e8c31f99120e5518610b21f652a505118614661db310e15618676463da316db5218675ee2e50b830c7464662a3196b030c761c2f0e16eb0ef58316c9f43179b21805de8610020bc90b5887ac410a20a511d9a5ae86179235c11a7087ac2a7431d4d0ecb58e864dce09392d50854e2bb4317770efb85fdc3fee16770eab8545c16321d4d1f8f5a6863a9a2f1ea4d0c2bac2bd61feb0b75877ac103609c706138791c6dce3b230409885bc5ade33fead50c20042d921ec90a9082d04110162a18fff8783c3ade65210bf75b286113e0a8f29905d2865d321eb0aa50c57642c2a1ed5053d879ec2dd61deb062385f6c604160a184b4878c281430a0f054485b2452864f2199e8829caee430c5b0b2d8256c2dd61deb040d8271c2c8e1627136f54c86ca423a08b190cf5c43d5543218ecd8256c86015d2184ca8c72460d14d218400830cc2a562c7eb290c58e42dde6920bc90caed419755921987f89732d24309372890524862e0a08e1196b5448610023dbf318082e843dde62c10f0285a143e0a3cb712ef891645b66396113129a08460d20a6b04b5828cc3a66094b0b6587aac19960a231550854343c6a4f40b410ccb7c12461eab04d5876ac14661e330e998202c1616098b0fa58572c10561e2b0455821ac12161ecb05b58312ce3826dc10b1a92702db83174d24e0878d49d822aa10aee87c54102a3283192d527062a1a4ac0b8e0c2004112a1695276087bd414422203258053b0610021e35049a8c39455424b01056c87f043bf14ac1840087bd4ae822272b160da304122e0a570f2b8229c3d2e0b17045f82694b60215170e8c91a02d1830b190a9b9ad043f2a25df1638833dc3d4a0c9f23a053d06191a1ef52ba0c290414424b00a3a0d8a04167e1f3f37c05ad06c6821ea504d296c043fed634185ae8284caf027241041e830f411460ca306498305c2ffe08330bb685f8c138e15c70ee385f1c2dd609eb0ef58206c15d60c5b0443879ec2f0e085b3e0096c042fed7241860085f2480821d8105c0856443b2208a90bf382ec416361f1b0b75877ac188e1fc70ee38b0044dbe) (ReplayFast.packedGroup 6 0x5059840082804188244990aaf57e662d0a09a51dd78cb042c8e1e470ef58206c77021feb12e652e662e0609a50ff154e662ae61e730bf98c9c4c7415d998f55856ac146615330ab9879ccfb1145999b739e782f3330b5d0fd8874c4bcd21d0d28ccc76d42d7a178ca0ccc5bf417c57e999b2f874c4137215e90ffc857642c916699a40492f843bd625cd04d289a2a9533629919565ca66134a2a8aa94cc3344532162998ffd90a665b421d5cbe4cc54ac16560a330a99829cc16e62808b24cc7bec8d114499840091c64132a08551834829ac14660a730f058252c3d920b4104a085d042fea1fc30abc51c662d0a23bf2d8cc2cfc3ece6919208c82c34aa526d18a18cc771c90217d19948b8cb04775d6d198a9b87bbc193e1f3f0b47824fc2c7e6a19045f5a4662a6e093f0f7798462a2337e19057758466bc32411984ef9f866189a6ca0af0cc2c34193e1f3f0b479a064199e08bf3874858fcd4331e1d0bb692f844b9a62198be48757453e21d870fc385bac2fd60c5b044d821c418e209311d385a0663ef25ee93cc48d2b453da1deb0af5966247e9a0b1b0b758316cb7d2163f0bb6822fab7d31ef10e9a822fc3d9278490539859cc3ce609730f1f828cc3c6615330e998fd94136615730b55829ac116615ab05a5828c480521df4af74d3ba491d2163ea774c30042f921e1d045f85db497c253d10eae821043b0e1f87065087c842dd617eb062d830ec11361fb105688334413720ca90a8a87fe291d350e9045f5c3a6aa526dc8a874c2004106609a5060885784fa52686928d4945247eca08810644821d42d920a730f39825cc146615330e99832cc136615730415878ac109615ab05a5877d4146a15350aee9d1a4d4d20a692fc4979a62f920aeb0af585bac3bd617fb0b2d82fecbf920ca8b534c2f2418261fff0b14858c42e421e7d0b568267416a62708ba34c2f247f4a2aa10fe48308c10862870b434c32543d2a0be90ff48c9c468c215730eb982dcc2ee61f730519878cc2a661d330b9987acc14e61e0b05258252c2f960a2b0b85830ac12561f6b0ee582cac1416156b0ea89caa42a92484928d4c5a3c180208410575857ac2dd61deb0ec38271c2cb60c272554859fc3ada25dca554de1243c7d72a9840087ffc446234d70fa687a743a4215210efa82fd42a6a6f290f5c85a3c18020841057587fac2dd6081b04e38791c9e516f29955089fc29e530c13120b825e416263c430ae185d4c3d461e630bf182f8c3ada167f19605f4a610020a010f78874d4bc5255298ff48c9c42ae60b730519854cc14e6094b0be5828ac12661dcb25e4578a63d922fc536e4829cc2ce61e7304b9828cc3c6615330e99826cc2ae6080b05858592c2b96152b0b55829ac1166090b0fe5858ac3f5615ab05a5828c43bea57492014c7ed49f9215dcafe4c2c743a1a2328a7e4c2f24182617991ca685e0c11820c230f289bd2297930c130fff87bc43a6a0ac91bd287d344b496dc98400828043de21d3517e287b2414e616730f39825cc14661e330a99874cc1366080b05858592c2b96152b05358242c3f96162b0fd5856ac16961df505e48304c3ffe70c9053a87d34ae920a7d0be68773418620c230ac987f242c3970c98fda8fe942bba1d650f2885e6478016f498aa98754c5b521628aba4c2f2418260a750fa685d7414fa097d0be6877341846159313168568c3d520b9912405d5262bd617db0b238857465824701055c5a526100209790aa0859e2a2930c330499828cc2a660a7305b99f6229c9309df06269f404ca4208550bca8a05ab493080105e48215460d20a6b0f35855ac146615330b99829cc12661f730f64981242d9178498be48284c3ada3fcca424c21d4432e1ecd0efa581263de20af112b85fe267efe16c8afc4c5a3c4b996f898f35855ac146615330b99829cc12661f7331005ae26161a0c4d0bb399482a71309b90ffc58e262c9a0a4d04af5f62664e223e6aec4c5f241426165b0bc3880843dda09ed052e5e626575a0cceacc4dca247d5a3f4d3a8489c72a3130a130ae4885243b36179b0ace85bac3bd61e93062d8f0da8d131e1d0eae8761c2dd60c4736f05ca267e9a2a2d174e8b74285130cd10fa88c802b9130a3306198e6c2991317c90509902243dda09ed384492bc42cba08d534045c2262daa1f5534048297281136f090faa987c440416f09a18482d729e131d190f5285722ae131d0f0ec787e3c189e0c8f0b3b8203c90121ea50f82899b2861348092804877ac3c060b0314245d426163a1d5caa84c55cc16e61f730519854cc2e661eab0595855acece16109b7048e524c3a17e098aa08788411016e098ab982dcc3ee60a330a9985ccc17e61eab049982cac2ad66208a904c220c6e29620998348788c124639d5149a8c70a98134a513ce895b44bea20a3317c187aace8e16809bcb085e1a90130c2728f85c0264aee0840a804d3c4497c22c010fe38309c2dd61deb057d8591cf3c167f1860082d74eee20ba13f7885f543faa1e67061b85dbc133e179f052f87c7c2eee1e4d0e8c917c6181a0afb0f7d85bac3bd61fc728f8cb004d1c161f1862d9c6442cb57ef18ffb87dfc2c2e0a770b27877fc3a3e17ff2478828fab5e34be120785abc62b420ab8a578c5f2414261eed04f68763c3afe177f0eef879743c9a1d870bc385bac3bd60aeb062393dc291e31d190f2692f843d4a40f1bcc89a384522e1deb27b8c7becabc177718aff9cdc2aee31eab05d5828cc2e66157304398e52494a173718ffb8797c2c2e0a770e8c995c446aa30791098857f4a2e16571840c8e52465f20b730afe854cc165651718fbf9be42c2e308333a5887bbcace15e71955085be42a7a202cbb38dd1c41245567185ae909c4107a0c3d060b821dc187e17f70f2687464dfa142719a3982cfca8e15c71840082204442a1ee0ba38d56c418255471860082d74cf6217d50fea8799c186e1f1f0bbb87464d1c21deb0f7d85c4418194fb1909890ec42d6157b1aae897ac2cf6353b10e8c8755c2cee08f70f5395cc44041))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f7904408322469ad556591df824fcecca09490fb39f994117e0aed25f08327c423e2356bf32c300416ba0a991f4e8593aeccb6665067b5599614862cacb332c74942e4a1685393256996180208a1065085892e4cb446521328327c80894265860085f243b020b810ac8876442c2e55450fd8511963ece08bf049785db43ada0c9f0b4790e94d44a73a50608897349c4a0aeb0f7582c742dd609eb0ec387a1c620e095cb9d2cd67ca7b27b85271250e962f9261a52cd28973415d615eb0b75877ac14f6165b16a4566962f92359f29ec9ee14e04a0ca8b0d2c5f243c5246a5246c8d67c11d253d939928ec24984946a58509830444b9a0aeb0f75857ac2dd609eb0ef582c6c2ab61ddb053d875ec2ff61d8704e387aec2e8e0b27061387b5419ca1f6538e29e0943d261fb105ce874c42f5e0b5d04e18338c2da61625067e85b0ae64b17c927129c094944a0ca90574823a491b225cd0575857ac2dd61deb058d8556c3bb60a7b0ebd85fec3b0e09c7177a9c7143da94e25860082954d44a24350af0923642d4269f8b512c78542f5d4a258be49c09419524c250b75829ec3daa0ce53c125309615d6175b0fe399c144b9a2fc8bc12c2c6c19b61ddb04e39ef12e04b0c5b0b2d85bac3bd60cdb0eed829ec138e15eb0b2387b544b9a79c4bde2c300446a20a130f75857ac3fd609eb0ef58206c3eb60c270f2387a4c173a15e904d89e7169df2215d1960908e4660171c586008284cf58a08410f75857ac13d61deb04cd8309c14926ac50f495eb1618020aa11b685ab16180217c904e182ba411d208710450821043dd615eb0ff5827ac3bd6081b04cd87d6c2a76174705938596c14760bfb0f2385924fd3232c1067182f8c2da616450b6187f643e716b45851287f142bc61de3052a87ce4f2421d44aea2c7d9c2a6e7e44a6a2c77143da975458ad282722aa8b0b1b0f8d8226c2dd61deb0bf58311c3f8e1dc70fc38fbb2828b09a516b95f9161a0a093f11df959129c8b17f106345d9163d420a38ab22d9114e48a3913064f98112b48b1511132e5a916423e2ce2a522c97742ffd72458be48284c10ca0c650e8785dbc143e091f0e8f82bb4888964458f7792112888b168504d287b545b9a7298a422c327cc08a5185067b581162d0a40458b4782cfc3e7e6699045f53e163b0e1f870b7585fac11366f04bdc2c334418e20b1b0b8d85bac13d61dfb05bd87fec3a1a0b5d058e83344a3322328b2c2c5a9c15da0a16bcc2c31dc15da1556b4c2c2bb419ed4985b2908277ae30b73f9047b546162dde5e84b0c2c2d74188e09472c1c57a16151e4e84b742cfb242cf14e858e9f95a12ed0b6321051155a162ece173f2a4251a16100251493e4282204191208750556820ace8720c2abe42c7bc43a6a17cd1dfb890242f955485bd82822fac90b0c010be48284c15d60c5b0bad87f1cce0a0841065487a4c10922c60b782c21c418e277058fa883344ce0b0c011e8e85f22f60b176d0eb6824dcaa094b0584008252c2a960a330f19830cc3f9608810f78874d43b995505844f926e41742168506009f01417ae1d0f0bb78287c123e08ef35c48269415de5901053d879ec12f616eb0ef585fac15d60c470bed8226cf3724078be02c54dc193e7fb929fc8557ca80b6b8904ef5901610020bc90535859ac3cd6156b0519878cc2a66173305398562c19161f73066487bc415e209f11d0a858a43d0a0c21161a5cfe6189a6520a9fcd33e419be16df04478757c134a0c01297c8320491b20c010b50824c4d3f317c91acf93be42dd60c5b0623832a480f20cd1160e53be616360cdb0eed831c42e720ab906688340c2c0633010aac54be618022789246c8d67ce3b253d90420533e658e20a6105b0830cc12660a330a99829cc16e632710f1f826942d1e0b3f2bbc57de63ee209f10657859642e8957798600858fc3e7e6579246c8d67ca7b20c71058d87c6c2dd61deb05758311c2fb608410b50901e2caf30c010be487d4419a20ad1293c821c4163616eb05758316c10820ca905348d18415e20cc9068482a24134a22c9246c85f6412dd52798600931e41082278904d287cfce3b14c79860085f242d42093106548316c2cb616eb0ef58776c2c8e1f3f203cc26946bc57fb9860085f2414261eed04f68763c3afe177f0baf825743b0e17870fc385bac3bd617eb35c48269415d60c470bed8226c3bbe35e33cdcc21c418e216a112c4526e6180217c90509902e48a721eed04f6877b4196e1d8f04cf85d7c157e17bf04ae96924a2927a39371c8761c170e3c790b75827ac189a0aeb0ffd8777c2d0a79390be0821d410821df50fa8828d43b1940b9860082f5c3a1e176f047782fbc2bde511928a4969242d0a79390be082694b2020a7b04bd85bac2fd60aeb044d821044b9a1f510638514e6167e4938bc9cc200411020c412d8c524e6a0b216850f9f8327cbc714139861d824eca7115e398a9b9e0e2dc73094b05a5828cc3a66157304b99f622f47320e51dc7568e6147a1fd91827528e63cb208630ba2548e66b620a430fc6508e616ba1ddd0b7e855642c8a0be2ba1cc28cc3c660a730eb99f622f073168f341c560e613fa0a3cb41cdc0e4b492163eb81cc557c2c7e4e490586923a4180209a5246c8d67ca7b25bd913c49c76410815bd9840085f04110251490f1f54f663ea20c71058d85c6c3e3616eb04f5877ac3bf60c470ffd8551c2fb61d0d38ac88572e3b317c905ae82bac3dd615eb0ff585bac13d61deb040d82c6c3bb615bb053d8271c2a3634ad0f23831c42e62765919608857419a216e904c982ae43daa09e50b2290664660148d9860082d7410e2359f058d85c6c3e3616eb04f5877ac15d61dfb0623876ec3ff615470bed874346582215d055c9c56410820839051e87964680e1dbd05c68563419a21d1d04f289a72e2b30c0104e187d4446620bc10ec682e343a3a0942bb2cc5f2418260a13057587bac2bd616eb04f5877ac16360a7b0a8d831c42e620b91053487ba42dd23ca9177a87b5417da1e930b328a2a44885) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3df125825d1362e0621352958907843bd66f0904868fc44107e0a3505f68a452809b0c0105ae9ae342faa1fd505cf87a5c3cbe6c8d0b8f9e754bfa16b8d8be493c34dd1a15ff0ab79b2343dbe498d0ef5879ec7e224809223a9b7542f9e2e510b0a8a132931b15eb0f7d8591c83c255e12cb0911d4dba96e8dbd4687cbce5ea4875046f859345a957a8db64697b54e51a155ea546c771cafe9728da0f09bcd48d226f090ef594754dba96c8d840082f242c9a363f15988aa7c71ae37850f5887f24738216a91d218588411021e311a8d858ca9e1b0c5704ab8225c3e2e5ed52e868265cd7121597148b920246582430d8ef58771ccfe95d0da0f095432da1b0ba105a49e8343b2d550da348884d4de1217030486877ac2b2e0a3516d98fc44d0ea0bed049187aac13560a330f1987d2c3d967474bd06ce6c411c20c330b19824cc16660a330f19854cc2e661eab0615879ac3e563c4939fa9c0343cbe171f3cea9cf52e01b7c753b389a1d43bd66bf50b238771c3c5e1daf2bfaccb04cfeb08130ff18218c2f462118b5fad1a443bd64274b9fac304c16461723062f82ffc15be1703109a9a2443c1a2f27053f517d62e7e0c13287a8220c19060b9f062b857dc2e0a0c19267a9dbd4d5ea08debb7ac5934144615ab1a06854cc60123c0cb57adcbd42bfd4af5a0f096582e5eb5ed5379a884d483c21f05128b91f542b9d4cf585d08e6c411c20c33046f828ccde121eab0bef82934144550f5baba833dac1eb331520f09bdd2feeb1d411b5f57dd6729277a0b7bad6dd43bd64691134587ddc3e0a2b310f3b56dd67e224809343a82fb411ee3dbf0fbb884d42e06090d051a8dba2eaeb547505d08765c2e0a08e11cd8830cc12660b330519854cc2e661eab0f3587cac60d24a7539ea87bec3bd64809343a8977c3e3d4a75be3a909d43bd646910aaf509d6d0ea7670be3ac7b7cde120a3f1b938977ae8eb150d11b7551d61a0a5875045f511d66e4e61d5051f561d6ff6a1d96b43ad20245dd1487595cb8318c3bd616470ee38f702ff6b0c19271a8327c8f6a2b312bdad7b54de6a155ea3dad7b54de6a206530da5aed6182663b50ae18a3d4b26963b584008304c184679b51e4087b141626167d0b6c8554cbc6979b585e48304c3e2a0be50bf29b8d42c5161b5ab9a828cc186615730a95829ac60d240b5395a98ad4f56b62012d5ac79ccd56b15330bd992942e56b2efd1c6b8affac56b0b5d0f178257c522e48091960877ac3b8e1fe304099204410c61d5f051e82b8c16be5d993b38502d6182677a1134f8ba62de6b17c920f08867cb2c15735840082f243b660a730f5885ac43d9216c90b54825042c4209691a30574d614e61e730519854cc2ae617b33bd0514d610c679358bd1899bab26b0bc9060983154790209650589858a4153a358eaf1ac2c842d596e359d4982c4a9c6b6035351a8b4daac6b1eab05d5828cc2e66087325285a8d618020b5d15989e0d42faa1fd50b8f82ce4101a76d50f7d829343bd648090f8f5e0d6906a4be120f08557a906b5ed520f098e24eda96035969b8acc4f7aa76d5052698e243e3e2135128b91f563bd651d4bdead20243bd61efb38ea9cf5618020b5d0bea87f54181a171eaeeac7c142e9d6dd58f828233c149a0c430b289d2828bab6f8905355e7562e060afb0f7d8f15413f571d5928b8557aa3ab48093f6a5875672c2213135d05fb565dd276d4af6ac7fac72aa3014a76adc454679976d5909888d52adab1f313bca85a3cb5a97ad5904f822fab5ab0c0105ae9ad542faa1fd51fe785c7c2d0a0b111e945b3562f921d1106068f4a415f616fb0f7d827ec2eaa0a850b75827ac3bd617eb062d87f1c2c361f1b0bc38fc443f36155d0ee482ea464d16b55bc2a85d54f8aa1d4d3eaa58d563f06156513495f55616220c0105ae8e48c3bd615eb0bed87bec2c8e725534aac24343c1a415505e0876f4c3c14155860095954117215a1042053956100216411d0a5595616ba725504868783411720ab50f7e828f2e4ab27b305ae549562aba091d15145095615126404be2ac26943dbd5c5585719f842d8ab1f4f04af82214cb295455b4d08557ac8ab17c91c97832a2f0ab5f950aaf561562bd61deb24308b9443a2a324cb02acae5c3bd615eb189b57e563a9a6f958b4282c448ac1779585ba85cfcf62967958aa6920228f2b0aeb0af587fac2dd61deb040d8271c184e1e4719608204c71ce1fe2a6cac31347e7d75958b6493c84158965958aa692f84b3117995860085f24142639cd1c3682b94c52a0ca906698330c3a62296305d8857a42ea21f8904205ea5615da176d0eb682fdc14fe46850adf58a562f921f1b0b2d879ec61ee0ca90e9885454434e0bb0a24ac55346959789592e69648415d615eb0ff5856fc2dd61deb040d91a14138e0c270f23829fc65821d6d13b75ec563a7e4514ad8ac59e4d2921f98a58ac7aac2b560a330a99830cca7317d158b4282bb42a224e1523405d456112a169534a48c3928a2b47e51d045e45618020b5d0f2c85964e01171158bc58212c146615330619855cc3ce66200a70ac30042f9224ab13db8fdcc780e15c9065487a2411d208410fa895002842b15eb3e0ac5f6c2c8e57e4b60ac2d7414261fe304098314c71ce1e93240a95982d02b0ac10fa25205616ba1ddd0ade828e43e714015a00887b52ffcb1d390ebc87fe2dfcb1f1b0b2d8309c7f3d57e5855c91c042d7147e5858c9cf94109a154d0bb392612e7cb4de52a0254f962bd617db0b238d78c7ace215cb6f2c58544d514de5aea2878942a6e7764b2f2c7b5cb3ca0ad6bcf2c2bb47ffd59e5a072877ac3cf60c27367293b941a061e59251c9e4842d714ee585ae828f4188e0a470b75827ac11761ebb2172830943daa0ce5108c50b9614260a55048a8d8aad9cb0a130fec85b8c2c060a250b5d85bac3bb609c70f9c82f8c2f46164513a45039616ba0abb04dd8591c94725a38bbb2c7bbc167e1f3f2ab251d9610020c013eb2821042f8217d90440828943de23f4ebeb2c20041882) (ReplayFast.packedGroup 6 0x687dab6a97bb41292173f3a0e8327c2d1e7bbcafdec223cc2e267f10b8895c22af7b1f1f0b8891ef63c9a45f0bdded10f43a7e0d052e9e824dc8d7a16ef0ecb9f6f6ceda5dbd92ef926f410aa30690535855ac146617330ed987dccef4149bd860996ab4729261bd8ab987dcc44ee0a330b9987aac2ad6315cab5ec7a942e22433ca35ec2e842c7216ef0f529c2b4ceda0b0d219e942f4132a08551834829ac12d60a330e998782c3d560a0b062185944a4ba21aca85ec200417921f050667884c472c2262506218594472923aef0558826ac3f821fd10f19971c498ba1628a19ecdffc117d7d3d8621879e2ba7b453d0ecb5b4f63b2a1525241e5d4f6172a0855396e9f0f28a7b08013d1e821842ac209370440830cc12660b330519854cc2e661eab0f3587cac2dde463d98349d9c2f47b09370b779a8f6f87a2a9f1b1f9977472924c090f585f0f610aa30690535879ac146615330499960f2887b621d36ee98b72b07b1db304a596b72907b080127d88d8fc553e5add04a58752c2e9631830519854cc2e6615f30a95856ac3fe609232eee85d74167a1e390f1082762bbbb313519095b7763d4a4add045f5d776147e4be11f2659776100215730eb982dcc3ee60a330f19854cc2e66094b0f558792c1656156b05fa89f143c460a7d0490829d2b5bb17f536f682fd295bb5ed51f265cb763ede22ef3fae58b763d4a729d2e6e5f376cb3a1dc8ae6ed9574103e44dd0586928b4413e151ea26ec33bc522e48090ef585e6c2db617db0ee39b5743b917f5d938a96d7418660a3305f98252c2a720bf50acc9cf32b6bb080122f6822042fe61ff30a9985ccc2f66174b17ba5b576cb3a151ea6aec78747d6e27cd0eae59576953a595d3d6a8237ab2bb09370ecb92e74161a6c5d04ca8215460d20a6b05198782c3d5608bf18cb8dffc3e0a0c430b288f96cf8ba1f4ea92ec310c2ca23e5b3e2ec25e42df20a22b62ed5174117d4c5d8b20875944805545d85e48c65c6ffe1f050fa78e5847292619d1f2d8759444e9405d9f338295449995f9d8619824cc16662f830519854cc2e661eab0f3587cace8e14b9da9ce9eb5412bd539d948b920243bd6179b0b6d85f6c3b8e1dc9045f99676658208130ff19bfb4f8a208630fb1891dcebc1619d840082c34b55a25df1bff87c147cb632070fa787f042df208810b2089d4a953b6c9d3b8e5ca762f920aeb1e3a8f4242dd60ae9102d5b27618260883064187adc18ae0a230f55856ac1756340d0519854cc2e6615610ab98752c10e628430bfa5dc76126e671cab8ec3384c211671d85ae822fcb23a6b890acb8a45c901232c10ef58a954f8a2179b0b6d8771c43561dc937f687f8c128a23d0ac8ecf6fc7262611d1bff87c14119d611d948b920243bd6179b0b6d85f6c3b8e1dc937f69d78418b6095b0b758206c3b0e16271f76588763c0a27310f529db34b0aa1deb3c0e5d076109a68750ef5857acd039781d9f26960764d1608beb40ec765c2c9a401cb80ec5d946161501d860a82a743ed1401d8f528327c2d1e53ecb7f6c300416ba390f06428cb04f8a21fe30eee85bf4197215c10aac54fb6fbda2b170aaf50fb63a3a5238bef6c557cb5e22ee8b6f6c20043d627f750b58557b616e640d0b2f6c28ccd56945ed8400854e4127261ed0bd9854cc3a963f6eb0f6c20043d627e090b5857bb6f5da6aecb776c304c790259350ab182c4acddb178b2e449f8b2f5db09a5045f56bb63c9a6f08b576def34109a6a6d049b963b42dde173f3fb6573b63e0a268b19459a4b43bd64b99051d8309c8ed958ed86098220c19060c570afb85c14ed0a39b0bfb6c765c2e0a0cf727b6ce6c411c225df33b6cd1cc2abd476d8aec8585470da0ce30b71826e4599e32f6b1b6c33242f0a0821272a575b6495664550b81854546dfe692d1ce68797465fe4b9904098238c3ec60c2d136f8311c148e16eb04f58776c15f608fb055c858343bb21d74b536c341494db0937263685cfca0d9626d8400854843db17c6d8b929bf84d2c26200a636c304c11060c830e898315c2bee0a23060c958d290db306914b895cd2a0db58ad0eca82e5419ee17250b7792eb29f5b200304405deb618660b33051985ccc12961eab0f958c9ca975b56ad0ecb5ceb62f9265ad394c87854122a0ca91f1b85e744f9e1ee325cc596b616ba0a1304e18295419ca08e53b7087a4c3f3a2365067185b4c178e16c3067e8a02aad5b6c8d3d5659ab6111e1e4d06475eab6e95a155ead56c304c4bbe44ad0519876cc3d5677a1049187dcc44ee1f831b385d2b668e625df2230912b62ae60a6b205a562b6a15a1d96b456d7154764548ad8f829a4b2e15b53a104cb542b619ee0c193996879342dde57350519830cc2ae6152b053594cb460d22a61395a8557ae65b16ef269654cb62b560bab0a9985ccc3ce608732d16534b6ae6a0a330619855cc14d63069205a8277ad25b09c705e385bac2fd60c470fed95f92fc5b178b04258312c146615330e99830cc3ce61fb32d16c5b24879a1ec8a516c7dbcc5420ceea916c5bbc2abe692104ef5f0b616ba0a13173d87d4c4bc6179d0b2982b8c135a168d051e878b4188e16eb0b03580b614261e1d05d18eecc3cba25e33b7087a4c19a60a5514175ef362d1e16ef2ae65af362c8e1dc71dcb5cf362bba4d2104be8cf92879b08010f5885ac412823688a6e6c300419826814aae6c24dc8b9965cd8b26924828b9b45f50aca87654172a4d4d0a8b82fdc2bee17772966822fabd9b76cd0ef5857ac95e976cd8f3d85e1c7e22155d0be48284c90c22e5105698a132a59b60f50fbb85934e30a3bb5148b94f4490121e770ef58771cdeea4811196087c1417420af7040987f8c67be31930ee88750cd69a09770492855dc2c2a15d90b025ad3616ba0863051e85bf43ec6160513b482954163a24cca6a6c304c3a4a17253686901342e460c5f0b2b82ffc3cde08af2f6a921d42b7e744d056f999343bd616472546599362cb6178706138fc449012155d3c2482fb4107e0c9d053f936542c6a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77938a8691982af271fff25c998e4c11fe0aff1c988273a9727157f05bf8e4c43d9d6393a23e89a6cfb277a931ecd8cb02db27157f05bf8a2643d9d55938e9f9264c166617330f9585cfc70f149938b9f8333cdd263878b0c9ca45c3bd6179b0b6d9f372dd27152b0595828cc2a661db305b988a82f527245b1ecd8eddc4edd4a9395d08e52481a1529384e18cf5ac52717672149c7bbc81257c939c3c854ac16561f2b394c91114146615330b9987c14152e1db305b982ccc45421d4ea049c2cfcbc26427d045f85694c0c25312ab89d4824182567138ecd8216c2dd6081b062387f1c2f8e2b6ea989cc3fcee424fa10ef5879ec190e0c2724898a69ce9c67c010b429dc84bdc64fa0a489c766c10b616eb040d8311c2f8e26deaf09d2f8cec2670e316005d84e3d4a5a131f2685444bdc615eaad09c78747c9a0aeb0af585bac3bd61d870f2e876742b3a4812a609c304c2dba088306418744c3d6e0c572bb88288a902717c905098596c16b60c273470832a43d2617f130c187a347c9a0aeb0b758766c2c0e3bd6a5f1d0f8c149e08330ad29318287c71ea536f19978c2a3d6de3aaf19178ccbc60bfeaaf1c57fccbc7083326305178e93c6083305e987f4c89c549e3ba718544498c24ee2b0f1c5f242cb6178728c157b8e3bd66ee384e18edfa9dc70a3f063b96b8c12ad66e385ae87e8c41b61d2cad71d4c0c70f2152b059587cac146615330b99876cc16e60b3332715d38e161a1e1d28715938e57425f74a271d638c3dde427cac71c747c14261e933871c94dc184d50e38be482d74142659c30afe9e58c107a0c3d06498305c3e2617ff172e89774138e1dc70be385bac3bd6081b057585a1c2f0e085b1f26879744cee15c8bcb1c7d9c167e0c9f28319a18c82c64af10baf5058ea3860967047782c7c146e0adf046f87dbc3e1e764304cb87a94ee465f910a9582cac146615330ed982dcc7292786333b68fc449c867e42bc31c2e84c0455863977f87972d0c7088f335685c44f5215063860082d745cba46a30b8c83264153209a705ab8543c3a1e170f0ec785e3c109e164f1c3c854ac16561f2b0519854cc2e661db305b982ccca3461f390b4287c14162e22a104075468e3bb617db0fed85bac3bd617eb0fe385e1c178e75110f2e51a8edf865e230aa69a28c18ce090f05b78307c3c3e38790a9582cac3e560a330a9985ccc3b660b7305999e08ad1477723050b8597c18ee151f052782ffc2bfe5f913c918255aee477721263093e843bd61787061387974ea2209c70ae385f1c2dd609eb040d8281c3c0e085b06669f60cff864f08bc91c54ac16561f2b0519854cc2e661db305b982ccce0455e238eae8761c170e17870b75827ac3bd60aeb062d8281c188e1fc7056d8781c2f3617db0ee383334884643013aee8ab7c87054423aae18747af047154d0ecb85bbc126e70239ca48ae84c04716b12b6887ac2ff871dc90bf89ec0adf8717c90509827b42bda1f7f0f2e8761c170e17870b75827ac3bd60aeb062382b6c3c0e179b0bed8771cab873e4d21c18772418c66fecace1c5d9c127e1f670f7791b0aa3871e4d0eae8761c2f0e16eb0ef582bac188e1efb158b9b7828d870c0105ae9850cf2867cc3226185f543faa57bd0b8f5f30e16ba0a13045182a8c2dbe50110f2696a0a898770c334618213cc18568c3b0619d50c15bd70c38b8c9f50c3e1d60c3860082d74aa860b570a8785c3c2d02098105ee8223ccd5a1f351f88877ac19f65fbd058b875d4d9a97d438f269fb847e221deb324c5d50efdc25aecaaa1c7a942abe1e4d302a5e50e16ba0a130f418260c19be1e4d254c5850e167e0a8f37215f90e97c23e4d1bda5b90e113e7242a721c77ac9ab976438aa699e54bb061deb310c85e6c2eaa4d5d0ee45c90e3e7e0c9f0b479f10a848747e50f2b5f10ed086644304ab85534bb061685310c5910e2b4a1d970aa69760c716d6843845f856942e7e0c133dc18220c19061d130f5b8801461fe3e4d0ae787c14eb057b83849b85bbc72620ccf0f828c3fc7c9a7582a1c1d04444e217d8384048b772bb07154d108f8faac3ab975838be48f01c117e35df3b90857247e0e0ca8a4c1c7dbcfb7a0996a8c1ce1243cb961838be48284c2e26091d36b08767419521ee5272259a0e2cb6178706139e122b50742990f035aa0e121a1e0d055c85ae42b420bc104205f20e2f921dc70be38a7743bd6081b0bc38216c7cb978838f938265c5c36447ca441c2d7415d61feb1d9185bac10360afb0f238db9c121a1e0d045a82bf414797b03860085f2415d60c5b122b5cc0e3e0a1ecea981d76f44bbe2ba0a181c5934fa071d9730228d072da0726251d775340e2dee0a6d057b5540e2f92165b051d874ec3cf60c870bc387d1c420e0ca8b081c55743a3a2a28bf01c20042cfa097d066c88e0c630615f50fa082202f4071dcf1c308fb82d4070b750b9f874fc2dde5bfcb101c2694df29420392ef8dad4bb795c03860082d742bd6179b0bbd833ec3df6164735e68a48c3b9215c91b7393ff4108209a10b06826f417694ffd860082d7419021dc10b0682bf43ae95bfd8b1c88efcb5da09df2afe94e84f5da5ecd0f029be5412ae5ed52e86557f610020bc90b82829344bbe7d7d357e96bf43e0a6d7d0b0082404105208d7273e884c42ca27afd1b2d8ed0af5fb1ee1141b56bf6a5fa5eccb57ec26945cba0c773abe54bf6126e557d27b6976f2f9fb17c9050997b343a9a09570b8189a2c651627b71255922b43bd664550409828ec3a760bbb064385e1c3e8e0c270f14854546dfe5d6d0f6a8797418a62a0729bec318c13c9637d84d2822942add7d7db0de8304abafb55091ca45b5f6bb7a39b1285e5d5f673625dbcaabed5af419ed657d85e48304c3e2a1fe5040a858a4ccc20b12a8bec9e3c2d71617d8bed8591c7a9a725513c75b9f66d6a5f74a73ec2acc2d660a330a99854ac14d615ab0f118248c3f060b831e9b8b30284fb08d5160087f1c184e16270b75877ac10364320a23ec8efcd0f9787d862c82964440d) (ReplayFast.packedGroup 6 0x7dbca435c237cc526211b046f581aed2a6163ea035c566413323de6afd5c2004183233671bd787b22af571705060c968b28f570b192fca5eeaea7562020add5c5c0cd15a41e0a5d5c300411420c48a9d5c316c2cb6095b0b75877ac103609c70b238589c4edd65ab8ef5916ae2bd6617cbcd5cdda4b3570aeb0ff585bac10363bdea8d5c200416420cd90afa85cf42bb96eab8609980ac19ba1f030bc78307c173e157f0fae823743c2617df0b1c857fc106609a529e587afc12da6c9d0afe92cac2b9e772b141282a54172a57350519830cc2ae630e5115087bc44061772b8f5582eac146617330619855cc10e622a0a595c7de4bc5616150aec944ac10fe752b05ca958d45049752bab9a99bb4bb320a331412855cc14d609952d5a8ffb2a2571d6d0f719e92cff963dccaf15c59bc3a4a57350519830cc2ae615f30f858262c10d6532d141282a54f8567ab50f425f0ae1002482b0eb19f62415121e7319218bf5c2a661e210bd98ff42905775950662822244729602b8b9f9cb2a805758cb0b5d5ff2e861a7a4aafe5c5c9413e257353e4287b2470620a330b398fcd43c6609650f4582112a797176d3b909e92c40421deb148b90c629b970a3d043193732ab97164729f29172e18020b5d050d85f6c13761f390560879643e220a3d0b7196992dd97095b3b908206c2b7e162716b78e39c14fe1e6f0e9291a12e597389935f98277ca99608bebe65d58d4ece257b10b589d32ef3a21eb0aa65c20cc193e0b3f0f779232ab19716eb0eed87ce29197168f049f9752c819560cbaef08300281977a4b0ef58591c3b8e32c104d29b52c12da534b0b138206c12b620212408858faa6971fe3040989dbc42de2964aea5c31b4da9765f326a5ce1e42a560b2b0f95828cc2a6617330ed982dcc166640d0a8a5d7d443d61614b85ae8284c2dc60ce3051e90fb43d25764b8be48284cbb12588b3b665e92ebb124808ad25d0c2c94956a4b8f269ea2a9497676d1a3982cfc11c2389906679412c15de1ddf0f829cd4c495627b70ef588084a716096d37718577aa0971eef049f87c14e6a624ab13db877ac40421d1b051d874ec2f0e0c273016858fc12da538ba536857f4d25a1fe2bec5c5f8c138e1dc705e385bac3bd617eb05758316c188e1fc70bc3827ec8616688b066a859542aaa5a8b0f829ea2c3c9a155f2345ce264199d7a8ba0458233ab51717c90509875742aba1eed059f8277c3c3a2b5722cc857bc11de7c9304708e26412da65f2ac45c7bb43ab9688bbf859022c199e0b3f3045ccb04d259408b9c4c99db2fe1744f33d858e26419be175f04af823bc40424808bd85c2cfc6582692d04678753c3d9e2021347050c2eb5c662f339798b4948c154d0b866a8757417da1f0520859e42ec6e67a0b1cd8830cc14661db30f5599cca82171f4f04868310c2ca27a0b051a82a346ebe39b0a305d402cf4176373062185944ac6a16230f5885ef43b660bb30aee828cc3c66153d30698202c3e960a6b0f658c8e440aa1eb8b805de1f416b9500b9cd8830cc12660a330a99876cc3c160cab0f558302c8fe70c430b2899ccce4e56bf3854a82654172a30691eca879ac2ad615330b99824cc3ee639b12068597ce71ae77ad3e369b232b3e715fd1c3c82f8c2a561f2b1fb28271c2b8e0a330b99874942dd609eb053982ccc12de0aeb0b5d832ec8ec972f392ef8e6c4b55962f38a9582cac3e560a330a9985ccc3b660b73059994dca89e70c01041985f8c2e0609c705e385bac2fd60aeb0fed827ecd5056f73854a82654172a30691eca879ac2ad615330b99824cc3ee653739cd89de82c6e71e0b0485828cc3c660c3305d98e6c494a15573860082d742faa1fd504cf85e7c3e3e47bd0b8f545ce188616512e39876cc176617b30439828cc3c6615330b998202c12160aab05d59c9ce3d7216233e9e85ef42a7a0c02ae39c200415621eb10fe0971c42c821e4137d9828cc3c1616cb3e9e919843d72160b0a8685ccc15956fb3840587d2c3d727d3d068585ccc13967792add9c310c2ca208010ed98782c3d56235505588588c2fa216f92e3885904fa7965b38b8a8b33a8b670ad50f8290acc2ae60b730bb9828cc2a661d330ed98782c3d560b2b05058e1e4816646b38f6787ae42f9e1f4f0576959c4188616513e5950acee9660ccebe59c588cfa7a17bd0a9e85772e9676b330535879ac146615330ed98782c3d560933059592a4c81676733371995ccc2ebe1f7f0b76985c2ae677e332f6959cce188616510b11979c415616b3385e48304c8c665fd30be49db4c18aa178b0fc58312c14661e330e99830cc2a56090b0ed592a4ca3a66e333319822a4fc6716172b198559adc67099f0f2f85c7cac670aed2b38598ce127e6032a319c2f2418261f150ff2820542c520b1306288210cc8660ab1067c87be412f22e890b11590ce176608730f1985ccc12160bab120b82be42c45603385e48304c87a65fd38ed9821cc7b2a0a330b9982d943aca0b0b05d582c4c2c521f430fe89d7442bf143d3bb69831542f161f8b0625828cc3c661d330619854ac12161dab254997b4ca3a70c430b288588cc1a62aa0af69d7e4415da56710aaf5db4e17920c1305b287594162616290fa187f4415620bb9063c8c2b468121622ae69c5f2414321e1906545d34e188e1fdb22695934e64121622a269c7ffc2d72517d14b3829bc2e5e1de519e65834e2c7a153d0abc5fd4e16ba0a13251c9e4d29ea70c0139a98d78c48827644a3a9d5c74ef5a6d3cada9c2a5450496b538bbe821b296a7093f29a95cd4e3e0a7548a9a9d8a4c117e083324a9911f43e0a35df125589edc2b921dc90b1f8a98cd2a70a6d0f1f5254ef2463878b8a9db94c2a4617b7042f827fc71320bceb729c227c94a66a530be7831dc7e3215ff05ff8acd2d4a708333e295294e3ffe08ff057f82adc713209cebe29c24dc3ffe4f933fc98fc64f0a6157f3149823faf0a71fff38298acd4db264052b829c7ffc972639312029d8a4c15fd7f938fff8273c3d9e6292a7c9d564caf25)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17050e9f9031aa18f1ebf23fd978aa818f0cf7047083064113e4f479c3c854ac16561f2b0519854cc2e661db305b982cccfdd5534786829751c113e7647067b5751e18260883064185a0c18ae25cd30458d78c42ba517d0ae7875643d3229670b3787cbc3bca1e6535fd827e2ec8f38790a9582cac146615330bc582dcc3cd6327118349711c3b2d4247aa1d8330c473d5c4792e69822c42ba517d14b38333c125e17af0f32877942e4a0c54b823c200417921e050b4287c14c30e17fd0efe98e1c160216910af387f9c2d4e1f271fe88e1e464621db2b1c3c5cfc113e1d972ec3dd61c3cee15f71dda5d61e182608e1060c9461c110616830ae7958d4b6a634d4a8c3ca264199d618784b382c7c15be08df04cb87ddc568a0c1935f999db4f50f62f33c8556a1e2f920a130bb39521c3b4a0865063282f5cb90f0b6f0f0f823bc888a455aaa43c54dc1a0a7f06a243c2d7442ba35e305d88574414b20a3d057187bf410d97f0786099201c3dba1d230f918544c15be447d3a358cb0417ee096d0adf9041c4b9a16852456885746bc6517d0ee787a6452ce1d590f3787794115e1d250f3287e147a962c14a083c5f2416ba0a130b2b9bb8c11c20c190f0e999ecf4061e5d0f82958d43b3a159d3c88832a43d261583052185a3414460a3d3e16878b43a860bd90f56827f2900f089f223e96fec1742746b1960922b42dde155f33fd8b1c419ed67fb96b08333a8ff7726b046f5efee8f760996adfdd2feca3f56bfbb74282c2a97f70c13064185a0cae2632c10f55828cc16164c130b4289734d25a35e328be8573c3ab2166f0ef2827e2a3f70c010be482d74142609c33fbd9260ce8d632c1371d9bb8c47be1e1d333d879743b3a159d3c88832a43d260a430b46828f4e0021e2d0571828242c121ead04208556410721f3904fe87c143d857f7bb5229adec2abd6f7b8e9285c942d0a25cd10ae8cb04a2fa29670fe75adeee87617c936bd9b5843b3a0ca90b42897347f1d6d7b86008284c2e2608e30ace87974c3c6151d058a992142da60c8105ae85a144b9a35e31960945f4c1160cfd051c599ee14261e1d05d189e32b4f717c905ae8849c119a1e291bf487eb4a8761e75047e83124122a16d2aa3dc29ac2cd61e6b0519878cc2a660bf30ef982cac2a7209391a32946ac13b16fbb8a9b9eeec2abd77bb8ff18204c3dc6425aa3ddd3db4b0d57bbb844f85d9cde761da5040f8587cb3562e5f3a358311c148e1d770b75827ac3af61607047d82c1cf97609ef04b6911f42bfa38790ff18204c2a561f2b047187b8c146617330b579096c3b660a73059987494192e2c712bd55f2ee18020a133f9d87a4cdac20ba3048e9d444f22217e30681826b43c5a152d0b46877042b697f3b84718938c93b56f3b85099636c2bfa32c106818580c188e0a470f2385bac13d6081b0ebd8581c11f60b070ff59ff6ce476455b3a359b8ec93b61e9320c89b584ddc6091d0bf1826b4f222168d0f165b8eec4b60cf6a71dc304c4e627a3b04418320c7ab57a3b9606825b42a2e39310f3b5c8ee3e62154d0b4289734ef2a59011ecd940ece87723f7067b550ee180208e30ace85eb43f5a09a10aba520ee2f9265b30654540ee2f920a1304e194f6affb717c905098270c3c3e746b223e82fdc12da15bf3b6d855342d0a25cd29edd276c3d26419136b0824742fc61d9d3c88826b4195215430f169bf947f36355aa4edc238c2b3a17e30f2e9878c3f9a30930bd6821242ae976db84e18595c2e0a08e1060c9e80c3e0a42db047182d34c05a17e2a16dc5f2414261e93377190644dac21d1d0bf187674f85a0ca8ac6dc304c14261fe3040982b8c11c61ee30f519096c9ab617230f918787c2cae59ab3a35906443d26170505fb856fc2f4608e1060c825b4bf9608aea6add156cb356746b28ad833da8ab70c1f054b964042e0a1f051c4c8753aa2b70a1320c887a4c2f46625b0e9f8e1e416561f2b0a9985ccc16e60b3319388b1c493d6170535085896e47ee447ca12dc3004142616852c80966ac5cbe1e9312e68311c2f460c530ed18214c2dd61ed518698336c3bb61715055c85ae44ebe17f90aac87b0417617b9b8ff18204c15c608e320c85ce6eb4361f2aa9cdc57ac2f3617db0b238771c1a0a080105ae9bbac2bfa386f0ff18204c15c61ee30f51828f410c6429b0aea82f54106e0b6f058f82a7c135e0a2f0492991ace8d6169705bb82384183237f6a14dc304cbe3617230f918544c3fce1fb70f0f82b7c2b7e08af32359d1ac2cae0bf704708306412da5fcaaf8dc304c8a361d130af3856dc183e08df0f5f859bc3e5e092532359d1ac18ae15f704708306412da09f10f6495cd4cbda1e72a28dc30042f924a1b0ab8875c4194e1dd70b1b82cdc3dae0ad73aa28e1e4124a1d570f95825b413e25a1b8b9988e3cf9314a1b85e48304c2abe38790a9582cac2e561f2b0519854cc3a6617330ed985a2c2f960b7305e582ccc3e9a5beb0ed282e943f4a09ef0b57820bce8d609250ebb827c410895bebb6f582e842dea08f521f58b1c4d6d543eb85d38239c521e6b6ab6f5d57ac73c2646b0f93557aef3d66b6b1f26833daf3d7327132359fbac93d708970f8b82e5c3a4a096d37285fbaea2963fd0af75ccf5cced96eeb8bb39e5ac17427ceb047782c7c15be08df0fb7858dcc8d67d9304cb93db43eed7cebac75820dc3ade0b6f0fcf991ace6a67d93122c82ddab1d77f6b2fb587edc3c3e447d30009f64cacd57f6b8adb919aabed7676b0eeb90514ead64f6d1bdb59daeb6d608e132358765ab6d76d6b35b5ccb04c8d673530ff182b8cf8a2151713fc879dadad71da53ec9875daead70c010be4855c43b921d56bcb5c54dca2d5596b9c3799b8c147a0ae335a9545ae113e466b31358787c15be447d30009d1acacd715bf04b682fda8cd70c1f046f911f4c002746b3935c7afc12da15f6b135d71ac3dde6c6b223e571aec8d64982b635d51ac19ee746b9f269f64aa8d7096d3c35591ae4b9a168516b95e1aec002163eac35c28dc3ede) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fe2be07c30042f920b5d05098219414ca0bd7057782104a8ce1feb1d9185bac103616e3045d8791cf22a32650ea253fde3ffe73f70a9f55fde138e0bc70b7585fac188e1fdb25fbca59c42b973f7b83b85d7c19be1637044785c7c11de1edf0ed7878bca7ca08330ef58596c3cf617870fa38309c2a4e17271010949dc18da176d0eb68757c2f920c13050998dccc2ee4577368195ddc3daa1e15048a832a43d260aa90b8e8264c4532095d0ac1832742c461f43190482c4cc1a60a6b3ce8828cc500e1db305a488d52aeef17c906098284c14aa08e50672832a43d260a6905ce8794c19c6095d0b6982fb43a86597711b88588a8aef1eab2e44958d2b2ef0bc90ab58a2a42e660c511a66585de2f920a1304e191eec10ba3ef9055483144195260d30f0a9931c3daa0bbd06728bea2a4ef17c90509892acec9647bb281b857f419c61e93067285e8c3daa08130f0a89f3c19517077b81b830cc2c66093305998b58414661e330a9985ccc2bfa1db304798782c3d5616f305b9879ac3e561537059f82f242f920c130509914dcfe6e1f7f05578593c3a3e156f22d5877ac2cb61e7b061388084580260b70ab6881b43cfe23550ba482d24996e08e50672832a43d260a690f29858a4fbce0b12a65bc2f242f920c130f6a9de9c3c2a0993065482c4c155234b70b14582deb5da51d3051f5fcde106608ed359b8743c793217db0ef585e1cec9651d333565acde6516268b0ef585e1cea6e1d55048c85864a3a66a4b301b5d4deb20251d335259d92a8a6f0c0105ae85f543faa176f04cf8797c2b5e162f0419823b42c1a0afb0b7d87bec13f615fb0b75827ac3bd617eb040d8316c168e1fc70e938221c3cf617873b2582f1c107620210f2692e64157265ad26a25c0de73624036a81bd692cfb1560378b819075a806f15b9183c88d54c6e67ccb2b1a9e82c3b660bb30bd9857f414661e330a99832cc2ae60af30585878ac14d6176b0679858ac16d61e733fab85b543aaa09190b0c9a92c2a6e41d7859f830049cae5ad73e6b8763c2d0209810b27890d4181d5ad7860082d742faa1fd504cf8283447ca2020be6bd935c40421f7f0eef823b491066366b26bc316c2cb616eb0ef582bec138e1647206b99e9c2add40d784768d79afeaf49170f9f82cfc180217c938ab8760417021f29045487a042c2e1fa705b3820cc11da1e4d109a89a2c54aa1deb055c85e1c184e60671f8887f64ed62155cb8abd395cd4ae0cb70ec78267c3efe7a570eef5395e17ae1d0f0bb782bbc3a3e7a578f26823b4a6cd6a57b62b820cc58021e5f0b27829dc2ade65ab06135b15e180217c9242b85e043f0215710eb882dc4cbca0a76a42bc2004179217c9060987ffcc52e1629055483144c1a62aa132638588c3f7a087d0ac18210c68e61df904fc82c4c3ba217d10edc85d4c11020c9d0620823c413522c9b05f683074146a15cd04ae823243b0e0b87068485bac13d60c5b0bad8586c3ff60ca904e8857a43f1a1e1505d758a5e100217c9060987ffc14d21fd1328b82c4c1086162315508d1cc2a7a1e3d3069859e43f260b910fc8823e417da0881058487da42e420c9d0b4e87cb412ba08c90ec382e1c3ee216eb04f58316c3ab60ca9063482394125d65178fa18dc042c46087d0b1e85772922f0bc90be48304c3ffe0cff0b7f8279c2d6e0b8f0ff78767c12fe1eff053785cbc17be45ab0ef58596c3cf60c270a9390044a02e16290534832a411ca77a704c987c74162622990fa19b182a02f17c9050982aa418a20ca930698785455421ed50b118339410862ccd29485af9e2f16084b0519854cc18661e732ef35f79e18a2701caef3ce6c4bf556de784e382f1c2dd617eb3a695979ebf3a2ba13e65854ac16560a330a99876ccabd961e78b2d879ec184e5cd3200a5bb9ecbba363ea773ca5bcf356746aab73c7f1c184e0a270b1385bac3bd617eb040d8766c3bb615eb0b238256c3ffe54e737bd827daa9cf211f27b35939e698636e6a273c2934183272f2ac73c2934840568e78f8d8596c180217c9043890a2479b57f6784389dc1479b56f6791328204a9ecf0c010be487ffcb9a675e10ae4877242e5e09251309829baa6cf1eef3cb358d9eccce0afb04fd857ec2dd617eb040d8311c178e083b16b95e59ed2ce0cd526445a59ee2ce4af137845c59e15aa4c88a8b3c2d7415f609fb0b7585fac188e0bc704099b3843fc5666786009519c121a1e0d0b75832d43bb66af104205899e2cba16d5052e5f19e3b0e5c678b7582bac83c14c67bc339419cde11546785758311cabc1446785888245af0cf6be10b6a9a19ebb1248678ef5857ac83c15067866a90222c0cf0a130bc38309cc2063f10b7d3c309c3bd667a6bbd3c284c522667a78af590784c2f97ba7bbca8785ab74f1e951ca4855cc2ee60a330e998782c141621acaed3c254411016da7849b9469a9b4f62930aab5d69e2bd660013a35874dc2aae096d223e8cd14748571a78ee38b97aa34f539b0ef58786c3a361f1b0b2d8236c14761d3b05dd831ec3cf60c0706438261c2f0e1d470fa38309c2a4e172737dd8271c2b8e0bc70be385bac13d617eb040d82bac3d361edb0fbd8281c1a0e0c4704a382b6c3c0e1fdb042d96a1c2bfa15370be48284cba4e1da504328319418ce5c86ae93dd1ac2dde70470bb39631c163e0adf046f87ddca24e09970b829009aa24f154d12e69822c42ba517d14b39c02ce44e1e5d25139878c123a151d04f28a94a944f08cd31135c89e3b3a159d241d5889e14261f9d261387a4c11c65a7aa613c30042f920a130b8985c7414a63e370f6a833a42dd254010f609121a804f09c30f9883064169a17c905ae8284c161a408b0fa79822c17427ec70f0e999ec3cba1d9d0ace9e444ac6a6bf3065487a4c2b060a430b468588c147a7c2d0f168750c17b21ead30c25fb1e180217c9050982334848e1e930e8e879743b3a0ca9102687b542c2a4bab266382f6463961f39056082102998f0b5d051e96c44acc964c78aee8300ca4c2152aac63c5cfca68e) (ReplayFast.packedGroup 6 0x486d2b9a88d14cbe54cbf8ff38bc6c5c8954bfb8ef8e824106617670e9f91cfad17f08551ca48c464504950bf85ca915dc504940bf863695cfc12921e6d23fd9ecfc10fd573f8afb93b9c90d5473f8b9f9acfaf67f600128d39f0fad67f080105e49d0fc2ce21e7104b8824043c2e17050b269e8fcac7e15573cc2911f42bfa387924e79b73c3a561fe30b6b878cc3cc61df30ac588e545285563f84a48e90c668a74cebd1fc31b4b87e096d0f36874dc2e6e623fb6d398004f87f1deb3b66570fe2aae4da727738986ae87f0d05221f550fee7360af11dc7510fe3b2e783f8b269f77c807e0c6d067b98a4c9dce606aa01fd9f7c57420b330b9987cac70f26985223e59f7ea7be08551ca482dcc2a660b2b1c3c9bb9aa7bf0cf705769352c88f97ddf847083064abbe4f473e1e997caabbf0c6d04b6879b493be1deb372f9db3293bf786b0f1f5c77e3e62682f0ef587c6c2cb608db051d874ec17760c7b0f3d82fec100e09870bc387d1c184e152720089237c74117cdf863694d2ab9bf172531005b37e180217c91fb993b9c3b9215c91871856a463e568df8b6089c6a91bf77ef0b3282954febe7d15067b5fd7e2f920a1304a49c27ccabe15d936af990bc8f2a1e9312e689d7cb19e09b904f28201410d20cd30f2e5b57e18da1d6d3bca857f4e23d655f849b8284cd8be7acf3b66990bc109a1e93272f857f4ef2a1e6d372fd469c3c7d4e5f8be48284cf85e0ae504348b9ec13721e5d0ff18334c138e0a050b75856c415d648acb62fc200417920c6d0bb6875b4ef2a499f0548826442bce1fe70f0085e9c11ce0ce71c3c82a242a560b2b0b95828cc2a661d33053985b2c3cd60a8b18349567c174216c91a6b8325413e21e8537375567e892a1d670626858d4191a17c319d75267e1826649f3d4f8748c16461723053f9ea5415121f75163882ab454e21632bd4fc74fc70f244af0a9587cace7361fe9051985ccc15e20a730599832fc58e2289eb24fc59bc3cde1faf1c3c912bc15e2739ab84fc304c142615950e9285c94dfde441f3bca857f42ffa5a1f0eb69c47c2f4e166f0f3787f3c70f20ce50a9582cac3d260a330a998794c13e61e0b0605879ac3d720b13042196c52e23f15d93c9782ae43bb616eb057582cec4ebe58cf209c856142a621d31100c5687e14267acf32179f0bc3d2608e5173d881343ca61f2f0fe7822bc174e792f11575107e18da1e6d3b6682134a34e29650437874bcb24215d93cca9633adfdf16d732978335aefdf17c9050987b542bca16150e8a854543d260ca904c985c74155245ef0afe9de5418da76cd0f2e82134da5d45efbcb7831b42eda0aed0eb69de542ffa44ef3f37856542d2a1d250b9285e9c2cde1e6f0b6b87ebc10de1fcf1c3c88a642a560b2b13cc8560c146615330f78827cc3c160c0b3a30513be17920c1334b7996142dee15770afb82fdc70f21d2b0595878cc2a6615b30b79877cc2b160c2b0fb582dcc3cd6162905898c1a42d121563054e85d4c2d5a087511ca8b43c3b2a1ec4bcb7d4cbc4b9a632eb4b7c555cf30a4ee70a888f06c72963f1abf37c3414126e7a6eb737ce1e43a561e330ef98562c472a3242bd37c304c2ece61af05d0964844b9a0c11057594cbc2dd60c6d0eb6875ecef2a17fd34d7912bc11060a830b4187afc10fe166f371c82a24855e51493ad7828cc2ae67d890b39878cc3d9663af0bef8553419a27998b1d7c2004189a163504fa8323410ea5da6bad7c29cc13e60ac90b64827c43d2a5b14b4d7c304c3a460b230b919e252c35f0c133197831b43ada1d3f22578748c164617230f91879bc14fe7a9505448b1c4158a31150b1950abe3c16090b0519878cc186615730b398b1c4fb1144af863685db43ada77951c3c854ac16561f2b39cd8ee3c146615330b99821bc197e0a7305b982ccc3de2327116388b7942d91532facd58a46ac65f1e5d12558c41cd25a77bab697cc41c9a5f172d36d35d4be15da7acf3017594be2bb254612c675e4be2bb217c912e68578415d61eeb05f585bac13d617eb0eed8266c3d761f3b0f9c9c8bc19521d3136f29ff941371722f8be4878a411ca0a4926e75f0beaa0630ff2c90922b44ebe537d0409590be2f920a130f728294cb0c5682f8af589734e6a5702f8af589734a7c9602f86008284c52de15110ef58d77c4f6e328b1255831ec190e17870ee485724534656cf04208804c3d121713241d5b73e2c2a75cea6e7c5614880175cf85769273c8f2a1fe31f268338c599e3f36a4e7c271c2dd60aeb1f269a4b2839f0c013e67857642b0a1fc504508f7a2ad9f0c011f9b8762457197acf8aa69f462b59f164738d35ab3e3fc60813172f8798c71ce40a104c75f33e2bb255caae67c2e5c162e4292a667c7cc48fc974cf840082f242ce21e7132e68785ab19f165b051d874ec3cf6334929c45833e14f61e7b0b75877ac15d60c470bed89734a2f9674f8be494d3c3daa77a70f0a832a42e3a524ea9a7c5f24142608e50672832a441221d4d23d582c4410e2093106388257416da156d15039a39cfece098d0f7587fac2dd609eb040d8776c15f608fb0f239c954141a0ab90fec875d2a49f1d4d23d5825742ada3106ae27dea1c89cd6c4f850987ffc809e08330be98774c2d6e0b8f0ff7825fc14de1f5f37d387a4a809f3a092dc782b5c181e0b2f061787f3c3c5e08ed3dc7d1e5483c15b8f850996a3c2c1e1ed7063787abc3b5e08ed20f085c0c3fc20aeb0f75857ac3fd63b230b75827ac3bd6081b0eed829ec138e09db0b2d8309c3c8e081310109b0542f46215b0f6a56a3e2abe0c0105ae8284c11da708f064c82a643a1e1d8f0b8187ce43bb61fdb0b7585fac3f8e0bc737b387f8ae11f52b10ef58786c3cf608070bc38309c2a4e0c010be485c0c12221fe128b3856e460f27ccb3d059a92cf81e764b0ab8875c416e217290494878dc13a2610f0eaa855747e22606736729dac2c21f5a0f217285514168a4a390e9c85e8c3f8a21190b5d888dc97315a0f845d832ec2dd609eb06238571cc296)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x216f67e09540b1a43fe217a90c5c5cbd9a1e4d3e7eb94862f920a1320f096eac15d61eeb0af58c3fc764616eb04f5877acaa060a7b0ec387a1c184e1e29173d8f84c60a1fe21f110aa884174239b10619824cc16660a330a9985ccc3b661e0b065587aac18161e6b0f958c1a4d4065ecd23f999db354438a212edea2203144388817910d8bccdee67a0ae910c59b5c04192218b3697eabc4431f6130e86888612ce0a37046f8265d80420c196610670863ef24ff705d09b13b9843f8211345877ac180e76cd294999db3c843163d0f1e88154cafa0c54fc10c2e856042f020ec10c7ac42d6235c10428829442fa23460f810d9db4af69b021b1799bdccf4165dbcf010d4524ba6a5de6e010c7ddc1386296f0ef58301cbdd676ccf7e0c2d748a6a0a12e7e0c78a45cf663fefbe0c788c12460b830fc18b07bcf8316470ee389dbc3fc608133df0885bc3abd9bc185ca96923d7830b757440a4d043a7e1767049bba7041742d5c1223ea77043e627d1560e0934bc425d9dc1e6e0938ec3ef2c880e6e0c25249dce2e1b25a989a6bab8308031c3c87cac2e660b3316388ae843b2e0cf752609d4bbd38316395260afb0488fa81c10f989f45583824d2f1de68aebb83832965268160706f4764ee7134d6fb062bfa38790a9582cac3e560a330a9985ccc14e60b730599b730452de752f0ef5831ec3cf60c27556093e4c3b2daac185098f93417c20aeb0f7587fac8f2a16eb04f58206c3bb609c704edb6d03b983f4c123458765bd98316350a86969846412310efa60deb3c775eff412697b130419eda4c18fbc953fb89830a1313458ca2c3bd60c870bc38309d4b0257f70ff18204c2f461e93046987d4c3daa1e5d04728a81bfe830a1312e68578415d61eeb0af587fac8f2a16eb04f5877ac10361ddb053d8271c13b6087b0613b6d063c8e1fe304099b0543daa08d30b8a87a4c10a630d2c9a0c2f2418261fff0566aa205d3028a4104418320c150616830af387adc2c2615f76520857f44d16c281205fb66043bd61f2f061385c9564820ab90eacb790411c22c71047a8315c18667acf051985f7c2d960a2b367f77907cc8228250f55856ac146615330619855cc3ce63271310079906152a085504fc82c2c2e160a330f19829cc2c661d73310072906817e447cc520c5d9df8820cf6d920c776c3fb616eb0bf58311c178e26dec120e62042a71fc418b1c89a2cee42328b0ef587c6c11b60a3b0e9d82eec18f60bfb04038261c2f0e1f4706138549ced9a4d2f5bc0a210411c21d96c420f620488fa15fd1c3cb66042a560b2b0f95828cc2a661733053982dcc1666d78119389737c9e8e1f16dbc0c7cc5cf01d7818400b56041791e781d9c08298416c2ab811c3c87cac2e660b33049b8b1c35703447d0f369e8fc66128580d9c0e4e05b102447cc9c0c2004179215fd1c3c854ac16561f2b0519854cc2e660a7305b982ccdb302a5816ac0c59c43ce27a3f1a6b6960664e2f9810f1f6160691be16cefcc0c79b4b9be092eecc0c318cafee0812f4c0c2e84b242f1810bb3ac603e303172d311f6c6061826f8810401877f42ffae4816c40a0a0411060c830b4187adc18ae087f345fb0a04ee562825054a82e54ae6a0a330619855cc2be60b0b1f248c394454209f90bd98afe43db21533047882a243ce634d6e140f22042b9d8281840082f2470f20b2b0a9982dcd690216710f38bd206ac7e1e16da40cc9c49e8e1d96ca40dfe24f931e4818afb8555c2a2e28993c1f7e20688fa0cf76c40c79b43c7d9881bf01951ebd103084d21816a206129274fee440c58e4b9fd8881b3b697b33e1033d9512396c206dee65c4ee840d1eac3b2d9081d04092ffc11bda081beb0b64038103c2010f9f85a3c193e8f00ef80d639c5a4a152b0595bdc043e558f01e380822fbee030a330a9985ccc3b660b7305999b9f38e0317c96c8082a3c780e83016e8085cb448b66da728c48f99c2b120a5506548decc18b60bad1b0960c06109a405d31c48969bba03735313db8fcdc495635df36ff877acebc21515051d874ec177617870fa39ca64c85e3b8cec80c5f24e0c223b76d00bc4043c5233faf880c5f25d4023e577b00877242b92d6010f44832a42cb6095b0ef58206c2c8e6bcd0b13885bbec031d9b327399c4bac030c0104048210415d649a10b758766c5c4e15c8ed00cf66c6dce7a92f500d540c3bd615eb0bcd8591cb8061dc90ae48db9ca7562a62e100c2a3c3e7eec0104ea85c3ccb2a60e0f600c5a3ce7fe94010f2f9f584d8aa1639267f6500618020b5d050996ffc3faa0c350ac087c7c2a9a2b6d34708a9b472527c8316018d724a5322051297f87a4c3bd60c7104388566c2e0e0ad10e988e3fc6dda22290f2456ffefac26c5525ffc58e4a97d73ff85868327c867963ff84c39879c3a2a31071f1b5b7fe180217c906549a7fc2cb609810ac0877ace6a569ff8be4832a418b60a5b0b75827ac3b36099b0f2493c229dff1f733ebe85ccc2ad63068a37fc20041792739b0b6485c241112277ea97fc284c54da392918285f3fe2e0a5ae2ae7fdebb499fd6cffaab08223299ff54ff045f5d3fe3eda6292aa7fd52fc3bd216d50f2a8755474120b190e8c88084123216191a448316c14b6165b04ad9dc842dd609eb0ef58206c193609c70f5d85cec2c8e73530b138cb04174260cb20e787614d2fe1d970b82859349cfd697f840082f242ce21e710f5b82edc3c2e15573e6f958fa9cff7bbf0636875b418ba4a7f0b538545c2bee7abea53fdc1fc997e6eab323f96b8c2cde087f0544874942d923ee52e9a591fe18261d23059185c8c3cde1d253d4a5c1fe18ae16570f9382e5c2f2e08970544874942d925a492a1f8e1e471ad7bbf9be094eac3fc61ea30f319fd4ccd7e4ebf315f9c6fc18ae16570f9382e5c2f2e1f1724f597664dc7245d513e25c6fe18264cbf235f8337411ba1e1328639b2729d7f16a70a8b857dc8d7d66bfa9a59340a8d7f6abf3d5fc2fdc9a966a3cb55fc304cc57e7cbf0b919bb2ac57f1d250b9287f3af97f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xde5105baac54488fa2e5d6c30b25443e0a9c510f4b8545d4a22084d2697aa2044d35c9518b268ae84e996243ed8a8c7d5419aa1d197f7085ddc2c9a2b317628933fc3cedde518b1c8269538a2b651066a87465c4a22020db28f6185d4a29a51462885c7cbbaa17770b88955cc149a525ccd28c2135b8a1ea5184cb94e85ca21ca5184118b49470f209a54e28a094324a3bf6113db789463eee177764b089edb04a3bc51064fa314378a370ad6e28e7384ced99c51858ca7b83d8a33eb5049c8b9dd04818c51ff8887cc43eced451eec8b61842ece16ef0547b7e45c0a2e8510aafaa98419ede85185ba85935e0a20add69087c146113e38990f82ac8443cede0518aab87c1554c24add051b85934e2a5df91840082f241832bb9143c887c042ce21e710f5b958fdb10266830ef59d69b0f231d3f044fa96437723089f0aaf8cc54426a41e10b8196bc44a2e1deb177485e1c3a7e093704ef98bccdee64d0b2273776463bd20cd50e8c88084bb12095b0ef58206c2c8e1dc70b13be6434b23164d3e7f82384c055f99184008df05dcc27721196096b3c3d460ba159b087f8c3cc638e777e0a7a44151ea69105808259c2c9a4cbecf48c2f24182617a50fd287dbc3aee1def0b5799afcc57eb860d348c2a3dd52215f705bb87ddc776a9a91d260879dbd5230c13315fa2244163ee7c10ed7878bc16be0a37046f8757cd7ce0a8922eaa6f04bb3237670539859cc3ce60a330f19854cc2ae615f304c5820ac16d617b32528ba2453ec26bb4f448c770c178679b52c9a62246100266bf0b26a82442baa1dd5337068246d2fe6eab6e089f3fbfe23cf11728882c65fdc20c970f93adc439e2308a7648882c65f821b711f288877a419aa0b19777088084bb120c570e8b85a5c3c2e095b7730877acee42081b05d0acd842c8e1dc705cb8589c132ea4c1196087f8c12daefc10b8b8e39d37821f17315f8225c3bca4ed4f288cdeddf821a511ff70bf04592225f990a8b8745c2d2eaa614488a77839223168504536244616ea8ae1488887d9cfa0591118b428229db0c2e2e12f6a87c14796e1517062b8f934b99ea88131c99f20c2bfa17fd1c3c8a9542a560b2b0519854cc2d961eab0465879ac60d2ecc10acb9864cf495b211a56e9c54ba4230be70afb8746514c24add0f829a94bf823d86121328229bb8231ebf75b0821fbd8239ce122d96b0467292157305b9828cc2a661e0b0f5582caca3a6676ce208c7c14bb0d8411a23e934bdb101b8118609b7f84110616830adb87d7411ba0c57141282c643d5609ab4530828cc3c6638e504859d453bfc3eee126978df053bc2ade10b92874943b2e0c010be485535c5c216850ab8875c416e21f370f1b82b5c3dae1e6d20729cfe43bd615fd0f3d8309c10266ce50ae393b9413d60cbb251c677862c6edee104cb6b78763c209170bcba6b8514c215fd1c3c85ff4796e08130a958271c2f8e0a330b758206c3d561d6b05758216d2dc1b1e1860085f25c5c216850ab8875c4f3ca1d56ff70c746416321516ef70c5a1514c19ee18b42b6183ddc317c90faa824641632161904538245c7b6d96e18a8b9733c7c9a75e11adb8f6cc18866355326966b8688fa78830f36aa2042a2d8ae1853882a9c146e1e17058cb8b86134a168575e070b864042d860c170c88dc15d5fce18b758206c2f8efa60ce70c2a54132a30691eca829ac3cd6096b0ab5828cc2a661d330b998782c2d96093305058332c3ee677a1787087ae46669f0e18400a52842a1a08b10be88310c191a08810fa0974837ec30ba10fb3a3d833ec31de537768f20470e1cf6185888229b1ec30a130fffbed84106617d30ee987fbc3d26486706137ed867412f16161b087bbd56c1eb618526b488356c38b6129d0acd8316c30c1969b0acd86d0ceb160e9b0c2134113e7dbd79108d1cb86c308010f8c82264121ea9610e8b830642e0641e12dd58c3fc15d615eb0ff58263c3d1e16eb0ef58206c2cda09c706138791cd59da9618ea6b458392c3202124338596be2c31711067b6c586662a41e0e8b0c2c644fcd91618b88827dbc2c315eb1bb4ac98382c31d9b0bcd85bac3bd61fc70f3d90053dcc3095b13db8206c2c4e4010fb30cac5d58c215eb04aa82d5415aa1deb30f3619863ffe1efefd30c2d7414260c470fe391043d4c31f553dd56a9862b4a7060e530c74fda0c18a61845f85cfdb0c1b26185ae8284c15d61feb1d9185bac103616e306718271c3c8ef861051e6b18614262b171aab82bac2bd63b230b75877ac19c609c70613be1867ce61e92dc30c2a24eb29d86185478227dd0c30d0564306a1863cda9480e430c5bbc193eb060f830d7f442e3db0618b47b8183a0c30a4d6f8064186bafa65e6f030faf053f42084d6fd097b34bf320996efd0d7b3440c99fa1aa2aa88842ece093748d087654172a08950b4abc084161a9ba10f92a1284bb4253a1383066e871342e5a10fbcace85b542094958d06ce86bd9a170362508545c3a4a1725044b87c5ca56247950ef5907842cb61e7b06438261c3e8e0c270b939ceb3cb43e9a10b8bbec85ca421d250b81892acb9da0896f4d0f6a84c5e6460b22736268618ae50bf52506c6863a4a17254e1064687f142dea10e9fa22057d4253a12f666fa861832b080ef50fba8589421516f750d09c549429aa1042a87a547292157305b98e584146615330f0587aac165651d2ed50f128419ed9aa1da50976f5b0421db305d987ecc10e60a330f19874cc2e6615730fa5854ac14d61ecb05b58312c1756306972108aa84621db4a185d094d4419ed94a1854a82655e101a4a18afbb12862e225350c250c74fdbe01f8a18609bfc84110616830ae78315cd17ed0a10afb85c452101d0a1af66879342fbe165122bb98dcc56a9ff21c790a7c841832f520cf90fec8484e20c430b2896e9b1e438d21213882c354e4287215040833db4e43e5210b88879db0e4353510f3b7ec862f9215170b8bb0204e0c27ee1158b87fd415d615eb0ff59a2b4764616eb0ef58206c3b0e09c706138791c1026) (ReplayFast.packedGroup 6 0x154d04af93bfc4bbeeef0ea84d333c3b2e17050b2685d9c5662168f68848327c167e1eef049f822fc199e09a50f82a9303a2130ce13a9e91d4bc213080105e48304c18daec0904338275c103e0c29048987dbc999e0c970a8f85c142c9a1d6d0bb682bb43bde09ef0ebb8cbd44bea0c1904708f1e412960b4b0519874cc1866082b0f15821ac12e6922105ca874947a8a4facf604c34153fe2155ee604c5f2416ba0a1304e1832a43c2a1ed5067287a4c173a0ce30b6985b0c3bba1d7d067e8a04417c60c450b22900ac104990098600857ac2c8e53e504208cb042fb245caeff8ce5a4117d9ff1dbf88579defe21f310b269b273efe37795062b6dfc6999ee7f10bb3aefc3cfe3080105e4859c43ce2f4813cc26efc6117e0aed65f8af7c43b2dabf19e5b910fb97e315170b26875b415da319d0b7b8cbd457ea25f5231e60fc63cee1f05267f6f7c61832a590eef8c5f241426d5f10432831943a3e0a970419bc1c3abe308bf0419ae7c412dac35104d2a1045ca21b9f1ff70ba7c549a21516f4f8c5694c526a4d13c41934bc779a746ae8f8c799c186e176f04cf8297c3cbe1e975f78c20cd49a1def1864f824dddde317c97fb8b2bc42e521db70b1baebc43aae0ced473882e843a225dbd048b6ebc689ce09174d78eabc411da0a76d578c2c451ce1caf1845f82cfc2f92fcf104548559dd1e208ed47389139d9ec1fcf1f67885dfc2ebe9cf18476b21c3d9e394f14f38ac1c51ce216df05d0976f581e194f18636823b43ada39690bb682d7c64e21d5f4078948b3d1e317c9045485f9c182e1ea70676be9c417421d112ede8229b81e30b110f2b603c63e4a8d70ffb8c2e550ee20a770b0b877fc3efe17ff0f6f8747d7ae20c6d0ab69964440dac7d10f3f61dc62f92f3710b94876dc2c6e08ed473882e84bb7a4466f9b8c557c2f9208ed5eb8822a42fce0c174738826957ec1bd71cf38af9c57da19d7185ba85bb55ae3bf614738735c611da08bec6b8c9b9c962a32e77be0755c674120b3f72b8f65c42efec8713e7fbe5c63efe08332880765c71ce27cff0be48284da2e2086506328247d4961d171845f87cfc10668a60d0b8c7ffc19fe16ff04bfbe9c37ce31d7f0bbfb21c33ce31fff0ff78287c123ea670c738c7cfdf4e1f67184d2a32c36ce30a130bc38309ca4aa3f10d338c575c121e0b6f64387e9c62a6ebc71068285bbd64e1ea718ef585fac2c8e3d4d392a8a59b64e3173f05478585c2ece089f0e9f824dd90e23a08de38c7d9c3dde3a0904198269508e21e050b7782a3c2ece089f0e9f85cfc126ec870c238e2985dcc22020dc38c57ac2bb617db0b2393d4b50e36cdf0654721c6127e88718f77ac1c3e0e30b1922226c1c77da282b104268557c3a9ac1b10f12876542d2af3b10f9285494164a08bf0419833dc3a32d6b10f8b8225ca562e1617b30877ac2cb675e12c308766c10b60ce30b71bf383e76308bf0419b8ac412921d194530a12c4ace2a1b128b98310cb76616510519830cc3e96152b0a86a27453362162328e98aa841a16093d0b998272c8cc199b18400826ac17561e330b998242c10e615790558859045505a1b192ef9b5f3836308bf0419af2c419ee1d190ad2a29857ec216550aaa9a80c2bfa96b0eb58f2984ace196b18b1c92d45096256717608a8ac42ae60b730bb9828cc2a661d330f0587aac16560a0b615891acbc563dcb1067b68ac6729245b2e158c7a55582182b1f6588557d796316396e58e8cc43ef2f4b0f658c58e45cba08bf4658c20cd18a1f4b18b9fa42c5b1627aed0f77b420349630a976258fbf443a3d84b1845f820cca7428c50ec58c5f2414261eed04f687e5c16321d4d57e8be8c42cb990b18f9883065de62157f4d988777c3c9a53673e33a00c3de63eb310f77b9cc5ae6217df0f269319bae630a4d6c988a093ce6308bf041982695a8a2084d0f26afa84f5159b318526afa83d6630b9571988307c3a3e09a55fb09395c149a6f72f198c74fd7da1a331864f85cfc18261eef4a18a38c411060c830abf8573c3e0aee31062b85c141832fe31589896bb42fbe0a4d0b11b64c63d560bab051985ccc18661573043994dcb62631f5510108596c3bd615eb0b239c954f829fe318f69857fc134a27b761707b8c616321d4d3101857fb1c6317c90509bf0c43dda09ed0f679cc0d1462da310fbf7e8c63b0e34c3392a768c61066170304d28797461224214c518c77a4163270890fcb821343c9a17050eef9bdcc8615fc31c61885b543eaa0cd510108596c3bd6581cc618c8efc117e09a5169ba298328630ba154188781415aa17551e5b9cc0dd0621f050ae77a0c716c225b6d418d07842bd61deb0b2d8309dc062093f1010780c6127e2c013d76a2983006317c9050987bb413da6266cfe8c5b54bb11efd18419911135fa30b110ea685a14c4ce1d870bc385bac3bd60aeb40e871f4610021ed304ca82e5410aa30694de0829ac3cd60ba10519854cc14e6168b04998322c736226e704ab82c643a9a1685212a855bcc6fa332d326b99e9c3bd61f1b0f3d8321c130e1787061399d3c155e09f131b67a74664e22c7164e8c74948dfd89d1ab1a989842c46093d1550647463c0a09050582973fc2f9d81d18600a6b4416b9bed18f6982a54132a0b95042a8c1a47b2a0a6b0f35828cc2a660bf30f058252c3d5609330595b2b44117d9ad18bed87bec2c8e6954e568c2cfd99a18ad1860085c0c3a9a0b1112c0877ac2bd617db0f7d9aa0bf9a34e910f0e877ac3aba15eb12e693e1399a31f3f6528a354536a2e4d11373bb543c9a3c4d15268c269538a1c4d1ffa8a8345c1a26bf3343a877ac3df60c0105ae82695b0c2bb910bea87f55e0c1e0d184d2b944341a3084d0ecb8e6c4fb79ff51860082d743eaa0cd510108316c2dd60afb7da885f543faa171f0f4b97f447362084d3ede7ed4718a2084d49289efeb36a30b751638bb5453aa2c95161a88269538a21e974628821350821c3518faa82c6440421e973b9082e5b3aa3096d2d247b5462a7209392035820031aa3))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa17105379ee3c3ebdaf698fb3adda39ed3093f054785cfd6ed317676bb4c74fc3ddee72905ba824dd7cd2089f70948e1e4100617fd0a9582cac3e562e5d0519854cc2e661db30b6587aac16e608cb0f3582ccc60d285690f2f85ddc10660aed5268874643d2ee8610b268e264bba98569845f820cdd2d2084d34c2a32c3d2d3d16978b48746495269168f8b4c545c713283f0e8b4da61549a19169d5f88545c15da5ccf7b38bb3047b65be6984a48227d3cd3e1290afe8e1e4100617fd0efe854ac3a560b2b0f95828cc3c6615330b99829cc11e6094b0be585eac3ad615b30b79877cc2e160c2b0495831ac16e61e6b05998c9c460d22c71064f822fc1066b0695430b91a56e5209a55f94791a610020bc90f6485b24dca2c9d11b0fadca5ab52a4d10eb685db4c0920cbed834c7894112a16950b92874956e52bf294a54b16a43e2e08976ad4a1ea43caa1d55066a880846912165b0ef58591d125253e4c3d4eafc597520c890f84a0ea43b860c3179c472ea610020bc91a6b87bc415e208810b14820c410eabca8c1d4c20043a920c8913cc822043a6a1e5104fa9c074115a15a30be6756a62f2e1d6d7530b50a51961c5a9858ca93442d0a1d6d5260a06a410de1d2f30679c0bc3bd6165b0fa38309c2e4ea92969948284b035308010609a2aa43a920c890f84989b44f3208810554b1aa43ca2701d0589830c46e01c6a984a78793cc19e702f0ef58596c3e8e0c270b93b30231553080105e48d35c3de20af10440858a410eabca904188333b79530c13280e82c4c16c63e2d0f6685b34139a09f505e187e4b29530a1361a8a42a549a216850bb6a93042a5e1faf43949c0bc3bd6165b0fa38309c2e4eb328c854c7c5c172e176d0631921d4109ab810df94c31b419ea096d0f36a32c549a2c35136d385e5b6e53164d1c4cb1045b851e729849ba9ca6193e91290aaf61ca614f61e7b04bd85bac3bd617eb05758311c2fb625cd25fb6cca75252d329848a87a4c2f46f5290af08973415d616eb0eed8271c17c61dc50b719e4543e71f52985ae95fdc17c61dc50b7185714178a0ab90eed85bac2d760c471ce49ad1352531ed50472b302312530b5d2ae5a40243fb24dcac894c227d6d91e1298fb3ad0a42a6e0a8f059f8e824127e0937561485d9dd8520b75045f820cc3e7ed309631487bbd7da1c6298f77af0a43d2eb2290a8bbfb842b4aecb10426934bce9fe7882d914c79b412da17976114826953851c22984268269586a251a6de14c593520c1dc29e4408333b3853163946587b0a63e7ef708d614c31b42ece942905bab5a2368531f317214750a6109a6da6ca14f35c56e11e429840087ffd3f92170105388575c3fae08b7055b826dc2f6effc9051b875357712b7490aab87c9418ee08ed7b387ff2616ea7ba743c4831db3f930c010be487ffd2b921f810ab8875c42ee20b290b9485d5c2d6e1db7043b82c65ab920b752667829dc18da083349e48755c2b4ab1e0c9e4c79b412da1f37059bb7724109a09a526977772616bab6710ef58241c2e0e16470ee382694b2d5d5c9cd78858db2b930b3f0be48284c3ffed6c90f76827b415ce158f04cf825fc2efe0b197b6482dd4999e1f7f0636820cc3cba1d870bc385bac3bd60aeb062385f6c3b8e09a532357db262ebeb6c9ce78822fbad9384c95ba487894151e3a09058c85d9d0592b7096b44831b5a3e217c90509b8b2410ca0c65048fb12c3c59308bf041987cfdc5c182c985ba8327d3992091f4dc4673276b1217250e92a76242ade0aaf0bff85a141622c3897d849935db61184c9842685d9d12921e2505478e82416321d4d0aa6b3d25ad120c6d68f8b0324123eddf0e064c22fc10669f490ed8b6925b0c19f49d7a4830fd38a1af498b42b95c39e93095f277f8977dbde1b749cba482a3d0e91974984008340418ce1de76b2461d2736921fd70bb785e7dac919b49e624b2d24136e8c48e5a4c5f2414261fff44a4aa6242d260cff0eff82c641066c9490b428269552921e6d04b6831fc137efcd10fef83135aae225cd0575857ac2dd61deb0ec38596c3aba25290aae6a526b48a1df6e4a4e522419bd8949ec24a31242d1e17c9050987ffdac92086506328243c16de176f0ff78247c3a3ea989058c820cc18da4444eb24ce8241632ba4904ea82c3c14be84490f2f6e9263e7eea48ed24c2695d51225ccf524c5d9d849209dd0b2f820cd49a20c6d0576823b49d0a0b76e124f7124151ee1095f78822fbb8930b755624aae24149dac49fb84b312618daa988c624c20043ffe17010f808575c156e17b7063ba1127531208330636a9343b093084d0bb385a3c3ffeff89048782dbc2ede1fef048faa6243a9a0c6d6ef8823bbff133a09058c87534151ecf89044faa6239f130c6d6bc48217d7de2165eebc4c22fc1066d1f10f9fb8b842abd87898419831b515c1bb898676874451ce19b8985b7a73c43a3dab8984d282dd411daad70f9c4c57743a561e330ef985c2c3db21df8e1c4c2b55f6122c00fec4c7ffd22c1bd898f1287c9519619d8985ae820cc11dae989041ead2249489b58985ae822fc106608ed74c4820f4948a17f747388271c65022b16f4c4c327d39e1a989ed4482dd5cd121537040082f243ffed6890b38879c42bae08b7055b826dc2f6e7ba72667b9fc4ac7e447d0e8c8555bad133a090f9fb4c23cd1308010fff83404194e1ee7040bb5423b51317670b1caaa23d51382e125226aa26126e0b5d050987ffc2d1eb7096444820f411460ca304498324c10ee16ff0bff85c0c134a0833047682f8d69138e712e338271b29130a130fff85a4c19fe1dff052b820cc11da09a5058c85a1515a1c889859f854dc193eef09172ea02243ffe097f4e7887dfb011308bf0fffab5c53ae208ed04fb7bc26117e1fff0a9f823b5b961f709864fb21c36e131fff0faf85c7c19be175f0b1b85b7d7a11fb098613ba9c4144ddb09b3d38c244cf4e1deb0f8d879ec190e098733a774c27aa12171f066f85d7c111e09670682af42710e2e1096ff882134f7f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x168f0fb3854dd48b21d7f0682a73a348b31fff6c2c8767c2f3e0a5f5b8c761663ffe0b3f442c8548d6e320afec42cce8251e329059040badc6320b3a059048fadc6340b3c5994acc82dd5d33208330eb685db5cf3217f70afbb3da5fa321e0504828b9753521e7998b1c826943a7e839959cca79a5a6121e0504828e1e5498216cf2a1f82b3b6733167f0edf950fc70f2e1290b829090b07330b5d0509856543b2acf6970948228c194616a30b3f876fc5c4a59f2caccc34159ed2cd710b6f7166615da0ced74cc8237c2dbe0d0553947a6662ffe91d167b472667ae320b3f0fffb3a64196e1d8f0f4f825fc16fe9ce9684c878142e0a1ef77f7087a95f2e1ce998b47854dc3ffeaf19047f82bfc2dfe09e70ff78567c3b3ed09904fba626410ae15194330856942a2216857730bb26412aa0b5560b09879c3b9215c90ef58d44d70e1ec99860085f244d1624ab1fb9877ac3b9215c90f8d95b3db13208e90f449a37ca801d899d43885f2331331fff0b82b84a52132080350b8bf6243ebdd09984a4a0c6321331fff7f8ca85c43ebecf197ec47fc6616ea164d144c9294c3e0a5cfed78cc7d9dee31cf198b88a0c631e33085f5b8c7dc663e7eb7198682b3da3ae3308010fff82c0411220ca704d38319c2cce0ae70f738779c102ecf690f02824142e0a1da70f93b0c6591020966e18cc2dd555e18319bd76b7463fa330b050401b84a3ba330d050b47bd4643a7ee1290afead463ea331d7f4e746d4662a6e0b3f050987ffc117eac190f698255416aa0ad5041985f4c3ba616ff04f387fbc3b3e1e930fe38309c144e16eb0ef585fac3bb608bb0af58591db8320b751c3c8200c2a560b2b0f95828cc2a661733526085e2c16e60b3304e78c9c458e2921922698973410ae164d4c74648663ffe17250e9295b9c2e5e0a6f449492fdbb8331fff50b8907843ebdac19e9f4821342a6e0b3f4e74874fc180217c90fffb84a42bfa0823580c82e043e5209e7060bbd9c57b12080348746c0663ffefbe90b7f87fbc3b3ec2e905ba8593470f20803057a8215c2a560b2b0f95828cc2a661733053985e2c16e60b331938b47a3f7d30b5d0509b3da4107a0a9325228771c3bd69fd12181a13a3a7d30b3f4e7487cfc2a6e1fff6e74823fc13ce1fef0ecfb84a42bfac2e905ba8e1e41006152b059587cac146615330b99829cc2f160b730f3582ccc64e230691638b47a5e9d20856e8f4c7ffc2d0aa4c104e7b2ba550c21fbf6d74829bdd3a2096d0b5f8e1bcf7361deb04e382f1c184e16eb0bf5966ac188e1fdb12e69134bb5d347950f7189734dbce1fe2e574c7ffc2e4a1d250b97829bc8f2a25cd2bfb99fd385d31fff0fafab5c43a4a80e8ee74c7d9d9ed19ce98fff85b9c196e097f0bbfb3da3e9d31fff62748799c186e1d9f052fadda389d31f3f7c74613a73b1216defc74fa3a411c21d3f4c74d352dc251e8e98fff854dd41d290e96bb4823fd5ae21f5ec874c2f9d5ae21566d074c74955ed280e98fff8279c3fde) (ReplayFast.packedGroup 0 0xa8f05e487ffdd8b20a71051482a9c16ae0ab704db85edd6e31ec598b77b266418da))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103)) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [45, 65, 78, 90, 99, 113, 120, 169, 193, 206] := by
    by_contra hno
    have : (neg 22 ||| neg 32 ||| pos 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 45 : Nat) ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h45, h65, h78, h90, h99, h113, h120, h169, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b32 b39 b45 b49 b56 b60 b84 b96 b103
