import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348867587) (leaf 4496351235)))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379)))))) (.fork (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 1105927)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057)))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 110512261111943) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 118482109704489460334379140)))) (.fork (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452418818180) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 95118293082253))) (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 25840603750407))))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370723237347941498886)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 79724190736521)) (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114910844559503)))) (.fork (.fork (leaf 114908697043081) (leaf 114910844559501)) (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 83418980840616371454885892) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 117110136316053) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 122109330011296305306026116) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 30238650327047) (.fork (leaf 84023517546408279781031942) (leaf 118208171548823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 1253401) (leaf 18143619768341)) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48929945329673))))) (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 119309428007063) (leaf 119309428007049))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 86441664369572614550765582)) (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825))) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009)))))) (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 125905692598437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125906229502117)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 56628540137479) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))))) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005338427527) (.fork (leaf 127550160291368085293949090) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 57727649128485))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 24741897609229)) (.fork (leaf 59926403964965) (.fork (leaf 33538124849165) (leaf 59927477723173)))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304812884133)) (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (.fork (leaf 96218744414351) (leaf 105015105904783)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 105015105872015))) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737)))) (.fork (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766673))) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 29140480991253)) (.fork (leaf 64324987412517) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 99517816152213)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 30239992635415)) (.fork (leaf 65424633258023) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 106115288719541)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605)))))) (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592305))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734412128261))))) (.fork (.fork (.fork (leaf 55530505150469) (leaf 125908377215173)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 56629748359175) (leaf 56630687883271)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 118211393151111)))) (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729796874309)) (.fork (leaf 57730333745221) (.fork (leaf 57729259970569) (leaf 57729796874249)))) (.fork (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 44535388921925) (.fork (leaf 51132458688581) (leaf 59928551710789))))) (.fork (.fork (.fork (leaf 42336231399437) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 59929625468997) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523106831) (leaf 43435743043599)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 131406606491791) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523156041)))) (.fork (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))))) (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 102158438020455122562727954)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981)))) (.fork (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 134704470319253)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 122610110881991)) (.fork (leaf 122609976631495) (.fork (leaf 135804653068499) (leaf 122609976631447)))) (.fork (.fork (leaf 135804116164759) (leaf 135804653068487)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))) (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753)))) (.fork (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 103972048137830297584173128))) (.fork (leaf 103972048137830297584173080) (.fork (leaf 123709622509781) (leaf 119311441764553)))))) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470702081848601379020))))) (.fork (.fork (.fork (leaf 1826911) (leaf 52232641437727)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186958) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 122609976598687) (leaf 144476007398866557538517150)))))) (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 123710025113761)) (.fork (leaf 123709890961617) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264549)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 57731273269289) (.fork (leaf 57731139051561) (leaf 108807751488355205487820840))))) (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136905372803273)))))) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 147497805479605312215908520) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (leaf 139104127590573) (.fork (leaf 148707174052606756505026764) (leaf 148706731317236538923385004))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 149311710744885116767158446)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192074449))) (.fork (leaf 132507191877809) (.fork (leaf 132507057856721) (leaf 132507057660081)))))) (.fork (.fork (.fork (.fork (leaf 132506789224625) (leaf 149916247450678124873580752)) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 2007157)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213253971786519461942) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))))) (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 135805189939383)) (.fork (leaf 136905775554793) (.fork (leaf 136905775554745) (leaf 136905641238745)))) (.fork (.fork (leaf 136905641238713) (.fork (leaf 136904835801273) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8389615723) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833435) (leaf 8255332443))) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 17114816755)))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607285) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358904001) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817))) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))))) (.fork (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227341)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))))) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4227405)))))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4325717) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4260185) (.fork (leaf 4325721) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4309349) (leaf 4211047)))) (.fork (.fork (leaf 4227433) (leaf 4309353)) (.fork (leaf 4227437) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4211067)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687))) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4538767)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4538781) (leaf 4407711)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4407763) (leaf 4522451))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))))) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4424169)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4555247) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543863340))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))))) (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))))) (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))) (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664421904) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))) (.fork (.fork (leaf 131951059927056) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 12080021523) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13825064979))) (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696)))))) (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13825064995))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))))) (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 116559507521576)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 113261241024556))) (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 123156845821996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (.fork (leaf 16308863020) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 123156980039726)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 116560312827956)))) (.fork (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 14698332214) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 131953610063926) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13825065019) (leaf 13825957966))) (.fork (leaf 14227767355) (.fork (leaf 1794107) (leaf 1531995)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 116562057658446)) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 123159127523406)))) (.fork (.fork (leaf 13825302606) (leaf 15772270670)) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff961b514b40a5b08a929941af7284b4218e0b9750ffc586d452d0296c22a4a6506bdca12d08638548f396d583228a734550a67e584644fb0295c0a5857b9458b96184b08143921ffc5830025a01410b0a807f8039603ad80f0c07c003e883f6c9b5a3b7e0ffc1d202c27b523caf121dca1ffe5830039a01cd81cee0e7a03a2838bc9b5a39ae1ffc0fff2c1f81d09af780b26af7f4a19af8958322c1c94391af78548f2be2d7bfac18160c8b06804b42bde582e87ff1524c75bc3ff8af863c3a1ffc57430ff308e6428f218e91ffc57be269415ee5162e5804421484f310d5c86b1435a235780d640d6a036c836fc1c2e07120388037d826e657d46a47874e00ff0072c075b01e180f8007d107ed81fb81dbecdad427f027e81eb48f6b428857dcabe895ee5162e08e6428f218e91ffc57be023c811e8afa8d48f03fc01cb01d6c078603e001f441fb61bbf076fb36b509fc09fa07ad23dad0a201cbc25b3072fd1b348d9b4367235780d6006b206f781b681c4c06e10297228d80c908622031b29a9d13dc0482273f07fe07ff02c987f7c1ff81ffc57cc07f7a2cdabdfc3ff8af7c548f03e081fb89a500596a917467e059b468583ff03ffc1e2cd48f1cdd065eaf730ffe2bc407d2848f03ff81fff0c560ffc0ffe2bd583fb81fde87f9075b83c380f8207d203f709940a1c88505a91707fe2a469524cae8657882bc2227d814ac514e68aa07480af3ad48f07f3579987ff9533c1cd6a683943307fe2a4786e711ff40e5f075f01e281e2c07c503e303eac0ff4578903b921410ad383cbe0a0b19fa0ffc0fff03eb3523c73dc1ff81ffe577d073701cf00e820e87ae7907fe2a4783fe81cbe0ebe03c503c580f8a07c607d581fc81fcc07fa07fb15d11aeb60772633f212d0137c13cc442b01ab90d688fbe46af035a81c2e0df6233f95c149b5a8b1a1b9d8fd7828f21ff808c80429084a23cbd0d5c86b16b54a13f013f60d5e035903db91ebc86c2036c836fc0e20574504558144232741119a5ad5beab9fc1ff81ffe0ffb6a47874683ff03ffcae76548b0e8907fe2a4783fe81cbe0ebe03c501f141f5607f203b9319f9096809be28a726e7111cc88ef25b681005ae2e8d5e035e036681b7e06f4070b812f10c708c6f4e40a1be11bec86b006b501b780d69528a0c7487fe0357036ec1bde570526d6a2c681fae85a51b9db51c196ce0e1a470da19080d640d67a863051e42db21ff809fc09fa07af23db996cc06384637a311d351c23990ffc04642a67b523c1ff40ffb072f83af80f140f1603e283eac0fac07f203fd023bcad588ade056d15b44ad9288e644df071f808e28470424001204adb48d5e035754c48200a1af01b340dbf0447212f10a5c841a04d59aa7ab64b19fd1bde8df646af035a80d8406b4894b051e43ff07491ad5289fb07af26c19ac1c06c246c32361d0d8a8d5e035801ac81ad406ba0372837680de00def070f036381c4c0d7b0370837ac0e1c0ae6ac6351234f4b21372a5fc1ff80968569c07df314013738042a052d829583d2c8d5e06f78d3a5a67c1518acd085e51302a19780d3c8d3e4350214180cc40cc706670335819cc06660cef018e9ad009094435721ac50d688d5e0359035a81c2e071006fb13d5823921ff811f6436a0477231bd0c70af39062f0316c1edcbd0207af359bd137607a2424d43e283ff145393a588ada21ec1560487c41e8a0ffc55fd07af22818a9a6560e2b24a42510d5c86b146af01ac80d8c0701070b81b40696a84460222016d9155608ab0288012158648909242d30316c32088c6f45cd8bfe8d8321b091b0c8d874362a35780d6006b206b501ae80dca0dda0378037bc1c3c0d8e0713035ec0dc20deb038702b984cd08ada0473223bc115605102b11a1114090a85b008493584518b604600637a47c8587423990a5cd61a448384249ac22888e428e01180220416d90c748b664d5e22d6818bc064842e4272d69bb416c021248c5b0b1108ae031215828212957b20b6c86ae46af01b080ddc0dff070b8237d50e4b9e245dd82f99173c652a09c8065e028315755abd890944357235780d840dc7037701bd008ac05a52aeda237d160e2d9a0c74845602d290da808e2b73b43612361d1abc06b2070f037ac16cc8b5a03242e4200c4231ba1556045602d282bdd15ec8c460a7507fe07eba29acaa4a514e4e9622b68ab500f6e4200a11840c6055b7023821b090d8a8d5e06b5036b81b6e06e506ed01bc00e1c09c605730bce56fe08589441d11f28212042510d5c8d5f46b3235780d600d67070b81b980de20ddb179ca2b9823e4162611cc863a6ab307819ab028424084a211100d5c8d5f4358a35990d688d5e035801ac81ace0d6a036101bd01c2e06e6037881c401bb60df60573155a011be8481024102d9916b4064869bb2e43c23e43875462f0589aab4011c10d848d8646c3a35780d6006b203570367c1b2c0da606bd81b8434b685260200a16d910d6088e440d262742dbe899642e931b7845f81182aaec1479136e049a2a9726779108c0cbf4330019e4ffdc16d9aa9490944236011100d5c86b14c4a835780d6406c6070b81448090a9092462d863ad18de85ce18dd04016aa3a47ec3614100508e2d5304293021ac23f608e642db21af00d9406d2037a0385c111c848205b326a9d0b0c09a70637a31b9132c85ce128d04014d30881a82002c7343b4c9ce82a7181294080c8867022a12a18200214790ffc04d90527826ec09b807a243d3212680a1831cd2a79a1164aa12846107b72129412dc8679433d219800cc40cbf033406778868654e3080d07fe23359528d0a3c84a5028a825b90cf2867a4330019881a1c068504f5a313c696a3008084a031b908e28c37044f04ea820035381094a096e433ca19e90cc00662065f819a033bc434302033538c8cd654c008e10ad60e96229ec54dc1ff81edcd4d74361235781b5c0db704e3018c027c411c111be841e044f2d3d8809a75381c3cc4a90e2107fe07ff839b80e780e7b03a083a1c0e888746065f0141aa45d52551b3c8d67036244a59a5a909486af01ab80d7454b902382c0146c3c100511ccd4ad46c3b14ac0d640d7b06f582da9120e088f420d04408200a239908e291a8424001bd910348d67020d01af8447c11847b742069080288e6431d220d812be04ae044722418120e052e45b32196451dc100533d212f20ffc0fff075fa39a909c00570a29d2647120f514eaa01b5048a894d48553238907a6dcd51dd0a5454714310816900c70870c470d21ac00d640e2606f58f025183e2daaa29c857002b6015b8896e546f02d28edfdb9dc23990b6c863a47ff819080c4205a4031c2385d0e188e1a46af01ac00d640def06fd947011c4c06e104778289c0a5c8650460d017f00b90bb562a25839ad9632d44f244d488b8200a2069343e04190bc90456a3a7063a47ff03ffc1cb4074253280a8d515b650e4625b84f3090e21cad2a14a19080c420638470ba38691c36cb6606af01ac81ace0dbb037083678097888e644778289c0a5c9bc0147708e642db218e90c90b73b462d838691c3686b206b381b841c1c0d9e04bd223bca828052e428e01960352085d20c2505260d2d1a6282f80448917be0def46af01bd0a8142650a1c9109d699f928640c20057002b6146e2342d4c28a694d3cd28a734fad0be0112242f60306ca1c88def437c21be51abc06b00359036fc1c5c071002972289c0c7486485d6c9a96847323ff81ffe53e203a13439115b6042929e7d32682b614c99144e08e6431d34f4918b651ab0324238791abc06f402420120416cc858611bf08e64637a1211dbfc71f8090211c61ffe052a08a92991c4ca084e004dd01378137e0734039b039e81d0c0745071781ce50e70d34b29dc215b00b5875c20c748fff29ae21838183e056e039f34ea4a7568642062d831bd3180ee0a0c74d38f0c91051e47ff8387930648d5e03610385c0c70af39061b8311c1cec873a427e14e41113c2797434221a150cc00662065f834ec0cf419de50cb452508e3537546af01ab81bb406f006f7837ec15cc53764386238690d6006b20713037aca6fc109216cd040142db216c00ca0862002e42206918bcfbbe394816da0a3c863a47ff81b080de80e170637a18e15e720c5e061b8f40819340e76439d22d9909f8049a02c3011c111be841e044f1459924789e5e3ae08b5a02db218e97882c6d1062f0f9706010318602e4218e13aa806200308a1921718e305e0c20c61e1ffe53454270026fc963239aea29cd33f299ea17c0a1c8ca198d0b0ffe120f0e5a828f23ffca64a9d2002b8015b80ad80734039b039dc1cf40745071781cf91cfe8e6b658ca2c6809684d71427f01ce90a205190a33d051e47ff03ffc0ff0072c075b01e180f8007d107ed81d09a1c8cd2543f4a3b7d09680b1a26b8a13f813f40f5a47b5b2d9818de863843170317de81414790c748ffe07ff81498149e514e643414b600ff0072c072d03ad80f0c07c003e883f6c0e84d0e46692a6efc0fd28adb025a112dc27981cad0e3f14b881dbe8b1a26b8a13f813f40f5a47b5a28d896cc0648431106388200a239908e284704240020690834041c044726eb025e43ffc3a40241e0e96215c00adc056c039a01cd81cee0e7a03a2838bc0e7c8e7f690bb48dd080288e647ff823bc11560480024101ce9a54c9122460f037bd0df086f9437d237d91abc06b003590359c1ad406c2038901bc40e201ad506ed81ad0894a8ae6040d21180083216260802851e42db218e91ffe44b7040d349711abc06c2036501b480de80701038281c241c2e0b664637a18e10cb252784310019300c248bbf02e421be10d600e072252a7061083c1d4f179c8133809a81d2444a3039d9133451a50f03226dc0a18049aa4bb051e42db218e91ffe064846272387d76f00460179c81740174e06b00238239d913360e07020f0753c13ee1e06621d27491136e050c024d013385ae9475a0c748dbb06ed01bc01bde0e06070f02b98a4920b6646f5a1bd90d640d67070d062ed1c1e0638465744b88200a16d90c74865928d58192108c00470420c816250c600c5e051da17210bf8062028b6262e031c410050a3c863a47ff839ad96328b1a025a017c09ae2c4b7027f027e80e748e76451b147dc0c908622040d218e112be0e17470da35781ace0db706cf025d9118c063004ebb7f0828f218e91ffe0aab28fa039ad96328b1a025a017c09ae284fe04fd01ce91cec8a3628fb819210b4c0622031c2385d0e188d5e0358036b80d700d8e036d0a191090a893e086d0e1e46af0385d79cc10050c74d1db46571478d1abc06ae06f78448818de870e46b501b1408e288df4ea7820be8d3c10050d840e170238a237d18de882f02f851a78200b46ac08e288df4417d1d593029da68200a47ee8e24100511cc863a448b01964a3560471446fa20bca3888d5e06f7844880b0c0461a2fb04016292a20690be112de0c748def070f044880c9085a403108f4f05b3546d008ac05a528d70b66837a237ad1abc06b206f78386a18a42d68a35651a908e306c24cdd517e846fa1180080291fb8a4b0401428f23ffc13f6073a4d83222ad71ec18e90a5c99a646dfa1b850dc48d5e03590359c1bde0e06070f038681c1f12720a5c8dbf437021b850dc48d5e035801ac81ace0def0703038780e040e1a07079458c0c709d54316f44bd0c75063a4c5da669918de86b2070ba1ae41b1e0dbe0388042481abc0a3b4324314b11bde0bfb02db238381c4e0612432823038e5141479136c04a5096d05b6431d214b9334c86e1437121ac81ace0e1a0707818e188900648462d047dcc5bc1ff81ffc0fff07fb23fb90ae03a1e0b6c863a43ff03ff81ffe512342e2017140b8c0c8e06478396c1cbc0eba03af03c3c1f0c0fa707ef83fd916fc0fee4743a32f8092210b34382a35780d5c0def289503cb986380771484a02c9899ec94c04ebc077143ef325f113ec1b3d8d990ffe07ff90c58a08450cf287234348a1b0d0e1065f14424a228877c07bb11a8078fc3ffca21e510c47539441873dc3ffc1d2c51061cdd46a0234421d3288341e140fa046a01e5504016875343f908184f78286a210a80a0d4382080285b66875a297814cc0a67029a0391c0ea40efa03dc83e7c0fa807d8020401700170c07914593c66fa3504de1a87191a158638079127bc0950286a5265a86bc3ba986381d92a1b6100608c850d7686914361197d42de0812040a23500e3e83ff50d587ff03c3a7df43c5a7d843bf88d401e4a0b6c8b8e05c7c6a183ff03ff81ffe04b42856229781c8e072503a903a9c1df407b907bb03e7c0fa007d243eb21f600fb20e7b465f142bca16c842905939e9a828f23b5d9ae289fa03d9217c0164cc02613ec050426d68ed78200a23990ffc0ffe07ff942110812085b023e023e80e30871a071d01c840e480e56072d21cb80e608e671355a32f80d7886be46bf235781ace0d6a06f7838780dec070808950f5150b240e4e66dca27d80a0848211c6d07fe07ff9414ca0b2d06c039a01cd81cdc0e77039e039e80e800741074301d110e8c0e2f13af01cf98e388fff04fb01410904239ae0b6c863a43ff14169171e0619030d019140c8c0ec605bf81708190c0c8707fda2aac0a0a05f08e034fd78d910ffe03fc83c380f8207ee0ddfaa3587ff03ffc0a581013641f838790e208d5e035901af01b3406b1037c819781d6e0f0e241887428200a1ff81ffe0b1727e133f59a06a840c071d83c591e340e6e465f4fd783ff140c01ff607d6032f46c887ff832f8a03e8a5e072381d481df407b907bb03e7c0fa007d403ec839ed8f86850402149e9a847323ffca018847c047d01c611cce26ab435e21af91afc8d5e06b3835a81bde0e1e037b01c202254f5161ffe4ff7039a039a80e6c0e77039e039e80e820746071789d780e7ccdd00735a14100be01c5f0ea224eb05c4e2daa0b6c863a67eba18640c340645032301cc80ec20ec6078b83e3c1f5e07f407fb82dfc0b840c86064393f781dcecfdf03f022159a49c151a7ed423990a08042909d244f582321208513ed1a7a9ef13df60ffc0ffe07ff83fbd0ff2072c072d03ad81d6e0786078701f000fa207d203a1294c01dbecd282692a9d7a6e843ff89f2a4fbd24cb113a8795c3ffc9f608cbe27da21c941d4e0f7603e813eb473dc3ffc8d400e6f471f4f9883ff03fec0fad1a0e080285b667cc2297814cc0a67029a0391c0ea40efa03dc83e7c0fa807d803ec810200b800b8603c8b0c708cde3b5e8d40079927bc4f828200a1ff81ffc0fff0206038ec0ef80785078723c591e340e6e4775232f89ef0431c077f21d9108547a6e8d400f2a078f81e490e9895024ebc4d4326a803aa81dfd34c20a8c4f70450703a7c1dee0f7e123711a8078f53da51d4c0efb03dd03e7848dc46a00f214f62444b01d241d3c0758123711a8074bc10050b6ccdee424901258125c092f024c01c700ef8078403c281e200f18080f02e082e1c9d728b17277f81e019e040776677a0456811cc863a679b235780d780dbf037a0fbad16d485b4465781698120e04840324211210a5c8e1f5c63456b835d036ec1c0c0e1e11e7214790c748dea46f5a1bd91bdc86b003590359c1ad406da0381038680d7c0e0f06e3118550c840a27029733c5c0ec8cef2458d027f88cf81e0a0a3c9e9a420f010a41dd4cf0a4eaa01888184c861443bc2305d0bcb3c0e0a3c863844ed0f6900bca0778451da27edc4fc21ac0a243e13132d4ef5443581448132c86d246d3235780d600e1e06f52bc8a778a27d80a0c497c0ec9115a031d22aac9d808d5e06db836ec0dd40dd7070f02aa857908dea46f5a1bd91bdc86b003590359c1ad40702071301b381c340e0f06e313b380c9085a6234203ba98638076442d60990e765c18e90c840c0f3b43063a43242289c0a5c8a3b676227551ed2418510ca08632023084f9847321af00de83eeb45b5216d1159cb27211cc851e66fd83ba98638076466fea10780a0c0b362734b3a4416d485b442d7042490d640db6070b038689d30077644db81694090405a60242013b00ef08c4e04fd818e10bca847211cc863a448381698090806484b148996837a237a91bd686f646af01ac00d640d67070f036980db407020713038681c1e3dca028f21dd9136e4e764e01875500c7089da02f281de113f684720a3c863a461321851181e05e50324284710b4c0a2704fd819410c441de20a3c8780456b9393d09f809fb03bca1de19cb68dea435801b680a2008ab09d9063a45b5216d14cd08d5e27280fbad195e10924359036e8fd34287def75387016d485b46368818e99c5085e50f2f2c4083b988d17434721980199c0d3b033e071281ddcce350613232bc0b4c0648470f235780da4c6de0c74864e030604cf91c3c8e1f46af01ac00da40dab04d7a41a00a4c265a0c748aab030a2309d7a8a864e070f2f50c1abc0701070b8f838300418e90de88dea46f5a1bd91abc06b003590359c1b540e1e06d3038681c1e462c031d2797962041dcc468ba1a390cc00cce069d819f038940eee5ee1af7240c1025870c290506059b1e9aa6f8a1410085204ba436721ac81af60deb022522c9c83441d91904289f68f0f4de8438c81c800e54246e2350071ea6ea91a800f2c077403ca03ca81e3f378208c9377e3b45377239e21d36084a4517828f31a15904289f604fd0717c3c241e3a09684dc443a503bd81e0e91ba11cc851e431d211908efa47834285028581efe48645f78027e83d851df49b78875007bf84d540ed4c86444fb4dba9237211e047351e892374100511cc87fe07ff8102408f808fa038c239780e60c3130e1ba6ab82db21ff81ffc0fff26cfa17141cbc0ff647f723a1d197c057013af127343ef410050ffc0ffe07ff936449ae28817075ba3afd1cd48cbe02b809d7897b23aaa080288e643ff03ff81ffe04090205010c00862047c047d01c611cb48730618989078197c0448435e21af91afc8d5e06b3835a81bde0e1e037b01c2022543d4542c9125f072742bec080285b643ff03ff81ffe4d5c4299029981eec07d003e921f591cf685700248832f89abc4b231f2d059202f8befa83ff03ff81ffe4d4f478723c591cdc85700248832f84ebc48641dfd0fff9a8b07fe07ff814149a3c4d282692b34e09a864d3d47f321d059a7c1f720ffc0fff03e321cf10f789b9c4ebd0fff269981ff81f7c85999a6b07fe02f8017c87df43ffc9a5ccd30039f215b939241244373891ba0ffc0fff03a223ef909221b9c697707fe07ff032ee416c1ff81ffc0fff07f7a1d091f748adf510d040145b5a16d90c7487fe07ff03ffc0a8c4bd903fb03fbd0f8207ee03a126efc932a8cbb151aa2afc15ae4c96225b92d9c27980f6b6671a20fc99ae8536053582a580fd29aad1b9da2ded1c2e8e1a470da2ea81abc06b206b381bc01bde0e060707036780b90897a425e2174810348612441d01070095c1c18060ba32bc2c543ff891f407e95b9db21c41c2e8e1b47ad235781ace0d9e25a804bc8239214791ffc1484465fa1985198c86644333219800cc40cc703328333819bc067403420345c0d500d0f06730341c0d40247f264c01fa56e76c871070ba386d1eb48d5e06b3837bc1b3c097a425e2126409484ca14233022d811dc8a1a027532cc416d685b645bda30f917542d5202e4224fcf034147916d69cfc428b027ad99328b6e02eb46b2a5990b6b8239322e428f411c90a3c8b6b47ff130c598da059003f4a29ac91f49484441f832fd0cc28cc64332219800cc40cc70332833780cf00d0f06ab033981a0e247f24562229c08a204660270823b95aa0851604f322ed812ae8c57421d016a9b0dc100116d6853c045d931748d9ea69d162d8c8dd0a6c0a6e0535930b416f68406462b1c65823922dad0c7294844211020fc197e86614663219910ccc866003310331c0cca0cce066d033781a2e0d1f033b019e01a1e0698067301ab01a0e06940350091fc96e004694e32a15c418ac062a122982ded0c8288aa429b02d180bf2047e157d0ffe07b5b2d980b2130b211751d1e08008ffe03f4a29ac8d7a0afb0318018d9186e4bf0260a123b056584c180203229ec15348d174330019c580d411c947862475533508ee8239214790c728cbf4330a33190cc8ab3f433001988198e0665048d033781a2e0695033c01a0819f606ac034a023593f900a9a42b901164121c090f053d0b9e5483484ac02d081905180c243a47b90639431d23ff8083c14844e5e032fd198c866443300331c0cca0695035601a500ae42e79457721684114e064147ad21944d5c41ff81ffe4b2307fd83afc1e2c07c603eb03f980ff40744633f21244137c04b4243222b583a588505032f12db496dc841e0a42220fc197e86614663219910ccc866003310331c0cca0cce066f0345c0cec0678068781a6019cc0d07034a01a8048fe0b260239214790ffc4b6f65bb92e881fae8a6b917307fe1b9db21c41c2e870c470da3d791abc06b006b3836381bbc0702071303678097884a4256c811a59712089e25bca29a80b4a4b7876ff051e45b5a2aac08d29cfc57a50145813d685a502eb0edfd16f6862105138172417fe194296631aca0c422bea0ffc053c25b803f5d0ae2487112290f5e8535c8a883ff4b6885934b6a8e59319fd205a4f320ffc4b5f07b72bce51c2e8e1b46af0359c0d5c0d9e09e6116d83ff02bec91f40fd75b9da385d1c368d5e06b381ab81b3c13cc025e321c41ebccb4d465fa9b6066352cc092ba4b39466f2337d0ce086600331019940ce20cfa0683034380d220d26069d0355c19d40d1b123fc9c785b5a93910ce28660068b82a6914f40b7b42e49a1f8200211c91a768d3e52bca97580cc00cc7045b0101919bc0ce611e188ee87ff832f892f80e6a073701cf01cf60741074301d1a58bc3ffc863839be93228ad60e96215b0943284b41341826fc0be04a2d2585a247a46ac3ffc96028d3e4350295e5198e0cce06730199894ab2b3e1ffe4ad846632331c19cc247f046b2235d08b2089e256c839d9123c04014593122690c602f39625b862ed1c2e8e1b4359035781ace06b906c7836b81b6e06f006cf0206908028419020c075cd0b14897644e32275a517d1ff823943ffc959c1bb5468ba19800ce2247f252a8235990d239da1ffe4a8d073b27154958e247f243488d682002100516d685b647ff819c50ce4866003310345c1a1e4a980203229b88d9e0a9a647d029dc14f40b26073fa2ded896e373b42e482e5c10348e1743862386d92140d5e03580359c0e748dda0378037bc1bf60e2606cf121c50b90c9224417831780b626a9a0a3c8b6b453d81170153488d6429b0148016f685d605d789eb8200210051ffe4a554338a19801a2e4a7f02032104414f60a9a45359281473fc100516d685b6453702a6914ee0a7a0593018c05e728b7b625b862ed1c2e8e1b42e4820690d640d5e06b3840cc306408c6035c8363c1b7c06e106d7036dc1bde0dfb06cf025d909f4b7f042e4214a00a34279404e32275c127c8ffa0800840147ff891fc5a8a08d6446ba39fd08b2089e0597922690c60373b625b862ed1c2e8e1b4359035781ace06b906c7837680de00d6f06cf0659c080c8452042ba1ce90832095f0d53225d90a2005b102d8024fa2964337919be86704330019880cca0cbf0338833e81a0c0d0e0348834981a740d3b06ab833a81a361484123fca18a18e1d248200210051ffe0abf056b86ed50bca260508a9039bd4d064998073b3280d14dc0a6b0203239fd08220b2f225b881a82002100508e48b6b42db23ffc8d9e0a9a6476029dc14f60a7a073fa164091348630020322ded6e76c4b70c5da1724172e0e17470da20690d6410330c190c2601abc0d67046301ae41b1e0dbe03708389c11dc8dae06db837bc1bf60d9e0243075cd09f485c844bb2271913ae052813ca0f30d1ff41ff81ffc0fff07fb23fb992f83a1e16d687fe07ff03ffc933a07c607f301fe81fde8744633f2124409684864456b074b1376a85e5032f1268c8d9e0a9a6476029e81fae859005bdadced0b920e17470da35781ace06ae0d0f836792044100108e4851e45b5a18e51ffd253e1ffe4998218e1265992f839be09684989932b0ffe90650cbb02f8126413a58091e90c90ffe07ff81f040fdc0742551aa2b6c7e3c3ff8157e0ad70ddaa17941976497f64be01f040fdd25ea1ffe073c03a0c97a8248815c24324100108e4851e45b5a18e51ffc0fff24ad01fd80e84c94f05b5a3ff88d9e0a9a6476029e80fd2859005bdb12dc6e7685c909e60385d1c368d5e06b38687c88e4100108028a6e2e1f091e0200211c90a3c8b6b431ca3ff890c8c86802b8124e10a6c0a6e054782ded080c8bab02eb0255808b8261604f5227ad09c28a3e0517014580c828b57047722d180ac4845002ac08ff820022dad1ffe46cf054d323b014f60a7a073fa2c98080c8b7b5b9da1728172e070c584c01ac01c4c3cc30f032219d1fac1001080285b647ff8715432ce0406453702069083004190417825d90932490a039d212800b908c5e0d53217910b600c1a1f7e3b7f828f21148920c852211af0b6b4229093914d6223da0338a13a90cc00d17054fa2a69172c5bf208008b6b453591af491b848ec0e2a8aca50ce28ce643300331c1a2e0d2791c9040045b5a33790ce086600332834981a360572054fa2a6914f60a7a020322ded172c91ee0a3c8cbf559fa1980123408b6066f08d68239214791ffe041e0a42220fc197e86614663219910cc0066206638199419bc0d17033b019e01a1e0ce60683891fc912e8a6b244d039d991500b26245621198114e04510270823b95aa0851606278279918de84a4088e8e1b8239211a53a0688b623090472428f22dad23f288bb0234a229c08a204e104772b5410b52051602eb46ce85930bce5896f22421ffe0e7f4597912dc22b4488e5b9da386d1ace72ba6e76c88b4513bc1a9b9da385d0e188e1a470da35780d6006b206b3836ec1bde0e260370837ac1b3c052e425e216d90b4a0b665dbfa2d680c420a3b5e04a2578891ca1c91c2e8e1b46af0359c1b3c097a635f04bc92df847287ff03ffc0fec85701d0d07fe07ff03ffc90a28be7039703aec0f100f8703ea01fc00ff48ff703fb23a1909c00cbe123710c703cb41ff81ffc482c42960296c20268e1e4388235780d6406bc06cd01ac40df2483f241da1f49197c1f5a0ffc0ffe07fda32f83fcc3ff81ffe482f465f039681d6e0f0e03a1320c486383cae27981b4122cf07fe07ff019787f7c1ff81ffc0fff241083fec0fac0ff607f7a1d118cfc89be8d910ffe07ff91f0c86380f2a078f81d301c7c0e6f479701e4422a40f2b43cc83ba80f30480b458b82c681e4e909d5027c6a3823931f150a020a0703c723c6d8fec841e0a4223319198e0ce623fea22d8fe4c96dd114e0f27459786ecc22442d78213b04005027873f515ae47e9429e0b16c8d9e88bb134082a7914dc25868d4908e645b5a18e915560b2618c311b447cb846a302da22da98a0a1122030a2309d213a05a802d001938570c86010793aacb414d646bd04538241c0c00a66e4224217240cc0086e05bda1a4414f415968e368b26630f09bf02db218e91ffe477d23d5a2e38171e0619030d019181cce0ec603a3214140be00636470ba38698ee28d5e035901ab81af6990a1ffe479f439101d400ef80f7603e201cf10a0a137346dfa49a9317416d91ffe479942e2817181cbd1d36080285b647ff03ffc8f168a660533814d01d4e07d24204039ed8ee28b267e290ffe23c323c390a0a05f08df9477142f80813d51ac2c5c16340fff02f8091b85ca4a8d61ffc0fff072b81d680f0a07d003f721fc41fd607414dd0a14152fb410051ffe47674204810280e308e5e073389aad0a0a70de0b6c863a47ff03ffc8e4c475245c702e3c0c32061a032203b1816fe05c206430321c0ff2874647ed21414165f1a7a0b6c8fff23a4a17140b8c075e0743a14140be11b320be005058e8d25864c2d0ffe23a021f491f368b2f233c909d8200a23991ffc4733440b022681136044e075ba20381d5e9c5f0597ad2f87ff03ffc8e5a07f807870a88c3a151c6d480e878246cd22cbc1abc46794cd10ffe07ff82b9c8e240e6e073d81d091d0e07460282817c00b6c8b261e20b1b44630c3008062f01851224e18e211cc847802db218e91556050502f811c01171c0b8f030c818680c880b7f02e103218190e469b0c6d0ffe2379a3c390f12240746cd21b391abc06b2070f037ac1c1c0b267a8b08e642db218e91ffc46cc43e923ea80b800b2618040f97018deaf39031c2316c8da206144eaa219300c908e1e4388235780d6406d9037a01c241b5e0b6a462721440090409c7049f04ec8382b140c707cb16d74bcd3b812ae279a0b6c863a523722fb9218c1ff81ffe0730075f83c580f8c0fe603a231a0d164d1abe0940687e1a768d3e435021980198e0cce066f033980ccc247f0a422d4585b5a2b5c383615320a0a34b509e6072c83ce48deb437b21ac81ace06ce035f1167930b0406837a266e95f0c1e65863845698a1b0aab02f8031b91c2e870c470d2386d1abc06b003590359c0d5c0dbb03750375c1c0c07020370838381b3c13cc0555118387ff839bd86391a028a1a1d960be0901e0ffc0f2f633f1154a286c2f78dddc1ff886383cbe8cf29c5f42f80eea837a237ad0dec8d5e03590359c1c3c0e1a07078f500613c239911de08fb23349e9b83612c0186c3c1479083c042a07cb3193113ec09fb027e01ea90f6485100455919684cd08461301706f446f5237ad1bdc8d5e035801ac81ad40e1e036d0361c1b8c08df4d5b852e8283018e98ba886f446f5237ad0dec8dee46af01ac00d640d6706b501ae81b3e0daa06d7036ec1bae06f0070f036381b2c0da6036d01c081b0e0e1a035f0383c1b8c462642f28309d0c288c6f431c2195888b418e98bd207cc6302918300f3884a2230aa1908144e052e4587a11b008c209c7051da13b22f5c23990c7486484ed0219600c10052e422002418224414486394bd70429721358134e09ab7b87063a499f218e90c8405a60513814b98bec8441022027678090a84ce03ce222ae2f5423990890b1ca024001e7111be85860230831b9147686220267076983d5416b00c748acf42b42990c181e044104bf819210b4c0a270242a14b9113c08ab051da25180f5484f004cb0b4f43ce4239916d485b442d001694090409070242016980b500f9b4535917191abc99a20c7486bc0361036fc0e0a0e1702242237d0a5c886e022c814500cb20648470fa1ac01aec0e0722b58309d184cbeeb42f2817e00980105705b5a1f3108808afb02c30118415ae09a7063721ec97bdc8c37024c915dc208e8a7a22c9b16450d2a8d2e4330019941a760d4605cd0b7b89d921980ca4c100116d6c58343300347c0d420abe45cd0206c16f68aef469fa15c90cca1a520800851e4338833ac1a4c10c142b90122515de8a47040d84c2425cc10011a2e868c4330019881a4c1949434801a580ae40abe440d8aef85670135860bc16d90c7487fe07ff915490c32061a073383b181ff68746465f02c9c11cc932905b52241c0a0c13a0484a21ab91abc0e1718dd08e643ff03ffc8a86885b023e023e80e308e3a039201cc11ccc26ab465f10bed73bc1ff81ffe453842960404d197c0e1e475f81d111abc1d4e2dd707fe07ff914c88a6287c64ed1073c85939f8383ff03ffc8a2c074462902f1b8555a3cf83612361d1abc06b2070f037ad5e4410050d6c06c20216220bc46fc2cd80a0c11224e2f875111bde8b6a46af01b096ea42cd8f3d41ff8164e451249ce0ebf9a5a842500a0c120808ca118983ff03ffc0ee48ede03b503b5c1dce42ec1cd706bc435f235781ace06f64cd107fe0dce113d01f7c842a02cd079e90a581013470f2464c8edc4e945b5432f824a80506047324e9016d493a5484a210a80fc074da0ffc0ffe07ff81fd81fde87f803fc81cb01cb40eb6075b81e180f8007c103e881f481fb607ee03a123b7d123e44c442960404d1c3c871046af01ac80d7806c20358842500b2c04014473211c508e0848033710ffe2192a2b5815be0adb07dd312687e3c1b091abc0def07030387a25251120324418e90d5c8d5f4358a1ad11abc06b00359035a80e0a0e17070381c401bed11361abc06b2036101ac425e411c20c908d874362a1ac81ad40e0e03871126c637c1921889018e20a3c8ffe047d911a513ec09fb027e03d691ed68510045581658312a44740d8321b091b0c8d874362a35780d6006b206b50367c1bde0e0606c7037980e040d7b0370838380e1c112202972a1c88720051988751094422201ab90d688d5e06b501b180de40e1706fb110c0242c18e91ffc442b420f04251088806ae46afa1ac50d688d5e035801ac81ad406c6037901c040e0a0e17070381c401bec443507ad21658888285e50283031bd0c70c448032426728ce1416d90c74864c0310018490b908c0e383119e2428303ff8321c0f3f4ed32133822440c6f431c270603aa8184a140c05100455812150b2c0aab2068044880c708622169f0596031d23ff8874685e51302a34ed0d3c8d3e469fa1a810a0c066003310331c0cca0cce033c81a1019ac067603410339819f606ac068381998202e99de220610e7c7ad43ff887ce0f6b4271110141e7e851287f9051e428601268585a89ce461b822780c70988c08e30400428f23ff80980086b21dca25ec113c045603f4b0f4c09d284e8424e025a812d60a3e0203210e0133c422c0f4b0ffe21ec10f881e7e851287bf051e44db814316ba43ff810d643b9444f011580fd2c3d387950400424e0c130080c8a7b32e30639461b830ec0c708641470ba19441abc186530e3051e431ca13a909d2852102910286c096c86414278819445a6c98650437022390d788d5e30e3063a4238a62540d848d8646c3a1b151abc06b00359035a81b3e0d8e06f3035ec0dc20e0e0387014b987208c6f465718b38283018e9866843884d83214400d848d874362a35780d640d6a070f01b840e1c052e431c231bd0c449e461556086b0242a2239169e8bfb202a025fd8dbc3ff81eb485b6431d23ff886bc99de465fa19800cf2437103f4a115808e286c24362a71b91abc0d6a02df038780e1c18e06e4f0a6b07ff10da818dec363062d8622479fc10051c2e870e46af035a80d5c06c52ff30ffe031c2bce4186e12d41ed7040047ff066d9321c0f3f58e6876992c629ce80ec3819e50cf48cf7480ba19800cc40665021d01a440cd00d3621a101fa514d60a9b453d8101910ce49061ffc0ae7022b0163908e2853c02d4871b915368ac645d502ab8155e0558261304014473266e51abc06bc0361011c508e08480044721068103486b446b5037d8891416589e541b08360c88df484a211841acca3c246b3c023828f23ff81ffe046404ff10c3d123c048e0e8511226e770ffe07ff81c610922396a080288e643ff03ff81ffe42fa42048102808f808fa038c239691cbc07304733890784c8e26ab465f0bc6d33741af20ffc0ffe07ff90ba91c5e871c03900391c0e54072c472d8397d0e6404e0065f015c18e5c14790c7287fe07ff03ffc7e7007f607f703fbd0ff007f9075b03adc0f0c0f0e03e001f040fa207d207ed81fb80e84a650200122b5815be0adb07dd23f1d108e3e5d1b7e01fa519760590210d217944c0a8bce02f3034ed0d3c8d3e469fa1a810cc00662066381994199c0cde033c81a100d1006a8033b01a081a1e0d560673033ec1a0e0666123f909b43c0c89b7214090a701eb499ce611d8143009340f6b42710273d78d6fbc20c748ffe03120281c803c415920af8a1c90a5c8e1743862f1f81abc06b003d2a38781b2c0e26214103dad146c064845a7022bc0ca0a68e7fb104f079110ffe0294814986e768e1746af036b81b6e427702880f5a87ff01390339cc23b024d027181ed684b64318012904f7c130012f60512028f218e51ffc424a427201890140e401e20ac8a1c909c2052e60a98385d0e18851403d2a35780d6009b6070f03898849c0f6b5e202129418ae8ca7133f063a451b0192117f707d60c748ffe07ad2673984760f6b42808fbc10c600a362116062ed845686b205fd988a8200211c90a3c86395adf2239c0a2c08b6155b2dab508a40c57432a01019087012260a32fbc20a3c8ffe03d2a26d8843c0f6b4280818c0317686b2043581b401b4eb3660a3cb5be428a81294ca743ff88202416707ad266d982d60f3f4c87229380a52050107b5b05e80f4ac1d046af01af00d9406d203828385c0e2441ff460f017b0724a84327fa3063a60f821be50d64071020fa018490c100648431082d38328417e017f614ba047dc02d82db307980b908c5e0607018490bf014ba04472659942fc14790b920bfa06230184918d68601062785fbd304c06600435833780d08099b424c85f710972896f450d8291c6d54bd1a0b6c863a435701b040d980d9f06d501bc01bce0def070f0448822b4086b20d8216f80b920bfa06231063418d68c4f062d819210c920b4e20d2a1941113c07154242a35a8364416d90b90c037462f0303832cc04d8446382f1c0b14c03116bf040160c9a1ac81bf441994300813610c248967420c01c212c5c223a2fde9826033005f711a2e17f573090da707070266d0c2484990300c17b82db218e90e188e1a435801ac80df80e0e030921804181c060802e4219210b920c460bf581924304c5f72080084724ebe0761c32b484a50cda291fc11ce0450033ca4ac008d08660022e1bc1828f226dc3b4c9d87827f062405039007881a0414860ac9057c78fc678e1b5c86d846af0359c1c2e06fa80310dbf4370a35780d640def070d40188457821ac8044bfd846af012840d8c0e170242ae789169ceb660a3c8ffe03d2a26d83b0e413f079fa287c10d704c60800b1cd0e74102c108740439080ba96743dac04064e25224d814dc089f253b04014260104ad1abc4125208a881a83690385c50e48c1e0891263e02664367c1bde097f08910dced0e188e1a435801ac81b4c06e104cb213310a5c84a105fdbad482db23ff881b88d5e03780379c1bde0e1e047d822bc32b43fd847b5a12847de086300d5b81721242605440b15040142db23ff810dc044204431025d0c480a07200f1030909800a1f206501e9581a0081a441b820d8087840dc46af0367c1bde0dfb070f0448811f608af1b9da65687fb0985947b5a12844dd2063032b7063a46df8385c0a5ca8725cf12f690195c1122451da1be10d601b7a0d5c86b446af035a81c2e0df680310401443d02069115e06ae4c53235780a38768e0802851e47ff07819136e31cd205801e9510f4081a4288022bc0d5ca68f4c532357831ea86ca4d1d0400423922dad39d04017020327b5810ce0936053707129208e8679433d229e80cc0066205bda33e80cd0069002fd01041157c88fe47eb0400428f23ff81eb499b6604107819136e1da64e740c7342c62850c024d1005c0cf484064a10a198810cc089f399d040142db218e90ffc0ffe026006439149c0529028083dad808a40524267021e8103486ae46afa1ac50d688d5e035801ac81ad406ca036901c140dfc0e2e0388037d82244405445fd02fec4dd205c844a30eb640c908baa04cb219440cb489a602d419118266226a83094100108e4851e47ff01e95354e89b60cad21454094a041104738114096b410010a3c8ffe0243010f872f607a544db01454094a12b0094b07080802e101a0b6c863a42e423178806006484cd59944831082fec30b231ae0c7486f946fb21ac81ad40710035a0192132888bfa330106d8138f0dae1e3f014407de06ce20db286da46af01ac01bde070c0891287285b5a18e52c7884a6053d819e515368660029b019a80d220d3b06a381aa816f6841643010177108b81062432a062c87ff0fd947e780ffe1f9da10051ffc0aab02a30fe547f268b1a03f4a32ec546a912242f6037bd0df086f9437d237d91abc06b003590359c1ad406bc036c836fc0e0a0e1706bb01b780dd80dd6036c01ad015543fcd426704089feb418900a209a3e089084321fe8a1890140efd7e1ffc0f5a568f021ac79fc3ff87f563fbe0224211257f8c3fa41eb508e643120e789140e19e75ed20316c11de28ee11ccbfb343120e789140e3da4062d8eb650a22052e42450a3b847323ff81eb488ef0200a110111f6082e29ed0ffe0825afe8c1eb4bfa5443da85f8224223eca83c10050c4839e245038f69018b63ad94288814b91476881a443f02d78150e15a20bca0cbb546b0aab0cf1232ec140e1c370ef0874d8546a912242f6037bd0df086f9437d235780d6006b206b381b641c2e06ec06eb01b601554051e47ff0fdbc0fd2afcd1f2e83f1d7e9084014304821fc39ac15a61ffc06241cf12f69075b28f6b42888731c0a5cbc7e0f4b0ffe058b8fcf47e740fba42c83f5e9e3f19e7828f23ff8155607e957e68f9741f8e8cbb151aa179422448c6a037c21be5386e1d36035801ac80dd80dd605550fd040f4a89b60b1e056000972a78d13438f3f9321a182410fe05810ad30ffe042383ee919760bdf546b08e6423d010050b6c87fe07ff8fbc914bc053205330299c0a680752075383be80f720f7607cf81f501f5407d643ec01f6408100e7b465f015c009c03ef905930fbf41f2cbf0807cdaf9740f9885ac02da21bd11abc06c106eb81bc00ad08b0e4587a21f80c60231e213aa63706f5a1bd90d640d6706b701af810b4044a487008e685efbefa828881899e04cfbd02a841078108e0f9642c9015451b9cb0060dd108e6423cbeea82809dc98200a15100b12841c0bc907017d33040142db21ff81ffe3d3b424901258125c092f024c01d241d2c0ef7077d81e100f100789078b21e301e34080f02e082e1c1cdca64b065f015c07d56841e04238a8911dfc8cbf4330033f80b243e5c1f6182f7df56479c95aee0dea437b21ac01ace06da035f011290864086b0473214790eec89b70483012007d600bdf0c2905f80eaa09e3813bc1de224eab1de164c051e457d8c0207bd007825f098f8580eec89b71f2e0fa107d328d5e13342fa4d0dec9c8c39ab063a437a01c1416d48c2643271da086d5099a11bd486f643580359c0db40e0f0613a30990bca05f80eaa08eac7c38f6c60a3c863a4555818047cb485f80e01875500c00864e05b5237a90d6006c006c701b687cbc0778422c01430114e049a0242a10c84f1c8cfe467fa1a010cc006620663819c41a0c0cdf033d01a1848fe2f1e096d0a0713b50ad76e5307015f08870284732f9407c86be5346af01bd009082daa0c748e1e0513864885ad01820181e05b4477721bd10dec8d5e06b3836dc1c0c0e0f098b3d90831d2f8e80c908e1e46af01ad80e0a06145f0eb4bd9f1b235780de805a616d5266846f5237ad0dec8dee435801ac81ace0d6a0713035b80d7c0e0f06e3018510bca23ab1f0e03bb90b4c0650431a014b909ac044945ef885a8e740761448fe2d45458d02f7c77f4f7e97c1c0512132f06d246d3235780d600dea4cd1060c05fd814480c74bdee46af038780c90acc2432c019581bd48dee4358035a80e140dc602972281c189c31ae7bea0c26438321ac01b4cc6de17f60512031d2f7b91abc0e1e1ef68648836913ad85ad016d11bd486b006d313ad855582b9c213aa637037a237a91bd686f646af01ac00d640d6706d5036dc0dd40dd70703038781b4c06da037201c081c4c0d6e035f0383c15543d7442f28f6fd0a244eb60c74bdc3430601820132e8a260c91063a4613226bd17f65ef60a3c877644db8f66c3b428c264e6a819240b4805f80eaa0f6880f00bdac077725f38135e8778452709da831caf6900ef299b15ec4a19e5180c06604bc7063002808c6e8473216b0159e8541042d04d0c56ce112a0c74860103060f601099c3d904607819210b4a0a2703108650831d21e01182e9c18032c0f62472481de60a3c99b1428a812940cf28660034081345087496be0c748eee4304818200f00864845ef818841dfcbc094ed3014443bc41851184e85f80300bd6f822031ca828f23ff85e7228721ea021de50ef085291eae8f5810a8c0b1b09d681dd9136ea94610b4044a4435a44f828f21a650d348d364330019880cca0cfa0340833fc19ee3d4d03bb226dc0a18049a547b051e431d2130017f6097b032421820798c3bba0c28acc2184f0e1e46af01bd084ec18e90c708c6f431091108869063883ff03ffc7a2a889603a503a7c1d4c0759075d81d781d7e87620763039a9197c057002700bc6d17be11224755237bd0df2884706af01ac80de807101e8c0813c7a2c8756459782b5c59d03abe1634260a1d5f2d004ccf07fe07ff8e96c0e680736073b839e80e800e86074381d110e8a0746065f0f3b9083c0847039f215b9e7f416d90c7486220623a5d882c90c6186010104a1a4d229580b6c863a5e20a18e169f48c5e062d835780b908e1e3aab0fff1e1ea1794164c3c5f039f22f384c0a8d3b434f234f91a7e86a0433001988198e06650667033780cf20684034401aa019ac0ce606838199848fe3c68456b074b16e520e7f5e5b01ce1797e373b438621ac01c4cf30e136c05150252899f82d28144876fe862123e70400423923ffc140e0501039d239d933b685486e09051e47ff81300136e3cab4503814040e748e764286012696ba416d90c74b73b470ba1c311abc06b006d7036dc1bde0e1e036d0389878f486241e0c8f25518bc0c5b02e4219210bf8f0960c748fff1e4201ce533d085261e45228d80c9088af13c4bc0987ff839d9138e04a504ed2126425b418e978fc19a64288819210c10ee0a0a4c051904e3822bc4edc14790c728fff039d227180a18049a025b2b5d009480e764271018c013de89cf428a030f90c9414961ffe2ead58040295809bc373b039c239fd1634b62a0a3c85b647ff815b85d5ab186026c82958137404de039ca1ce177883009073fa39d9094a3c41462f0172160100638461b8311c0e74850c024d0229c096c923c09d5300818df051e428a812944f3c3ffc77be073a459303ffc78108ad602b7074b10e7cb729073fa281c0c483c244891217b0183c0def46af0385c0e2439e25d6ca1445e04ca1c90e1886b007130f0690b480511032822fec115e9e260b4aedfe0c748a4f0295018400c1c0c1f14392385d0e188d5e0358038781c4c3c0903242316ddc1416903284c6180800851e47ff8c72d224409ba026f01ce50e709ce80ec2891fc60120e76428a8129433688679433d219800cc40cfa0683034380cd00cea067f8138413cc88b6022e041c1080ca59d02870227c126c1bab420822ad96a743ffc7786073e42b703ffc0b24318608250d26914ac09ba026f01ce50e709d7c0b18a73a00cf49d850331033a877903bc41cff08a7169eaaad90868b46666c2dcee0a3c85b6431d23ffc0a8c3a9f1d50a2afc15ae3729073fa2c986396bad05d98a2468116c3b6f1dcfa17240bd80c4602d28edfc18d68c5b03242387971768d5e058301bb815ee857a444f01745d824eb6476e005a50200a16d90c748fff1dbc044880b908baa1c9881ce5181c3b8246af01bd016cc8b5a03242387d0e2086b0035901bf80d62081a42a2012c82f2418e91c3c0716352f063a470ba38691abc06b2070f037addb8c18e91bde86f946af01ac80de80710099f0b6685273b2183108169076963b5605138ed8c18d69122460f037bd0ca08d5e0e2505b647ff8385d0e188d5e0358037bc1c4c05c8432822ea817f6392e0e7105b64555831780b908def46af0371c0ddc06f405b322c198c8c17240bd805fc0513819411c4c86b00386031ad189e0e264713a1ac00d640dea03830377c16cc861245830180415ee97ef444f0198019bc11a239deb97b1d6a87819764c862102d20289817f606505d8387129d8d22938764285c902f63b0c831d2eb64306418bb432421ac816b4e33a0c74bb0e42f60448918363ad9037c21be50d6006b2071701c40d4bcebcd0b920c4605fd0ec1018d68e17447d835780d5ce7ca0c748c4f062d819211c3c8d5e06fb81c140c2486010bf7a19800cf20d170bfa8e6105ea2be0e75b205a5031d23ffc11f610704338a33990cc00cc7033c833181a7c1c4a039caeb700c908b5a030402d990cb486f446af0716838821ac80d62e7ca0b6c863a462f0316d2ec4ddf8ed3418e9149c0a3a0c190648831d23ffc1cec86300280862ed0d6406e106f581c401c4e3ab91d608192116b4e11e1ffe062102d20289c0ca085f805fd8aab039c414790c748fff048d0169416cc85a805ad019210c420a270297277280ca08514039ca2fec087407384f2f258c55a7a8679446723de87ff874b1342410010a3c863947ff03ffc09b209ba026f01ce50e70a86c0ebe014302c62849a0e74019e50cf48cf64ec2819800cc40cc7123f819a819d60cfa0340834e819fe06891d370b4f508a004520838291a9080cad5902c602338094c086f020b2149509a28489453d832985ab410010a3c863947ff01454094a1cc84292abe0d0b18045204670e5ed080ca6f44437866640ca40b560913063a43ff0d4c515ac0ade0dce2748015b41d2c42b80211c1ff40ffb075f01e280f8a0fab03fd03fd8164c065e1b7e0dca41faeb84642f28e3e10b500b5a02d80e42073c00648470f2387d0e208d5e035801ac80d8c06ca036901bb81bfe0701070b836ac0db806b106d7823ec73c40f5e44e30e85d09b2052a04dd81370088a07a243d32121547561ce8044f07614556cb4f615563a0746230e1d517fc0baa1d078c56096ec147973e4891a045b0e4f5725c05261c931e068473214790b6c87fe0637229380a020f6e5cf922468116c393d1c3aa2e7817360b9f057d22278090004684a57393e82002100508e49cef44772e5ec0ce28ce643300331c198c081a42088101909382f5125610a0703120c6e83ff02aac0c9206211ce60e7341ebc8a070288831b90e1886b006c701c081c4c06504e5a822bc5e8e2ffe09c8e7061556052a052b026ec18dc870c435801c081c4c06504e5a8bff8200a16d90ffc0aab1ccd235780d5c0dae06db837bc72b889c602930293811f60c6e438621ac01b1c06e406ef01c081c4c06504e5a817e017feb875443582ef8090a853a040d222780af484111bf782c1c6fe03dba08e487fe06e381bb81c2e07120637214a40a0206504e5a83db90bf0387545d50e5e039deb97b1cc20be0d5ea286604b5d040045b5a24e809380b7b43502adfd199c045c20e908ce1382a253dc65c11c90a3c8aab0473824680a2c08b61cb7a2278d9bc2dad1ffc2b7f023422ded19bc8cdf4338214d80cc006620332833ac0d20069c068d81225168e257e153708e6428f216d90ffc06ae06d5036b81b6e09c6047d8289c7246891a1c9e8e1d5173c0b9b0e5aa76311c4e8501035903db91bbe08b6057d22278090004685c87875f1af5c16d90ffc0baa05dd02ef872480f6e445b0e4c40f4c84d84437361c828f226d83af8e4aa0a3c89b711d58769908d084a5021d01148978c21ac128c266e0a0227be0802847242db21ff811dc8671467321980198e06790663034f83894163103d32781910d6390f1c3aa2ee8cb9416d917360b9f0e5aa266d0e288d670da905b6431d231780c640b061c3aa2e780af486ee46efa35780d640e1e071381921144e72d671b4862102d202d990de88dea437b235780d600d67035701bc00e040e26035f010050b6c8aab051381941396a387545ffa1778177609bb0435816291034882f336f063a43ff0e3341ebc8a0703120e2ec0c908c5b0637238690d640deb708f08e64477b8c582392147908a0384411dd0e1f43580e0782db218e9712685ce05cf02e6c173e38ba462d8192170de387a713c386f0473218e90ffc0e06070f01c580c9085a505b3237a91bd686b00359036981bbc0e1a057d231b90902048005270266c0cb487a24e5821338ed3418e9149e0a56026e031b91c2e8d5e0703038780e2c1cb036230400428f22dad0b6c87fe1c3aa2ea817763870426c826ec09b807a243d32c7342c62849a0286073a00cf2867a4330019881a760cff05bda17e80a6c04c855c48a9b82db2172117cc8def46af0dff9c3723579c24410010802851e42db218e90ffc06c10378037bc1c3c071602e4219210b4a0baa02ef02ee816cc858a432d21bd90a380a3606b381e991edc88c7435f026d8094a041104178106825d2040644472114808644a860de805a516cd373302d2b83a8338a19c90cc00662033c8343c0970896f451f813944f3410050b6c863a45558df391c2e870c470d235780d6006b206b581b301b5c0db706f7838781b1c06e406ef01c081c4c0deb05b3216a016b40648432481884144e0650447d817e0700c36fb452782958137604dc02228221c17fe848542df01744115e057a44e302069160c0b0702c111f58200a1ff808882e320242aa17d0af4889e045781044105e0418058303d79138c37f007b72dfbd4c0ab57955bfa22d9adf4140427cc16d96fd0849a1bea27819175405fe0b910472428f23ff85e6e2f8357b48bd45153686600338833ac48fe08ee555b21458116c0cdf4244a19880ac2c8f616d6893a024e02ded204288b656ff07fe14390bce41ebc8f6e5b8d8dced14ac0a4e02948dd9c11cc85b6431d223bc11f636561b48ada3c110c37a6463301884188c064845ad02d990de88dea46af01ac00de00def038b036380b90865a4242a17800af22c3a0c748c6b462f0316c0c90b79642db21ff80de88dea46af01ac01bde0d8e07130de142e4416d90ffc0b6645830dda91abc0d9f06d5037bc1c0c05c843050ddf11bbe86b206c78389c090a8650444f017e00bfc07a24be721268094abe0e080285b643ff02bdd0af4889e02e88a17d0ca08418038a213601ace07a644bf81b50094a04cc6e7f0dc7037701c49b92c10050ffc0e1e470fa1c451abc06b006b381b180da40dc7037701bd01b5606f1070381b4416ccb6fb45ad0221808880485444f0a17d0832082f020c0dcf418d68c5e0583018280af484d8171901e9912fe1a91025281e890934be0e18cc05790b1305b6431d231bd0c708c5e062d81884188c97620d5c86b146af01ac81b8e06ee037a0385c0e2407106e510b1a59d105a56e4b064843108638831d22d9916b4064843108289c0ca08c6b571902c182bd4100108e487fe05e7098151a76869e469f21a810cc0066206638333819bc0cd606730199833b68b1a02a403f5d50e40f5e5adf2239c116c2ab6422904af4080c8438082d058c59bb05b6431d22bec6dd686ae4358a1ad11abc06b206b501bb80de80e17038901c401becd91a080084724473214790c7287fe1ad5ad7a811f636561b48a2f380bcc260542a4034ed0d3c8d3e469fa1a810cc00662066381994199c0cde033b0343c0d240d56067301ab01a0e0666123f823b96d520f6e555b21458116c089e1b56a315d0ca804894437010e0111c84064483011481ebc8a071439218901c2e870c46af01ac01b5c06da367104f444f5a138508a44af60c72863a43ff014045e728e17470d235780d640e1e0370837ac16cc85a805ad019210c920a270320a14b90a3207a6421d030182b2cda3c6c76223a080288e6428f216d90c7487fe0555810c8120c086b0240020690f44841104db88eac639a1ed61b3383db90a022f39470ba1c311c348d5e035801ac81c3c0dde0381038980dc2052e451b019210c420650457d217445ffc100116d699b1433ca19e90cc00662065f819c419f40406555b229b8103c0a9b51faa29e8a42c16d90c7486bc46bd235ed0d7c8d5e035801ac81ace0def070f037781c4c0e1a037b02d9916b4064843108289c0ca08c6b462f02c180b9085d10af5063a43ff021b86c000b6642d402d686c380f6e42808bce50c600e174386238691abc06b0035901ae81b5c0db7070f036380dc206484513812150a5c88af028c82719a83cd83d08e4851e4330a33190cc40cc7033b0339848fe08ee428b022d8244c100508e4851e43ff0206910f407a64cda214543b0a0679523f823b90cc008b64dd70400428f21ff81bd686b2070d0bce450e40f6e47af24b750822087a03d3226d83af804a5028a84a583b0a3519080d1da60f45040143ff0121816b60b66437a237ad0dec8d5e03590359c0d920e1a035f0bce450e40f6e47af2d6f8341c84004239210c86b848679433d233dd0cc006620332832fc0ce206680338091fc11dc8450023425fe008b8101a0ffc19b403d3228dcc5fc100108e4a60542a5034ed1a7c86a043300331c199c0ccf06730199811dc845015bfa1170080c88665a2b353f46af038780c7487fe047d8d6400c908b5a062d82d991bd686f643590359c1c3406be179c831bd1edc852916778d5784af2088e5302821acf0641ff80c92062105138d5786af226050f06297d02e0c086b0d4a222391a2e8d1b46bda19800cca06b20338819c01c3419db6567040043ff034ed1a7c86a052bca1980198e0cce16778336819bc0ce6033303db948fe2f39446ba1c3154be08aa440f8206c0d6023ec4713017e032841ff80884354b5302a34ed1a7ca57943300331c59de0cde067303db948fe2f39446ba1c31113c06b03673040143ff097d02e0c1a944d5681a3910348cce043d019f038941e9a0ffc0e17179c8a1c81edc8f5e5677895e44c0a25f418c825c183528849c5e6f065e02db218e90ffc32a41a8c0d449162e3523430c818681ff687e04270349583ff0d4781f7c87de027031cb83ff0d4691fec8bdf69c134ea69f90452556d07fe078781e291e2e077e4270348a82db218e90ffc34df420f0d40d0c32061a07fda1f8109c0d24e08029bd902202106827cc1ff8164c34e303ff0d3dc69c00fbe5a67a2959a5dc16d91b9c0e1769ab07fe1a7883ef90fbc04e00dd9912283ff0d3981fecd3aa0a3c8a2f045b810e8244cc6180b6c8bd602f705c8827006ecc4ed0d26a1fec87de42702768827034ad83ff0d2a50bca34c3452b013801ff60ff607df21649a67c2a99154e86384637a2e980bc41722696a13df16b0016d116d48b5a08492c0200d640c6f43740161455341ff869660ffb07fb03ef90b32d2ee0d7806f420d304015a5a84f7c10348a86096d1e7283572c610358c16d90c74b4ad430c81868692a1f825e3687de53b42d2889efcd20d09c0348c5a4c8d28827be2768693706ae435a235781ad4070506fb042cda4d4d2102094bc6e0b6c863a430c81868691e842605ef8166418d6913a1c35040145ef81664c06c1f800fbcc72e5e36904a46fb235a80d6813df02c91bb383ff03fe81ff60ebe03e283eac0fe407fa07fb03ef90b6c87fe02cc8d18917ac05ee02e4237bd1bec8d5e06b501bd00d6826d409ef83f5d3766afcd026c81370656484b8425307a68200214790ffc330d53688ce9c683488b7045d83db90a02342e07ebabf34637227081a12a71286564040643d3229bc0a3233df05b52168068600f5e5a208235d0a440a470f07b3f585b5a18e519bc8cdf4330019880ce20cef034b01aa4214a895a42bc2219816dc0c3f464ba5a68aff81271315416d90c74b361031c231bd0c420c4603170317d2ec410010a3cafcd18dc812e112de8406452381484081c25a64a9b0400428f21ff84b0c33c4466f2337d0ce09d7c0330019880cca07a6465f819c419de0d060687034bc1aae06850351033dc09b8040659ef816d10b5033f419d68cee009708f5e47b728eb4136e0519199087a2828f22dad67c40b7b44ad224ec0972852119f321148139c84ea42790187938a41ff81ebc84e10503b3d785b5a2ed8176e1602080286f4437b235781ace06ae035f04f7c811c11c916d6863943ff012a016f68538049d8c26011dcad504627818a818de864159b0817e41fae861c17350400428f2235908d49d7f05238246c48fe90214338a20780cc0b50a0a3c8cde4338219800cca0d060687033dc09c204b8451f89e68200299cc080c849c0229073444b7c10010ffc0402045d0961866bc0fd742b88cd8450e40f5e53398ce540f4c84dc19bc0cdc867263dba3af81d854ae70b6b59c3a315816f6893a04b7a19e519ee86600332819c40ce093920a3cb37d466f219c10cc006650687033dc13d68a3f0971263f127222bfd0ce486620d3105b64280814640c708c6f4623336485b5a16d90ffc04a604a7812a40f4c8f6e45bda14040a3205c9031c231bd0c5c0c5f0e4505c8870d21ac81bd69b520a3c87fe17e6858f00f4c84dc19a50235908d48a47123fa229c0970a3bc07af2253c0f448a07050f896207b741ff819bc8cdf4330019881a0c0d0e06978351c1aae068519982253c5a828f6e4271067980a02051903d12cc81142e0a1f07af2229c1274273a0a3c87fe025c225bd136e0a3f029081e8966240f6e4271014040a32331d07af2287c0a5ca58e52b78dbf85b5a18e54b16893a061d82ded0c828a7f0314016011954177216d689e644f5a138518ac4b860a3c8b6b431ca1ff865520fd757e68cba560120f6e422e0253c4b0c257912c2012e112de85720523828fc11ac8cde4330034181a1c0d5704f5a279909c284e60453824e80aec8b7b42d0818a4320c10010802b2d7466f21980197e04064537897b50b400b6a437a237ad1abc06b2035701ba027be4a920800851e431cacae10ce286724673219800cc40cc7034a81aa00cdc0cc60693810195658057205378229815dc88d7423522bad148e08be464b012e50970b04c049d8c3f83ff091fc5a8a88d65805ab3f979c8f6e83ff01364137604dc025ca12e10f4487a644a7278d884ea1bd11abc06ae09efad61820021ff80a8c084719262136414ac09bb026e013801ff40ffb075f01e280f8a0fab03f901fe81fec07a243d32c9e464fe1d7c0e74073203b0a247f16a28235d1fae8b1e1320ac0203f90040642291d3283ff017944c0a8b2616c50befc7ebc18e90ffc0b17058d03f5d213a86f446f5a35780d640e1e070d0c9a10bca0c6f431c2316cd6ec73a03b0a2f960200211c90a3c84064f6b029b810ce09360e25219e50cf486600331034181a1c0668020822338113e04520477274c909c20a2f025289e683ff0c91d1e1e078a478bb1cb98c02c90d1f4e0faf63973240430a81ff18e5cc8e917ce0ff763970690034e02d1c2ae4c8d91d74076163970ad7427105b6431d2c7410bca2605469da34f90d40866006638333819bc0d17067301998643e8b17058d0c7a85aba8619061b02dfd8ccc100108e4851e42db218e964000406453708f0c63a488eb023b02468565825794ced8235d63bc8459169b88eb415ae0a9a453b8c7a85aba8619030d018d94870ad301c2f04004239214793f9031d2423a023a812361c551233095e55a8a08d751d681050113c31de456b82a6914d431e8178da3f59165ec6360b6c863a430c81868186c0fda4597831bd0af890cd0e1905b6431d299985aba8619061b02dfc1fb48fcf4597816b0632e16d2216c10515abb31c747c303e3d8e5c1479136e7bf2164cc6220dec8d67035f26828239218e563748b3a02cf03f7c0fe80476063d0c6f1162ec62240a08ad73a350b26636d0cbf5338ab3f82891a9198d5016d90c74b08918c421864186c0b7f07e7a2b5c63342ce8633304014473242cd0e0a8e0f4384235781ace0d6a035701bd81afc081a45b5242bd105cb27216340fda484ea2aac1bd486b00372037780b4a053a0af50400456b897d0ca6c42cd1fac8e0f46b381bd884ecbc6d22448def437ca35780d6406f4038823ce83ff03fe81ff60ebe03e283eac0fe407fa07fb02c9861bc85e51884a2c681fae909d437a237a91bd686f646af01ac00d640d670357036b81b6e0d8e036d01c001c3406be18af0659d89bc1005103488fb18ac2c4f539a0c52e0b6c87fe07b7214040c6008c60e99231b909c805ce04e302f99177c13e60ffc04f004e38c4f50cf2866003388aad9113c045207af2281c0c48051013b707fe0cda066c40f4c87a2443d2682820021019197e8cc64332219990cc00cc703328333819bc06790342033981a0e06a01892a23ed88cc14790ffc0f6e42710c4540a020630025ca74c918dc8521061b89cf83ff066c4556caf4a0f450b6b42db21ff81edc85010318074c918dc893a02e702ded17542f9a080087fe18018c3d0080cb10103f322b5cb8341ff80b582fe442da221fc0de886f643d3235781ace1ce8035701af97f0c29b80a3c87fe18040c2240fcc8ad70e77a708d59c21706048d0345d1a3686600332819c40ce008d74ced81148475a74ca080087fe18252c19861a8a60552bcabefc104e26021faf30c058012198019bc0d1718648c00c0800840646632331d834c100116d68a6e040f024ec0a9c88d745db89bc123fc100116d687fe1838a100814dc3097562d847e40a9c87e645db8c260615e261e131524065316414790ffc08bb025281e9910fe2fe442d40c2890cc00cde033c898b446b411c90a3c8fff0336019c419d60877123f823b90a2c122610cc8fa60ffc3008183d8c2110cc00671184481f9915ae1c23468dabce40cca1cc01edd040142d6016d15fc8a5ca3fc7051e43ff019e41a2e04b94944a26d815ae2fe70f4d0b6b465fa19850cc00662068b834580a9c928945db994b980181001080c8cbf466321980198e0cde0673091fc601a235a0ffc0b1a07eba42750de88dea46f5a1bd91abc06b003590359c0d5c06f006f7837ec1c3c0d8e070d01af85e72287207b723d7960982f375ee9049c049d12bd820021ff85fc0b029458d03f5d213a86f446f5237ad1abc06b0035901ab81b1c0e1a179c8a1c81edc8f5e424d012700f44996702032bd28197e8cc643300331c19bc0ce6047daab683ff0c0090cc00cde033c8c0654c0a8d3e43502befc198e0cce07eba33980ccc247f5a8b0400428f212e1148e08d6446ba20786006040646632331c19cc07fe1320a22d81edcaf39470ba38691abc06b206f5a6688208a661820021ff8197e0671069d891fc4c0a2ff207eba42751bd686b2070d0a1c81ebc849c5f2f07fe05358bf345a8a9c4a033821e990cca0d1b054fa2b5c0fcc887f02d6016d10de89d423fc726870f4507fe17ee8bf2c7ebc147916342fcd025b225bd148e2605469da34f90d40866006638333819bc0ce603332d45833ca93656a641ff85f5e2fbf1302825bd0cf28cf7433001994197e067103382fb583ff034ed1a7c86a043300331c199c0cde067301998213a99db06f5a3db90d640e1a5e7307fe084ea37ad0d640e1a14390bce41ebc8f6e57d18be0d0a94be560800845217ce025bd0cf28660065faf978200298150d408cce03330101908224b820800847257c1a98151a768d3e43502adfd0cc00cc7066701170116c0ccf067301998080c92b111dd04004239225bd0cf28cf7433001994197e06710338091fc556c846844738117095941ff8094804a8025281e995ed22f6703f327f8d0b58087f3a810536053712bd8200a2dad0b6c87fe17a20411d3b4c0a7703d12bd285ea28660069d82ded0b92081a42e4221e818bc245b42f2220bd4384147919bc06790342012e5148e05215e8d089e02d28144810d6121608d084f1139d040145e709815257a8d3b42290198010348ccf043d08f7c208414040c6031be08008401428f2345d0d188d1b4347219800cc406650667032fc0ce20d06069d81a140ce0067c123f898140972896f42908bc7908a45c3e139c8468427884e2820022dad1ffe2ee21756a2498092a0e37071d01d200e94077a078301cd90922254003bf2bc105e028b17177fa2c68582a1e060a3c89fe0ed10ec785930bbf827383b1e11cc851e42320211c5af00b6a484e81e054cd08d5e036501b640e020705030a2309d570c848402410acb41dd69d54134709a3c1dde88a7028609ac44e74100116d68fff052f814c00a620e46039201d441d4c07b803e7039e90922254003e52bacc5d9a0b2616bc0b50d764c147913ec09fe12978ed682392bab9108e204f07cba2b5c15348d1743462346d0cc006620332819c40d2206900338091fc43260aba446ba11f847742c5c5af02eae458d042747cd44e7076b4100108e48fff174aa216c085c085e0717a1c6409222540039322c985af00b6a42da216800b50109d102784b194bee99a215ae053c15350b6b431ca3ffc5cee86160617839980ec0076203a2a12444a800fbf45930b9e15d068b1a160a87ec92dc8813c57c20fce45b522b5c0b401d1c173c842743f6429ac57544e70773423990a3c8fff16ae81cd01cd40e7703a003a180e302e6344fb027f81cd68490059b0717c3a8893ac16e98b6a87ff8b8ec0e70ac13048f02c9972e42c9c735c3ffc27580b6a42da2b89c1cd6ae51572581cf916342c151cff2e4b07ff81cf9108e268447ffae3f82db22d684cd0909246af01ac80e0a06f9030a22fe80b90854247950ad716742e28846fa20bc40d41479098009b716fa212300a442e26458b84eb1717c16d9155605d10a750fff16bc02da90b68ae270735ab798213a39fe0a0cb7521ffe0b2616bc02da90b402e0f039f29a891a768d3e469fa1980198e0665034a833980d28247f0735a14185c201e5f1cff0a6b5b710fff16fa839ad48fe8671467321980198e0cde033c81a10198c2a24084e839fd5b208fff0503814040e748e76424d0229c096c89ce4278846a96b12d7b87ff8b5901cfe8b26048f03ffc27582d8716e6ab5e016d485b456c8273b50b6c8fff055582c680e7ca66846af037380e020705070b816980c289d5403002174418d685850aa108e645ad04249090406b2046fa1618c5dc3ffc5b640e6b56e3814185af046a21ffe2d62039f29a8914d60d3b469fa19800cca2d78028301a540d280b6a42d002bec0ae40aea5334230dc1abc60fe5a982d8a16bc0239916d68fff055582da90b68ad90429482d684cd0909246af01ac80d9406d9038081c140b4c048206d7818513aa8060053470a1900b92073a45bda12682c628baf096d266846af01c040e0a0e1715970614869f295e5198eaf26083c2d8016bd03ffc0e7ca6a2486399de87ff8b5e04e02073e458d1e8a828326dc9380a9cad6b049aed5f0c383d1ace06f64da90400469da34f90d4086600663833380cf20cfe067d81998096c84a504a7812f84b20101a165e091e582b13382675109d46f5a1ac80dd09cb611cc8491166c011e165f414790c728518051781905097c0bf6098b043405a308ff828f2145827a414790a1c23fe0cf28cf7433001994197e067103380235d08a2aca60b402daa0cf212e608008b6b465f834ed1d1414792c62849a0286019e52be819ea119ca97e0a3c8639451f0286c091285aa0c830d5e0de12d14131b898291c3c8e1f46af01ac01b8e0705037301bc42686129b02be290d1188c0c663065051e44db858c50934050c2571051e523f8aad9143496c2093810420b6c8eaf531b898291c3c8e1f4388235780d6006b2038281bc40df206145681017210ba005390af90542062f2434828f2211c15ae2cdd167403abd59da074e5677895e44c0a17060e50a708512340d1b4d2108d6845b01171442414040c601c5f0c5da5fd9305429ac59c285e605e70981533b88a7b4c0517060e50a2a7d34bcacb24da22c5b029e0981454f425fc26649aad0d788d7a46bda35f94d6c25a306af01ac00d640d6a06f7838181c3c0702070d01c200c288c274eaa052043830b2fe0c748b6a484685b485930c6b828f2950059508b171657a27f85858ac17058d0b2c059622bcf560a87be960a87ea960a8eae9656a4e707474147927382ca444fb013f164ecb26859362ca10ed101da40ee0076e579f051e44fb013f04a5e1e130ed1090708911da21d1d040042392147916d6846404ff0b0b1108e204f1641a225c0898075c0755a11a915ae0cde4338219800cca0d3b068d89814b7fc2dad0c72ac5342fa02fac18fc0c7f03f222b5c58e62c70059302da9215e061455c30c27959681e8158d486f646b38383c0c288c2745932b6a962e01fa914d6269f1631815710b4076361a3e8690433001988197e0671066fab298597909d868ba346d0cc00665065f819c40ce0247f56310472431cab0a1141e05080284818f01ef48ad716242acb53ccc10010a3c8f3751f0a26dc4c0a85e605e7034ed0d4086600667033f80d0806a8033309640080c8a7b0cee229ac0f7c8c3e05978b0b40f508a073cbf049a139f0f7703aa03edc1f76af3e08e4863955e7a167016740b3b02cf023a808ec0c77063d0b06c3b441dba581c8b17160b895007dbc2c680fd0a04f15f0909d837a21bd91abc0d670707a8f883ff03ffc57ea84c013ccaafdc27be0fb7502781f8915ae1d1a5302a2f381a768660066b8347c0d4c0bf702ae22aed14dc21aa0d5ca66f577b051e479f226dc4a800fb7516da9815179c0d3b435021980199c0684034a81aa00ccc0b2615e981fa1187caf720dec8d6707078185156d4309e0800909d4f2fa4b81140e041103d62101908a49e5e14d60aea4575a229c61fcaf0d0e0a8e0f46af0359c0decaf1219cca8e20c748b6a42da216b882942c9933441851184e85f8030087688570aaede0d6286b44359035a80e200df650e90401428f2ae554d6c26c21430a97890c1225e015ad24f7c1abc0ece43b322c5c0ed886ca036c81c04136c211c4eaa098151a768660067f0972d11cc84320240024184f1c268e13478ecf85930ae214a6c2b2d15b30100511cc8b6a4483899a11abc06bc4b970a7b4865279915b309bb831d4ac59083c254015aca2c5c56b4ade21a768d3e43300331c19bc0ce6123f846895968ad98080288e6431d22da90b68864e0657819211c3c8d5e035e0241d2e5c1bd156cc8d5e51f1048015f506f446f5237ad1abc06b00359037bc1c0c0e1e0381038682902a1764d76415a5682a04f0200a2399565a1e5e5302a34ed1a7c86a043300331c199c0cde06730199848fe19db046baa97c475a1c37142fa20b92e6c2c985646acda08e48cbf466321980198e0cde0673091fc391623ba565a0f3a552b0717c4cd08d5e03808385c3aa818e24b46ac5e0800851e448d2b258200211c948fe08ee446ba7f211e8414790b6c863a44db826d81e7487a445fd82fe80c100c0e4bb126d3080128f90803051e53cc8a1844a802acd4423820f8544887da479d232fd0cc28cc644db819800cc40cc7066f019d019fc06820673033ec0d58247f157802c9808e488fb152c023b91f6caa3a42808281c1ecc8f56445b1aec828f22c5c119e2ae2551d21404140e0f6647ab212680a1804c5425f210e9429c11c90a3c863952ce823b90a1c098e4264223fd097ca78d42d002d18099c0baa05b5219050de8865106af0381860bca9c1162e2ac7079d22c6854b01e7a0a3c89b715590147911f62a3a42808281c1ecc8f56424d01430548c2a5807db2229c549a0472523f823b9116c11a216342a3a42808281c54fe260555390472428f212680a1816314be7219e50cf49ce80ec2819800cc408ee467d033fc08686eae08008472428f223ec5500849a0286058c52f9c8679433d273a03b0a06600331023b919f40cff0dd5a10c810ce044a4203290fc08b4086f03da265243f0ca9607abc34ed0cc00679067f0a9e033621631475b0bce152c01ed11eae849a13c7212d910ce4af654ba9e5e5302a34ed1a7c86a043300331c199c0cde06730199848fe19db046baa97c475a96fa0800a5d64dd5051e479d226dc164c2a565475244f121f844a828f21404140e0f6647ab212680a182a461272219c519ce86600332819e419fc067e547b0cde466fa19c10cc006620332833e819fe0cf70262a12d9094a12fa386e1c5f20d30472534f89b1130141ff81ffc0fff03fb03fb81fde87f80396039681d6c0eb703c301f000fa20fdb03a121239511c94d4200423990a3c8ffe0477823ec542489f6150c83b7d13fca21e1ffc0464129803cad50b611a3150513c687ff0a7601dbea5300795aa814540e850623471c370e9b046513c8414180b2c4f1a11cc851e47ff01078084810944215058c80d5c8d5f4358a35994d840fba46af01ac00d640d67035e01b280db207010382835d80e2006d8030a2309d50e8148102fc03cfd3aa8268e0220026dc0890843204830120050c80f5a53c7252e94d2033fa1ffc046414470a2fd0a8c2887428f23ff80968299013cc83cfd136e2861028f23ff81f8e8ad714c8a2c5c163407e954ce03d690934050c0200210055354870543842511d1abc0d6a1302a15280d5c0d7e069da1a811034844a4330033380822043251a50400430a253d90bf027e45302a10441a7686a043300333819fc0666121904c882880a1c90c4808af050381c311c3486b00359038384f121852530ea4f608028ffe149c8a4f50a20296807e3a2b5c51f4040047ff03cfd3cbca60542f3034ed1a7c86a043300331c199c0a07066f033980ccc247f0ced854c411ae8f6b530109e34080c881f031801fa510ce059011f3a49a4c5dc100511cc85b6431d22aac4d6c294b4382a1c191abc06b003750375c1bde0e1e071302aa850be882e020c811210ad289070607818180c9085c842fe01894328418514bc025e246af01b280db207010eaa0281c080288e6542fa9a38105c75d61ffc0f5a4cd9a58b5302c11c90a3c8ffe058b82c680fd2a8fc535b09b08522606144613a97804bc48609079fa35780f4a89b703808385c3aa828720635a3d69189e0630024d03dad094a0515025b219e50cc006710687023b9116c27ae08008ffe070721ac81c342687143903cfd1eb4849a0a23a98150a940d3b435021980199c0ccf03330a17d082204064433a8cf8200aa3d94b46086b4b970def070f287487ff03cfd0800840147ff0a17d0822082e020c820bc51968d5e03780379c1bde0e06070f0a3391c1c87084359035a81c340d7e0224210c850e40f5a424d052b54c0a854a069da1a810cc00cce066781998080c84520821063a4613a5205410423990d780dc7037701c040e0a044849a181851120e04800eaa285e8473214791ffc0fba544303cad50a2842609efa1ab91abe86b146b321ad14d840d5e035801ac81ace0d6a035e01b280db2070103828385c1c0e0710036c037d80c288c27543a052040bf01d54134703cfd354e1c1804db811210864090602400a1901eb4a78e5431145687ff0107851120fba5443285187ff0211c48dc3cae1ffc275e1f751cef5302a34ed0d3c8d3e4350295e50cc0066206638333819bc066e06730199833b622fa0c28a6e9184f0a0703120638831d2162918d68caf35bb0d57435621980198e06790663034f84c0a712a13bca85213bf0b1718d726b61361104b92e4840187ff28558e0c07550635c14791ffc09f604ff03b7d3a6c4252162e0b1a275d127e0a3d09ff138f051e47ff095000e580eb603c301f441e56a799079fa26dc0802a7de541c818510e0a8e0e46af01ac80d5c06e8040d22a180b282a9a11cc863a42fc023bc4fc8841105430a075163e272b0553237390dd08d5e035901bc01bce0e0606bd838380892904b08ca0309d10f41c1802c5232bc5afc10011ffc07e953ef81129089284320437021e80f4aa7e80613a18044ff80f5a424d016504f1ca72b0a3e851f922040cfe434023b7d0cc00cc70453832fc0cd20406453781084208410010a3c8ffe04ff828181ed68edf42528145409a286814341219800cc40ccf033081019126c0a6f0210a3db82db22aac0e0ca7d21c1d0401440d29cb90d5ca66f4ef727da08030ffe13dd03d690b289f320d78a7d646af02a188fd416d915560d7a46bda1ac00d6406e40374015490ba229da080288e6539582069150c0aa646e7a1ba10a2006b0035901c081af60e0e02252185109001d544f13040147ff013900b28272b040d22a18154c8dce4374251f41abc06b206d7036dc1c0c0e1e06bd83838089484494825846500c288c274a40810c810dc08360e0c017e00c0227860f4b25a30435844a828f212680a1813aa0c748658065705e48657064887ff0496076fc535828f4100116d68937049b10c986cb01b684d1c277e0a3c8ffe04e303d6909f2049a028603dad099084a5028a910d8200a2399103486ae46afa1ac50d68a6c206af01ac00d640d6a035e035d80e200df60224a520411de11021ffc0fee4859a12441c1e870846b3835a80dec0d7e4763040142db218e91ffc0fff025a017c44e8085c605f702fbc0ebc0b7e07f723a1d21668491042b038390e10a5c54359035a809c806ce06bf06cd012ee8449441b272e847329cf408f29cd61ffc0fff03c281fb90e828491042b09b9cdd0c3ff81ffe2724075b83c380e84848e48dd26c3184f0aa649518401835721ad11abc0d6a06e701c141bec9bda080285b647ff89c59092c092e07372124410ac0977436721ac81af60deb476308e6423c271382b88afe848f09c254db486ae4358a35780d6406f40388016491e749b9d380c119408cc04514a9b040042392114008a4406e0b240b6a42da22d684cd0909246af01ac81b9c0705037c8185128fc309e08008cbf0687049682034339922cc2dee16d485b44327258c867584898229040682db24a0831d41bd11bd686f646af01ac81ace0def03740383c0c28a3a1184f059a09d611a88200a10a040d41980198e0cde067324e48597109d846b298b0e21c10011a768d3e4350295e50cc00cc70667022e819bc0ce60333098b02034116847744b7c382c1ab90d6286b446af01ac81ad407054a2306f4437b235781ace0e0f4bc506bc46bf235781ad407084bc506844342a19800cc40671066fa5918200a239908600431089105b64328218d90bf80c5f0b910fff039f29a4508e414790a1c969e0a3c8d3b469f21a814d18866006638333812360cde067301999318c96e5302c4939302c281c4efc16d90ba4128a08e48d3e52bca331c116e49360802886b0822844890278e7e825a1cec843584488239232fd198c866006638337819cc1d7f123f823b911ae88d64228022ed1d6c32fd39f88660066f1d7f86af0705866f01a5449c88aeb4673270642b9438791e74813c3ab442cd0fca8e0f4593016b12e7c1ff80e600ebf078b01f58164c2659132007e6823922b5c14f61aa3454f2239c1a2e86600338a64183ff03ff81ffe0fef4270074283ff03ffc1e2c84e01cdd07fe07ff81c6109c01cc210fe73362798412e11f642960b5849e60800851e420a0105411ac8a47123fa4aa425c41bb91bbc8d5e0358038781bd4982a0800a62c08b4840689e6125c852384b9823928f0d1d7c11c94c3c23c30ebf823b90ce286724ec2819800cc40679033c2617866f219c13af806600332833bc19ee095a12df05360535867bd4b5a85710330095f119bc069848b4a19880ce491fe0c748b1e05b5216d10b484cfa16d685e605e70b7b8200234ed1a7c86a043300331c199c0cde06730199848fe8f461abc971a0de8a4241bd70ad70b8302b5c38429cef468da6908fe441001197e067106930101948fe057204530235d4a842bae1aae19061bde0e1e249305b6431d21851184e8bfb05fd0303c0c0c06484e6785c8869da34f90cc00cc7066f0339848fe919a1ace06f60b69044844839d8e8224220b81034885a4ea186ae8382a5ba82db218e917dc0f2e43d721409218c715526fc717c386e044a4593106883008c2785b5a2ddd2b6c147929088cbf4e7e2198012340cde08d305a211ff047243389fc985b5a34981a5e0d3b05bda15c52be410d00a3c891b0228a59982db218e90d788d7e46af035a92ca4100108e48867021a101b82d10235d11fe8cdf43310cea86f7838780e104a1248fe235e126c08670989102a028c852e865790c48453811a927a213a20a3295ca17f619221a4ca5771a4f0695434b219800cc40671066fa57382b0015842ae42dad0bac0bae15ff0d3b469f21980198e0cde0673091fc46b414b91b7e902a46af01ab89efc2dad0c7287fe07ff03ffc0b780615030b030b8185e0618063d818f80e620e6603b101e300f9007d807f501ff00b7005b907fd21fe10e8a8cbe0248813800ae0253312a00fbf8200211c9117408b70477219c519cc8660066383378198c8f4619be86620d2d0592129b0100537661e72437a237ad1abc06b2035712d8899c13df8210820f8203494a81dcc85064a5f042924b30b360e9b0717c275810942351051e5293227f848dc1e6249ee8ad7054b815241f9ca510466fa19c10cc40665034b01a944a2687fe050381404179e8f5f526c0f6f9094892943f641c40ea0c94380b58732a080087fe127da19c50ce48ce6433001988198e06a4068783318179e8501050383dbd1ebea4cc126f040682808281c1edea4e41ebf0400523701e61108e24ca42808281c1ede8f5f526c0937849c88672467321988198e0d0f066309330203411c948fe08d7446b21140116c23ba093804520274a235d0d08924c48ff0400466f2337d0cc00662065f834380d0a24cc02032127008a413a608b8094f13d51c5f123e8928d157e212903f6229ac495024bd523fa19c50cc00695494b040042392235d11ac8451125501019197e86614663219800cc40cc7068b8345819cc0a9a4477275fc2a041170475c3dbe19be8662034b02ba90b40763a08008fce524aa33790ce086600332832fc1a360406453d8918815348a6b43b5040052440101914f6248a523fa19c50cc00d17054d229ad1114235908b8920208e48cc646638339848fe08d64fe4a22d83c243dbe08e49eef0a3d0a6e11112229815dc869643310337c47860472428f2229811ae8aee448d0690c34ac1414484c1d3609e614748200232fc0ce20406423927f2011ae845011dd040042032521014f60a9a453582c783f6411250d7886be46af0359c1c3c06f608099e72829e022ec0afc85a939f908e6458f079c91bd486f643580359c0dc80dde03810383c0c2885a502400755026862bea0d7c8d67037b01694163c2daa0a3c84da372905b6431d230d847fe3f6a1ffc24031d6f0867080d06144382a38390e108d5e0359035a80d5c06ce06bf04f308b3c1c151c1c8d5e035901ab81bde06ce09e6117183ff03ffc0e3085700e610ffe07ff839681d6e0f0e03e901d090f4a8f6b44ad8146409f48db7436e235780d600d9a06af84f3025e410050b6c8496049709768200a2399089c0eaf458f0589831d22aac0c9085a60513812150a5c843649e6123a828f23ff80cd00cff034801a7008209bab51f58abe87ff1b918453028785a3c227c39d48f0e0a3c8ffe069da68090cc00a1e3723051e44dba3a0821904488244a1980675c25ec26942298208414791a768d3e43300331c19bc0ce6046ba24688384235d114c101a086c12160c7485b445b522d6882942aac1b8e0dce037a0154116d485a514ed1da40a3d05b6436501b6409d889db45d384a2820022dad0ce28ce643300331c0cf20cc6069f012e133cc8e8a0894859220d11d7f11dd05ac39bf0a0702808f4f820022dad19bc8670433001994197e0d3b067b9dd1885b8b7b82c9147e91cc08e490eb00f0707bf03e780fe00fea42390a0e074f03bd80f740f8703e4211c8200211c916d6a208455f88dc508080405044b811300eb80eba03b0011a919bc86704330019941a760cf7068d812e12c6219e6074d22ded09500bb7074da153913fe0a6b10948eae820022dad461e8a5f0298014c416f407b803e703e981f4e0fae0403816e80a9c8d174346234691a36868e433001988198e06650667019c419de0cfa0340835381aae0cff034801a240ce0067c025c212e52c6207a951a121304098404be42af266d00b408c4608e4851e43ff08ccc4636843404c3023b912342326046b2301c121c08b60487a31c8239214790c728bf604c381905464c08ee448d8235d08a20f9a4503a1298239214790c72891a028c023590a4a88b604870329809a0256a08e4851e44c7215790a44050e02d00235911dc88b603d8a27fcec74100108e48b6b512d88bad124c049403bd03c18100c0b76025ca19e50cf48cf7433e219800cc406650667019c40d140cff033801a3845dc08ee4ebf81500153c854e42ac81568263414790868050e0989047245b5a18e544f622db116c2219c126c04b9433d2198819fe04c64262217d0141e84720c72864007ef211c8200211c90c72a2b5450781f0808e808eb0f7e07b31457e054e429b029ac0ab2055a1142284a00cc004b8465f819c41a76040642549060915e012e133cc89da0cf2867a43300198839bc8cff02fd1086820022dad0c72a11c45f3817d016de22a6513b012e10cf28660065f819c44442101a0800a2844330032fc0ce204065149219c10cca0cf7068d812e12c62054e44a783d6d14d607b644ff884a43f54100108e4851e4fe4023b90868050e048d8263911ac8cff4413819880cf412e219b40cde067f0345c153c854e42ad029ac4378263a08e48b6b431ca14240bec847208008472428f22dad0c728bb7020a87b58080c8b7b482d032fd0cc28cc642fa017d80cc0066206638337819fc0d160673015013afe08ee421a1eec85b5a18e51ffe05bc063d818f80ec407fc03a2a885c448c8660033c812e52c62049907afa281c3bc21c5f059321378200232fc0ce204065110888b4097096310b1e01290129e0f5f47a723dbd13fe0609043f8146409b08daa46af036fc0e0207050e6a852e867ba19f10cca0cce033801a3833b6054e47b7a29ac0a0221290fd9040042392147908280415025c233dd0cca06700fe421e98537024d839b204b943f6219e519ee86600332832fc0ce206700ced83dbd0a0284a616d6863950eca2ddc0b780c7b031f01d800ff80fce456b887e525129c14495c8d178200211c90a3ca1e7054f2345d1a36868e433001994199c0cbf0338819c00cf81ef2080d08ee448d88d68200229ec080c8cbf433002c980cf20d170b1882a7d1ebe8a6b05038797c3f64100116d6a14e10d7886dd0cf2867a467ba19f10cc00662033283338197e0cdb067f819c00d1c21b8456b87731153e928904930125014d621bc0262a2adc262414790a44050c0287211d877fa160820022dad097084b94b1886798124e0936431b040042392147916d68a5f0298014c40f7007ce07cba153915ae0d1743462346d0cc006620332819c40d22069003380864c11dc8434048d82ae911fc235e08e4851e448d02359121c0488158d0400428f22dad0c72a160456b87771381e05f405f502fac0bec0c7e063b085a1082a0406465fa33190cc00cc7066d0337819fc0d17069b83398153e8a6b10b6a10d03ddc419a0a3c8ffe10aea26390a1c2d1e08008a9e468ba1980197e0691020322098563c3de80fc807e23c57040045b5a18e5176e0415020327b58197e8b7b4330017d017d607e4468f82b5c55dc100108e48b6b420201014112e044c03ae03aad08d48ad7066f219c10cc00665069d833dc1a3604b84cf302a79176e2dee0a782a7a11cc85b445b5216b8212486b20241014401b5e0db60c5da14b909d889ee138f0b2f3cbf051e433d233dd0cc40665066d833fc0ce0098e4291014301154235e08009ec00f7e081f840b0840205370211810ce093602a7212e514ee0679433d233dd0cc006620332819c40d02068a068f0355c1ab40668034801a700d44067002082227841f40b2641ab07fe0e6c8227c08a420ea459b81e101efe0f9f07ef81fc90fc487ac43f4216b0140e733208e4851e45b5a18e50aa8208a04772150112340bb702ec0176811ac890e02440243c09a212b8452302878195619060802851e45b5a3ffc15561f33102e078ad0aa8208a02a0216b0176e05d802da21bd11bd686f646f7235780d640d6706b501ab81b7606ea06eb81bc01bde0e1e06c38383c1b8c20a5420601e140f120e6e43b222aa80a0c05684ea8a21b810fe04610777249f43bcc10050b6c863a47ff8824914ce053403e803ea81cf68ed742b422c390a0c0c5b0318021fc10fc1b360c9107fe0fc2a82301dbc07710fbf877282300141846fc11c916d6863947ff014f83dd60b7b42fd02e690abc88fe064b0b478200214791a76869e469f27b590cc0066206638104408400cde033c833f80d040d0f0673033ec0970963c020a8209c097c054e454f229ac0ab2055a04c72148811ac1fdc102e07f1cf15c1ff81ffe078407cf9e9483ff08115166e078407bf83e7c1fbe07f243f122c980b5805b4437a21bd91abc0d6706f7838781c1e7dfe11cc863a47ff8806c3d982025420f080b1406a877c03c021e140f120e6e428302cd9019c2c983e667ff63d2c8d5e070f044c90b5c064842d31e9787ff81d901dae0e6b474783b69164c807216d68a9f454f214d816f69cde45db819800cf212e23fc6415a0ffc0fff0feea1078108e19de465fa33190cc00cc7033c833f819f60b260f9987ff81dbc0764076b81dc40ee48e6b476d279ac38be05b445b5216b80b4c4d023ff81ff53fe30fff3ff112d444b72187895ec1e140f121e9b1cdd0fff03e803ea83d3639ee3e6a1f830ff3a415d0de886f646af0359c0d5c06be3dff07fe07ff839f927381f9a0de886f646af0359c0d5c06be20971fda3c570b3605978edb820027df90cf28cf7433001994197e06710340834380ce00406420882c9808e49fc74fe4023ec47744f6428f4100508e485b643ff016b00b6886f446f5237ad0dec8d5e035801ac81ace06ae06db8375c0de00702070d0383c3f301f854497012600f120f1643b2223ec11dc85060fd201de508c2063009f3051e44a78145808bc09eb4627831b93aa80c264300818242c923bba0802851e42db23ffc14cc0a67029a039ed1dae8568458722c3d3e1c887f062781164129e0f47428a89eb8200a7cd440d41ff81ffe0fe649ce07418891124982002147916d686394b1886798097084b94cd882ded129c049905db812a4176c05d902a72101914d40a6b02ac81568197e86614663219800cc40cc7066d0337819fc0d5b067d81ab0097c098e429102918147c050e050f022a80c8288d70328832ad0b500b2602da21bd11bd486f646af01ac01ace06ae0378038780db406be0f99810051ffe1f370f9e2205cf9a43ffc3e5887d003a0a4eac76f43a580f0a7cb21ffe1e751cd507fe07ff81df01eec07c6439e24e703b5410050b6c863a4f8427c790930078903b221e090a0c077843242188408ac13ba0ffc1f1703b881dc91dae0edb4f359ccc83ff03ffc3e1c1094074381d111cfe8e7642809ccc8200a16d914cc053403d921184587c3ffc3e061eff473da43d476bc3ffc1cdc87644283113283ff03ffc20967a3208008b6b468ba1a390cc00cce065f834ec0cf819de3ba304b844138235912347bb61154515e123623ba0a1c263a16d688460433824d80a9c84b9429f019e50cf48b7b4330019880bf40d1e033401a400d440b9a42aa010410ae8157a08008d3b435021980199c0679033306778080c89360973040045b5a211c153e8a9e429b073790cc00679025c22edc082a70120ffc0fff0eee21078108e08460cef232fd198c86600663819e419fc0cfb0f54a2c9c1dbc076a03b881dc91cd68764076b9e7187ff87a843d22877c03c281e241cdc9e9b0ec90fff07bb01f401f540e7b476ba141811cc9132483e044c05b541b080de846a20fe4874049ce076e83ff03ffc3d04073c03a083a1c0e889cee0735a76393a889c5f05ad04249224046a20ffc1e750f3ea3f9927383b7a0ffc1e7803b921418277046262738076a03b89e7183ff03afd27383a3e210816d2164c139c0f358717c3b1c907c0b69051e42808281c0ed08ecf424d0143012dc84a5095ea12f80bf4131638be427608008472428f22dad0ffc0ffe07ff878303c56079c03bb038fc1e7e873843d123d181e7684910270032f815ae17060ee62345d1a36868e433001994199c0671067781a441a760670033e071283b4e99db0e77a246811ac88d7422d01220121c0406440f025bd12b48bb702ec8565828f21ff81ffc0fff04db877700e50078003e603f3c1f8c0f7b07e3a1f941cfc87e6424881380197c1e004294877753bbc0f674e2f82c9839be8b5a3bcb0867049b04ae025cc14791ffc1e0644db877703a583f1e0ffc0ffe07ff83cfd0e7085700f451dfe071f9dc8828f21ff81ffc0fff04db877700e50078003e603f3c1f8c0f7b07e3a1f941cfc87e64eeea77781ece85010e2f877840a5c8a36059302da9212486b2031818bb86dfa1b8538b81b8a398c66c63b443b6a08008b6b456b85c183b988d17434721980199c0d3b033e06798097084b945bda24d885bc100129604a2a0a320630334d07fe07ff03ffc0f380776079fa1ce10f448f46079da1e8415ae17060ed3a70851a2e8d1b4347219800cca0cce0338834ec0ce0067c0ced871281e6c879a4280818c0164c0519334d1da20ecd17ce42fd1809848d916a86df852e8593939c8859816d9155643320b6c8bfb06132185117741d9402202305d1aee8d6a0e0904d604d5014b9099886e043580da68e2f82c985b5414b90dc086b007130169832843399325a0671467321980198e0679069f1c4a828f22468116e235a19bc8670433001994197e0d3b067b9c4a8224212004efc10050830082f09f305b6431d22cd80b6886f446f5237ad0dec8d5e035801ac81ace0def0703038780e040e1a0c5da383c224406384eaa0184538308bbf0607817210c4019220b6c863a4555911f82da245b846fc7514200c1ff81ffe1013465f01c410e888772435901ac484a4213840d42cd8e65c357835b43578ea0437d8924c1005155606ae03750375c10348aaa020c856889e6240b489541ab91abc0705085993c483ff03d791edc8fd7431801890d67c1ff81ffe1d2703a2215b073f41ff80ae00ada0fcd07fe07ff839bd0ae03cbe0ffc0fff03f9215c03a041a5537721a5a0ffc0fff042385c1838428d17468da1a390cc006650667019b00d220d3b06a7019c00cf81c4a0e16821d8158c8564453d0604865fa19910cc00665034a81a50cd3c1414793411c90a3c8cbf466321980198e0cde0673023b91236045008d3050502830765856b9ca187ff81418735c3ffc0a0a39be0820929c19bf0b6b465fa19990cc00cce033c81a802b0019e616f70b263885040045b5a32fc1a7612be080d08a60433824d893e42a1c40d416d9184e8c2645cd9c0382352690867bc4a14388419a0bfc418242b542cbc38be16d238be0b260b6908470cda219e519ee86600332832fc0ce2067033b7097a425e21280819c38790e208d5e0359036680d6245b6164e1dca0b6c85ce05cd865085ef06e64e00416d91774305a1b3c45b61c3c871046af01ac81b340e17037c831bd390218e20c709829031005c88200211c90a3c884704ff05c1838428d1743462346d0d1c8660033101994199c0671067701a400ce0067c0e2988ee86b38e0f822888d7831d237bd0df28d5e0359036fc0e20052e464d864882db225e938e012f20b6c86c2436221b151abc0d6706b5037bc1b3c070e04bd212f118de863845e302e9c2e4416d90d8486c546af035a81bde070e02e42311831c419850cc88662033281a600d2866ee0de88deb437b235780d640d6706f7838781c340e0f2431051e44fd19d5848d8235911ae889f0228023f808fc040644139c3f82002147916d6963c0ac0026d8384a101a1174101a0c6005b4486898bb828f22dad0970896f44db812790a6c05cc157d06bc46bda35f91abc06b206b5037bc1c3c0e1a0384121882002147914f60ac644130104809708a4711ad04b9449d8b7b85370108854fc4a1cd4a41a3923e08cce0423019f025c429e814f67012198e349e0b6c863a432b02efc60bc1001080409360d4a2492c25cc10011a7686a04330033381a2e0666020324a1c14f61baa0ecb1aad16f7063a45558327830041ff81ffc1bbc4d9ea37bd0df086f9437d237d91abc06b003590359c1ad406bc06cd036fc0e02071206bb01b780de2071006ed81ad00974901309b986f850fdc85701fcd08e643ff06efd15b4057007fb023bc37b01006373a100637a4886b0289022390a5c883626a90aab05ff86f100a5c9ad50de0010050c74881a48198107010740a3b432c9aa68200a2399120c6922197e101a377a10060ffc0ffe362504ae10351bba367b1a980b6d1ba9080306600331032fc0d18148409431a9486f7a1be51abc06b2037a01c40202641b222a61b3a33e4147a29082a7a1bde8df646af035a80d780d9a035a0698c224c23990c748b3e059f8b67841b044083ff015c015bc3efa0b6c863a4da222fb80be06e3a0cf00682025604d1868f834dc168e2afa0ffc0ffe03e303fbd36a61b4d42db218e915560bd70db922cd80b908def46af035fc0d8c07010dbb22ff917fe8442064f024f8d6e42aac0d7807010da2844a8200a16d90c748aab05eb817211bde86f846fb235780d600d6a035e036fc0de80701070b81b780d68106c45ff211080c840c9e0326014b918dc881a4d88021e80c6028ee15561013465d0387917fc8d5e0e0305b64da4a35781bde6a62155606bc03808223909942ffe364a8d5e06f79b3d83ff03ff81fdc112a1fdf05b643ff017c01fec6a621b1c1216138e276e0a742bea144e0a3b0a5d05b6431d21ff817de0ff642b8030990e0c87084358035a81b2c0d7e0225221ac4a3c1ff81ffc06bc06bf81b080d8c06ca036c836fc0de8070503848385c0e241b0c47fb23fb9197c0570216705f01fdf065a0c9108e64447212280cbc14ba0ffc0ffe02f801f181fcc1b051fdf08ab08e305b6432f02f5c0b9086f8437ca1be91bec86b003590359c1ad406f1038801b601bb606b40d5906b2c111c844a4d75814b90a200512128f08a708d3063a429306b5435b21adc063726b890b4a0c9a189d063a4242a2d990cb20458431086488597816c808b012160802881a420d020dcd68418e9195c063208490194032446b38164c31ba18ce062405730589847321200120c086b0483814b9128e9ac14633818c8d5e418e913b6865004e3a28d8324418e916cc8c6e432c81888324418e9146c04f60324218884edc2399166c1a950238a1200447434ed0d40866006670345c0ccc6a52347e10060b148b16458f0ae6828f229ec107e0a9e468ba346d0cc006650338819c027b2429617ae17220c908b5a0cb5135608030400420325210b50421ac26642aac34ca06124d43a69f9127c06004d3b2688c380c25e91b348d9b4d0ca35780d600d9f06d3025fc9d6c100534ec9a1f46af01af00d94094742651a418200a16d909788d9a4367268651abc06b2026501ab81bde0dfb06bd82239103485c8441b85e48382a69107074410825d46970d14c1ab91abc0dbf34b7067043328d1b8d23014482974100511cc85b6431d225e9097885d205d382069347608360309219580c6c8e1a4359024181af6223a10348836111d0dbf4370a3578d164198093b4199433842239106c081a42202357d0d6035da080288e647072383d0e1086b206b3835a80d9c06e206bf012f10a5c88360483088e835901b38343e12f234321a2109e6025e909789a2246af1a1f8365094782db22aacd06410050b6c86ae06f782069096217220b6c8aab06cd2366d0d9c8d5e035801ac81bde070207071a05840d210f044741ab90d688d5e06b501c040e0a0df60300017210c0a184a0800851e469da34f90d40866006638333819fc0d17067d8199815348a7b02032219c0990898f426d04be85b5a1ff816f68bcf469da19803524107040d41440cd3436fccf1c1479136e0937097305100a5d051e47ff03d6913f666da08008846219d125116d70472428f2211c33aa08ee445b13d8820021479123608d6446ba1170113e101a0a3c962d448d8114046bc16d90c748705070b831bd0c70865602e8061282db21ab90d688d5e06b50385c1bec63660ae22bfe1abc0def2245081a420d088e87ff05ef07ad460a028f43ff82c743d6a0a3c89b7025ca12e1126e0936257b04e4047d8665d0ae066920ae42bae0a5c972a3177194c42db21bd10dec8d5e06b3837bc1c1e05c8489101814613c10e008bc652608028ffe03e003f6c2f78990e45270660027940edf4a23853d9330a0c274891237bd1abc06bc27bb0ffe03040303c0f4a995a1f8f040142db23ff815b60c1a060f03f1d32b407a54cb6a35781b540def02e4265bc40d410e008bc105a10f404b209b10401435e0206910f4088e462d99668a5784018200a16d908300419026c236ad0dac86b0035901be01bfc05e40b91051e44db012940a2a04b8433ca19800ce20cfa03408405d12f6043a133d1706080d0b5a0b690ad70a8105840af90400465f819a8080c8a7b22430ffe028303b7d163407e9462d864991abc06ca036901c141c2e192c437ca1ac80da0086b02662266d12fe86080309217b04a34331c663416d9224406124635a1814188c17221b3e0def0891021ac323a86b206d38383831dc13320b6c8d97070d031ad188c05c84302818490e0c86b006d302518a5744c000bc88a7727d7188f44358144831d8190046af0367c320886b2062d98bb86d381b84099898e10a5d06d206df81c141c2e04cc4297262dd0a3806f944bfa1ac836841ab90d688d5e06b501c141c2e0df6316f06124304097f85fd18d7835721ac51abc06b20365036fc0da009460297226590a3825fe0b6c86c24362a35781ad40def03870172118b431be0a3c8ffe062d860c8317686b203680369c0dc2052e428e028d80f4a897f07b5a26d8132c84a5025c25f111bde8d5e0365094686af0e178200a4a6108028462103506f9070d04488637c1ac870d418e922440c6f432b0612831d221ac0a2404560c530425008e286c246c3235780d600e1e06c7189f831d21ab90d628d5e035901b180e20048545a706488200a1ab81b3e1094040d225fd2410087a111d06d246d3235780d6006ae06c3187287ff0612431123b7e0d8a8d6a0e1d07100c91063a443581448279498650c38a35780d8406ca036901c241c2e09460a5722fec183c0648431c21c41189c86b2022b01ac4212811c60b6c863a43570367c1bde0e1e084a044880b90864845fd86164c14c18e917f405ec0c27235780d5c0d9f070f042500c908620031c21c311c3486b00359036981af60e0e0266222390c2489aa12ff05b643690385c295c8ba70c710ffe058d01fa50a24183e470f260c91abc05ec06230385c31c418e90c908bfb031082d380ca087124713235780d600def038613d782db238790e208d5e03590385c0df2112202e423178637c26d8094a12e20800840145b5a3ff80cf2867c433003338197e0d3b06a381a3816f68a7a054da29b814d6040643f4a1044095205dc462784488188c0c6b48fd8e1786af01b0846fc147916d6850c04db812682c6297ce495c219f110ce0ab7066705f340d1c0b7b453d104789918470824e029b820841ac8388429e809500a9b44b7a29a80932175216d68d3b06a384c545bdc100108028b6b424c812700ba88a6a040d25f3408220b7b4203229e8197e907d1537051e45b5a12e512de8521095ea12a008a40b7b469da19800d0806a8061f04ea898a051e8200234ed0d40866006670345c0ccc1047453d8406833ca19e90cc00662069d8355c0d445ca60a3819221ffc163a076fa247c2dea8ad6056d82b7c1f8e8fba4b7d858c41e7e97060b1ca345d0d1886600331019c40d220d3b06ab835680d44047245b5a16d91ffc08fb04358144811dc977e484a21ab90d6286b446af01ac81ad406ca0369036fc0e0a06d00388037d82026172904cda13310932094644bfa25bd0b920b9f05bda1849095004d42d3f051e45b5a18e50c748ffe065d85d402e908601060d056b016f69580053d01e950c10175b044721af11af48d5e0358038781b4c064844cda192409320641425ca25bd0b540518029202ed8655c18e50c74886e04d501595099885aa0369219051abc064920c704004200a37bd1bec8d5e06b501af00d685c4608008ffe0b9621c150e0c8e0f4384235780d600d6706b501ab81b3e0e1e06d301b881afc172904cda1331111c849904bfa5c3412de89a702032253cb4fc5c642e525c3a0d641b8616d685b6431ca18e90bf00bfa05fd817210c908baa032882ded0c82893a029b030e85cd4100108028e1e4388235780d6406bc0358822392e1a14af080d11220c250401428f23ff80938081a425ca21e8ad242dad197e86664330033381a2e06a0054fa2a790a6c0a7a16f70679433e21980199c0cbf034716398b4e85ba90a581013470f21c411abc06b203588425023264562279496dd0b6a055310e0a870846af035a80d5c0d7e084a16d5843d0251889dc37bd1bec963246af035a8084806bc035a0465092c45aa42d9a870848d1a35a811b40d7e24b105b6431d23ff82d56044a435e235e91abc06b0070f036982d740f3f4941a16d91774060c02e422e7ca57410010a3c850c04db812682c628679433d219800cc40cbf067f8101910ce16aa099114ba42fc163d884a2236c0d5c86b146af01ac80e0a0e170388121885370a9f87b5a1400297410442d0c16320b48a42510d5c86b146af01ac80e0a07100809954c896f810050d7807050225252e9103485f80358a30990d64478616d68ffe0300823ec2c6416680b18858f02b580f3f43d2a21ac0c120fc748910573016f68d3b43300345c29600fba4215011290d788d7e46af035a81c3c07082b770472428f22dad0b6c8ffe033ca19f10cc00cce033881a041a76068e04772591c0b9085c905bda12a425ba86b1435901c40202613ca4b2403f1d0c1207a544db028bc10de13462960494e0a3c8ffe0607018180f4a8fc744db0129808720a2f09a311220c29051e44db11e782321627820023ff815ac0adb056f83f1d25ee3eea23cc10060a3c89b7024d04b986b50d7e8239214791a7c95cf2bd10e1e46af06d282002147916d685b647ff023ec091c1512079fa21ac2aca155c4acf056e81f74904a0aec857a02bde15ac05bda2ea80b908bfa0aff81019197e8cc643300331c19bc0ce6080ba246811ae88a703f4a2c7c197614470c29051e424e011480972896f452381484095008d7466f2337d0cc00662068301a1409c4273a0a3c8679467ba54510cc006650229145a8200214791a768d3e435021980198e0cce066f033980ccc101742032246808a4235e08008472428f22dad080415140ad60573016f68d3e4a98a331c123449360b6c8ffe05d5012a42b0005c844b7a1e9517f404990a5721b491b4c8d5e0358038780e0c101329030400428f23ff82b4684020a8a056b02a3e04b844db01e950c120fc7456b9535828f216d91ffc05c9049d0172109728c0e04db07a582db255a82b3a05c842e4957d8aa094a98200214791ffc15894330032fc0ce20406480ba114828c4891a056b8235d1f8e86704304819940f4a8cf72b010ffe033c8345c2b0007a5430483f1d15ae0a7a153d051e44db0253825c410010a3c8b6b47ff054a516f68ad7069da1a811f8e86600667018240cf2066603d2a1019136c049c09730ffe05d5018182a528ad71f8f040047ff02b5815b60adf07e3a3ee92a6a14622a7504014aa92404d1c3c871046af01ac80d7806b109ee844a8aa5852a408948d7e46b501c202244309e0802954108910309d0e0a870846af035a80d5c0d7e27bb040146f7a37d91abc0d6a035e01ad09eec54a5080c8a7a065fa41f454f41479250e8d174a858d1b869da34f90cc00cc7066f0339811ac845a202f040045b5a5188080c8cbf433321980199c0d17035012f485b5a3ff8095204a605bda1e951a768609033003f1d1a2e52c2080093ea0a3d051e44db81268295a84b9433ca33dd0cc006650338819c09ed410051ffc086b0a5d23cfd0bf014ad430a21044103486ae435a235781ad406b606fb0412842d410010a3c8ffe0a5484488184e86144300817e029aa88470210820f81f7484064a3f232fd1b9c86e84330035780d640cfe070f035ec2902044a43d2a10c810d609b6079fa1430a58c14791ffc14ba022521af11af68d5e0359038781c3412490a40848611f8e87a54280826d81ed685150252812e10cf28660033881a04202e843a09a3051e47ff010c810d60f3f4286026dc093412430973049a09910ad7250f0411103505121337051e4286026dc0934508608008401428f22dad1ffc0def46fb235781ad406bc035a0112908928432043583cfd1034850c04db812680822087a0a10a1e9508420406465fa19990cc00cce033c833f80d40096e4264225380bf42dee0800883f02110406831d24aa00c101922220c16da08028def46fb235781ad406bc06e701ad026ae1126080285f0028284f10184e861448f18112510348836025e236691b3c8d5e06b3837bc1c3c0e1b224d051e4229029b8153e8d17468da19800cca067103380405d1234235e0800851e467f233fd0cc00662065f819c419be1017448d0235d11ac8452022d04068200a14791ffc0705470721c211abc06b206b501ab81b3e0daa06f7838781adc06ce0374038681afc140c02252112510d60f3f440d214300822087a041b81e9509b412a207dd2508c1e56850522e3049a0423810010a3c84b9433ca19e919ee8660033101994197e0671068301a140ce00406480ba1148123409ce4234222d8271410010802851e47ff0107827980f2b49ef83ee927ae8a4e028083dad10b4841104170106008908432043583cfd12fc09b7024d026b8097287a5433ca12940cc00cbf020321148950c4f8c823c19e519ee86600332832fc0ce2067027b70d17433001a441a9c421e08028426103504484417081a82032405d08b4091a11ad063a4891018e118de93cf062d8648866fa1988342c16d90c400c5e0b9104014212881a828304f190e0a9327234713c4084a13bb835721ac50d688d5e0359035a81c2e071006fb1218886d04edc08e09208240706c24362a35781ad40e1e27130fff066b8347c10d42afa15f41fa610d6265a26a618ea11cc863a459f03da916d485002749090727410401437a237ad26961bda22aa46a20c748c9f064d09db8200a23992710889a044d823d811ee075e02830237d0d848d874362a35780d640d6a06f7838781c1c070e243108e6431d24dbd212886ae4358a1ad11abc06b206b5036fc0de80705070b81c401bec05b4485982cfc0a0c12184473218e90a140a160a5d08e6431d24d650a140a1603e2014180a5c8dbf4370a37191abc06b206b5037bc1b0e0e1a06f70448808e08c6f42c305b48473211e899ec4b6c5534462c238410a4933426ac22041b091b0e8d5e0359038781bd60e0e084805b486af01ac81ace06ae06c381af82128118c08e105b645558442029d442bc2166431216b41922265205b449928b6a8200a213c40d418e90d5c86b1435a235780d640d6a037a01c141bec05b445b52412821248caf184f06f44991235780d5c4252215e10b320f90460103508e6437a237ad0dec8d5e03590359c0d5c0d87035f0465021b6237a0bca185214f44b720a1809b7024d012e50cf2867a43300198819f40cff025f04c585b5a19e50cf486600331034ec0d200b7b429b0abe85b5a1ff80a6c0a8e05bda1a790cc4069206a79087854fa4a1c14dc101a153e853616f7046025bb040049748101908400a7b025c2105925aa19e616d68cbf433321980199c06790350025b912742dee0de88d5e035702068200c12a02ee420dc40d437ad21a02a9a0dd0104a254912b0252f06600cd50400428f226dc0934096e425ca253c108c0406495ea32fd0bf40b9a433006a18200211c910be07294727a29ac15ae108b0ac90a7e16f7040045b5a253c095043260cc032fe0cf2867a43300198819f40cff218b12b0080d086608210472424e04a85108c086604b7a23b9249819e60b6c8c27430a23038891c2a99150c206a20942a9a09380a6e0423025bd24f410420cc419a20b6c91f20935854588ac89178203232fd0cc28cc6433001988198e06790341033ec12dc899e424d097b8203229b8108c2a7e08400a7b153d06b20df30c27430a22fec17f40648430285c8825281454268c10410972923b0cd1040142da247ec37a419c4477437a91bd686f6435801ac81ace06e403740383c22162a9e0bc0309e1abc1aba0d6405f8070706148473218e91ffe050a050b01f240e788f1f4282014b91b7e919a0dc304aa13d7050423c108e64477811e40a0c48fa164e0ffe02ca8fba88a122ded1a2e86601a770ce611dd06600ce3067c4667068e82db218e90c288c2743030303c89241321247a19ea108c049c022a04108593923783310cff8342a198833d444a80978916d22b70401447323ff81ffe07f903a121125089491a308b284561230e04800483045891abc046e441b821e81b760dda03780379c1c0c0e1e06c3a404c0d6406e102972484c90ac44880c289126184f0591090891f6831d219645afc16d90c748cae0324228ed0c6205c8460b817f0613435ed23fa86b202300361c2384239908949194424001ab922b811c6080286bc46af01ab840d42b5c0a78153217f4172215cc2c5a107684f812cd0bfb0ca105b642ef054582002345d0d1c86600667032fc0cf8040642100129825c437d910348d6a0d6906bc48c5119c8388101388d18471c230e11d748ed235788ac4387820260b27231308e643ff03ff81fdc0fef48ac235781c3c101308ce045c508948d9e42400359c0d8811ba0b6c87fe07ff0464c202611b007f703fbd23381194435721ad11abc0d6a06cd037d82254097a425e21851184e85d202f085c888d3a35ed0d7c86b206b38361c0dec0b2708cb08e6822522c9c226e9193202707054384245291abc0d6a0357035f88ca41af11af68d5e0359037bc0d9c45c608e2848216d5118c08030401470f21c411abc06b2035e01ac40892841a103510c220270470489d0d878473237bd1abc455e0b4423ba080288e64555812f112f486144613a18010992081a4297220d812be083a0257028ed182e89160ad1112a025e241044bd444806f5c10050978895f1035089f11af083f045d08d6882204bc86638d3e8224a112910f604014473212001034846e435723578361412b851dc23bc473410f040d423990d7806c22287044a46c3a1ac86bdc1ff8229c89be02700f2f83ff03ffc0e8889bf1cdf08e6470721c210d640d6a06c3835f821b611ba08008b6b42a622a69179c0846021010c984bf89968359035ec1bd641a611cc90684240037ad224011c611cc85b446f5a1bd90d640d6706c381af886ac16d90bd40bdb0b9105d00b9105b6488d863a8324217f02e44443c2db4253c20b41ac86c3c19300ba018021ace0d9e0979111502e422efc0c0a06364326064882db218e90ba005fc031b21958324417b00bd0172209a2908519fd05b64555829d90ba20b9e0c290aa74553217440bc01722080288e6437421ba50d640d6706bd81b100892844a4240020690834237a080288e642db23ff814cc053403e92437c1f2c8a6b07cda16600b688dea437b21ac01ace0dde035f011290900434e0900433e0b34055142da2434437441200225423991bde8d5e035e01b080894848008e305a515ed0e1a43590deb835906e884838af68210040683580dde86132309d17361802080c8b7b433323338350412f8262418e920c842a21abc387a209c1051082a841c120e6108008418429509c010b6215504a9080d047247c303f7c477416d90c748bee05f78c26847321c211ad4090706bf044a885082c9c2da423990d7809070895047243ff01f140fe423ba08e4909c047721c8484dc16945b543958164e0b5a05b5242490d6406b10844210050848206a0c74871020a50b6a430a2309d0c9c0caf0c910aba4348a198068fc2c9c842418102b2c24dc262c1980340c41f05b5411c91dee078411dd047243dc83e7c4774198068bc23990c748b5a02d30241c0c90844a48158e1e83330406823923a7c0eb223ba08e48fff073b81d00477437bd1abc06bc022522399120e2daa0a6c0a7a20c10d5e070f064882b2a15582b3411c916d6905a047723f781fce2dee16d687c207c70b7b8593816b02da411c9166e0f7e11dd05a60c91047247c781fd0477411c9141c0f7f11dd1046089305b645ed017a42e442b5c54dc100510f6206a08028449441b081a8200a1ab81bde081a4200a16d9106c04b10224a17211afc85d206b501c2030a410050b6c895f0258020690b9086b446b50df686af06bc8200a36fd0dc48d5e06b381ab80d7c0449443d081a8200211c90ffc07c507d581fc8080c88ee46632331c673411c91ffc07c007ed88ee831d21ff81ffc100807f703fbd0ff207c103f7032d80cb819220c7487fe065b832e8197c0ffb03e303f981fec1922

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18562 22657 == neg 38 ||| pos 60 ||| pos 66 ||| neg 78 ||| neg 96 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| pos 60 ||| pos 66 ||| neg 78 ||| neg 96 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18562 22657 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩, ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩, ⟨(m.upC 0 1 [4, 32] (by decide)), ⟨(m.upC 0 1 [8, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩, ⟨(m.upC 1 0 [0, 5, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 10] (by decide)), ⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 10] (by decide)), ⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩⟩, ⟨(m.sepC 3 (by decide)), ⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 35] (by decide)), ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 35] (by decide)), ⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 35] (by decide)), ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩, ⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩, ⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩, ⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 14] (by decide)), ⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 14, 22] (by decide)), ⟨(m.upC 6 1 [7, 14, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 39] (by decide)), ⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.upC 7 1 [5, 23, 39] (by decide))⟩, ⟨(m.upC 7 1 [3, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 2] (by decide)), ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 2, 26] (by decide)), ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩, ⟨(m.upC 10 0 [14, 2, 26] (by decide)), ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 2, 42] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [14, 2, 42] (by decide)), ⟨(m.upC 10 1 [2, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 15] (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 3] (by decide)), ⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)), ⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.pinC 12 0 (by decide)), ⟨(m.pinC 12 1 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩, ⟨(m.upC 12 1 [13, 44] (by decide)), ⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [4, 28] (by decide)), ⟨(m.upC 12 1 [4, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 45] (by decide)), ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 30] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 15 (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 0 [24, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)), ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩⟩, ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [21, 25, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 2] (by decide)), ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩, ⟨(m.upC 18 0 [22, 26, 2] (by decide)), ⟨(m.upC 18 0 [26, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 22, 2] (by decide)), ⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [18, 17, 51] (by decide)), (m.upC 19 0 [17, 23, 51] (by decide))⟩⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩, ⟨(m.sepC 22 (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)), ⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩⟩, ⟨(m.upC 22 1 [30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩, ⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩, ⟨(m.upC 25 0 [24, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.upC 25 1 [24, 29, 17] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩, ⟨(m.upC 26 0 [24, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 31, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)), ⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 21, 13] (by decide)), ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 14] (by decide)), ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩, ⟨(m.pinC 31 0 (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [23, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩, ⟨(m.upC 31 1 [29, 23] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 63] (by decide)), ⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [33, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 42, 50] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [42, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [35, 38, 42] (by decide))⟩, ⟨(m.upC 34 1 [35, 42, 50] (by decide)), ⟨(m.upC 34 1 [35, 42, 2] (by decide)), (m.upC 34 1 [38, 42, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [42, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))⟩, ⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 33, 43] (by decide)), (m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩, ⟨(m.upC 35 0 [33, 43, 51] (by decide)), ⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩, ⟨(m.upC 37 0 [36, 39, 33] (by decide)), ⟨(m.upC 37 0 [36, 33, 45] (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), ⟨(m.upC 37 0 [33, 45, 53] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 38 0 [39, 34, 6] (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩, ⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩, ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.upC 41 1 [40, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.upC 42 1 [43, 46, 34] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 34] (by decide)), ⟨(m.upC 42 1 [40, 46, 58] (by decide)), (m.upC 42 1 [40, 46, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [40, 58, 10] (by decide)), (m.upC 42 1 [46, 34, 58] (by decide))⟩, ⟨(m.upC 42 1 [46, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩⟩, ⟨(m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)), ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), ⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 35, 59] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 59, 11] (by decide)), ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 0 [36, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 13] (by decide)), ⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩, ⟨(m.upC 46 0 [38, 62, 14] (by decide)), ⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 38] (by decide)), ⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 38, 62] (by decide)), ⟨(m.upC 46 1 [42, 38, 14] (by decide)), (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.upC 47 1 [46, 39, 15] (by decide))⟩, ⟨(m.upC 47 1 [45, 43, 39] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩, ⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩, ⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [56, 16] (by decide)), ⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩, ⟨(m.upC 48 1 [50, 56] (by decide)), ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩, ⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 53] (by decide)), ⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩⟩, ⟨(m.upC 50 0 [51, 48, 58] (by decide)), ⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 34] (by decide)), ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), ⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 34] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 35, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 59, 35] (by decide)), ⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [59, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [53, 48, 60] (by decide)), ⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩⟩, ⟨(m.upC 53 1 [49, 61, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)), ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 39, 23] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 55 1 [51, 39, 23] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩, ⟨(m.upC 56 0 [57, 60, 48] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 40] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [61, 49, 41] (by decide)), ⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [61, 41, 25] (by decide))⟩⟩, ⟨(m.upC 57 0 [49, 41, 25] (by decide)), ⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩, ⟨(m.upC 57 1 [59, 61, 25] (by decide)), ⟨(m.upC 57 1 [59, 49, 41] (by decide)), (m.upC 57 1 [59, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩, ⟨(m.upC 57 1 [61, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [62, 50, 42] (by decide)), (m.upC 58 0 [62, 50, 26] (by decide))⟩, ⟨(m.upC 58 0 [62, 42, 26] (by decide)), ⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩⟩, ⟨(m.upC 58 1 [59, 62, 26] (by decide)), ⟨(m.upC 58 1 [59, 50, 42] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [50, 42, 26] (by decide))⟩, ⟨(m.upC 59 1 [58, 57, 51] (by decide)), ⟨(m.upC 59 1 [58, 57, 27] (by decide)), (m.upC 59 1 [57, 51, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [57, 51, 27] (by decide)), ⟨(m.upC 59 1 [51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩, ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩, ⟨(m.pinC 60 1 (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 28] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [56, 52] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩, ⟨(m.upC 60 1 [56, 28] (by decide)), ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [60, 63, 57] (by decide)), ⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.upC 61 0 [60, 57, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), ⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.upC 62 0 [60, 58, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [60, 58, 46] (by decide)), ⟨(m.upC 62 0 [60, 54, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 55, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [59, 47, 31] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 0 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 1 0 1 (by decide)), (m.bitC 1 0 2 (by decide))⟩, ⟨(m.bitC 2 0 0 (by decide)), ⟨(m.bitC 2 0 1 (by decide)), (m.bitC 5 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩⟩, ⟨(m.bitC 10 0 1 (by decide)), ⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 11 0 3 (by decide)), (m.bitC 12 0 0 (by decide))⟩, ⟨(m.bitC 12 0 1 (by decide)), ⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 0 0 (by decide)), ⟨(m.bitC 13 0 1 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩, ⟨(m.bitC 14 0 1 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩, ⟨(m.bitC 20 0 3 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 21 0 2 (by decide)), (m.bitC 22 0 0 (by decide))⟩, ⟨(m.bitC 22 0 1 (by decide)), ⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩, ⟨(m.bitC 25 0 2 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩, ⟨(m.bitC 34 0 0 (by decide)), ⟨(m.bitC 34 0 1 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 37 0 1 (by decide)), (m.bitC 38 0 0 (by decide))⟩, ⟨(m.bitC 38 0 1 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 3 (by decide)), (m.bitC 41 0 0 (by decide))⟩, ⟨(m.bitC 41 0 1 (by decide)), ⟨(m.bitC 41 0 3 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 0 1 (by decide)), (m.bitC 43 0 0 (by decide))⟩, ⟨(m.bitC 43 0 1 (by decide)), ⟨(m.bitC 43 0 3 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 46 0 0 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩, ⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩, ⟨(m.bitC 49 0 1 (by decide)), ⟨(m.bitC 49 0 3 (by decide)), (m.bitC 50 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 3 (by decide))⟩, ⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 54 0 0 (by decide)), (m.bitC 54 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩, ⟨(m.bitC 58 0 0 (by decide)), ⟨(m.bitC 58 0 1 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩, ⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 2 1 0 (by decide))⟩⟩, ⟨(m.bitC 3 1 0 (by decide)), ⟨(m.bitC 3 1 2 (by decide)), (m.bitC 3 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 5 1 1 (by decide)), (m.bitC 5 1 2 (by decide))⟩, ⟨(m.bitC 6 1 0 (by decide)), ⟨(m.bitC 6 1 1 (by decide)), (m.bitC 6 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 0 (by decide)), ⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩⟩, ⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩, ⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 3 (by decide)), (m.bitC 11 1 4 (by decide))⟩, ⟨(m.bitC 13 1 0 (by decide)), ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 13 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 13 1 4 (by decide)), (m.bitC 14 1 0 (by decide))⟩, ⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 17 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩⟩, ⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩, ⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 21 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 3 (by decide)), ⟨(m.bitC 22 1 0 (by decide)), (m.bitC 22 1 1 (by decide))⟩⟩, ⟨(m.bitC 22 1 2 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩, ⟨(m.bitC 25 1 1 (by decide)), ⟨(m.bitC 25 1 2 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 1 1 (by decide)), ⟨(m.bitC 26 1 2 (by decide)), (m.bitC 30 1 0 (by decide))⟩⟩, ⟨(m.bitC 30 1 1 (by decide)), ⟨(m.bitC 30 1 2 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 3 (by decide))⟩, ⟨(m.bitC 36 1 0 (by decide)), ⟨(m.bitC 36 1 2 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 1 1 (by decide)), ⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 3 (by decide))⟩⟩, ⟨(m.bitC 41 1 0 (by decide)), ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 41 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 42 1 0 (by decide)), (m.bitC 42 1 1 (by decide))⟩, ⟨(m.bitC 45 1 0 (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 46 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩, ⟨(m.bitC 47 1 3 (by decide)), ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩, ⟨(m.bitC 48 1 3 (by decide)), ⟨(m.bitC 48 1 4 (by decide)), (m.bitC 49 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 1 1 (by decide)), ⟨(m.bitC 49 1 2 (by decide)), (m.bitC 50 1 0 (by decide))⟩⟩, ⟨(m.bitC 50 1 1 (by decide)), ⟨(m.bitC 50 1 2 (by decide)), (m.bitC 51 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 51 1 2 (by decide)), (m.bitC 53 1 0 (by decide))⟩, ⟨(m.bitC 53 1 1 (by decide)), ⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 1 4 (by decide)), (m.bitC 55 1 0 (by decide))⟩, ⟨(m.bitC 55 1 1 (by decide)), ⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩, ⟨(m.bitC 57 1 1 (by decide)), ⟨(m.bitC 57 1 2 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 1 (by decide)), ⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩⟩, ⟨(m.bitC 59 1 4 (by decide)), ⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩, ⟨(m.bitC 61 1 0 (by decide)), ⟨(m.bitC 61 1 1 (by decide)), (m.bitC 61 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 1 3 (by decide)), (m.bitC 61 1 4 (by decide))⟩, ⟨(m.bitC 62 1 0 (by decide)), ⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩, ⟨(m.pairC 4 1 8 0 (by decide)), ⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 16 1 (by decide)), ⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 0 (by decide))⟩, ⟨(m.pairC 4 1 28 1 (by decide)), ⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩, ⟨(m.pairC 4 0 35 0 (by decide)), ⟨(m.pairC 4 1 35 0 (by decide)), (m.pairC 4 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 38 0 (by decide)), (m.pairC 4 0 41 0 (by decide))⟩, ⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 1 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 47 0 (by decide)), ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩, ⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 8 0 (by decide)), ⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 16 0 (by decide)), ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩, ⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 35 0 (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩, ⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩, ⟨(m.pairC 8 1 16 0 (by decide)), ⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩, ⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 35 0 (by decide)), ⟨(m.pairC 8 1 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩, ⟨(m.pairC 8 1 44 1 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 52 0 (by decide)), ⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 52 1 (by decide)), ⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩, ⟨(m.pairC 11 0 21 0 (by decide)), ⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 44 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩, ⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 19 0 (by decide)), ⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 21 0 (by decide)), ⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 25 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩, ⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 28 1 (by decide)), ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 35 0 (by decide)), ⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 41 0 (by decide))⟩, ⟨(m.pairC 16 1 41 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩, ⟨(m.pairC 16 0 47 0 (by decide)), ⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩, ⟨(m.pairC 16 0 55 0 (by decide)), ⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩, ⟨(m.pairC 21 0 22 0 (by decide)), ⟨(m.pairC 21 0 26 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 41 0 (by decide)), ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩, ⟨(m.pairC 22 0 55 0 (by decide)), ⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 28 0 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩, ⟨(m.pairC 25 0 32 1 (by decide)), ⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 52 1 (by decide)), ⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 0 (by decide))⟩, ⟨(m.pairC 26 0 32 1 (by decide)), ⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 41 0 (by decide)), ⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 52 0 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩, ⟨(m.pairC 28 1 32 0 (by decide)), ⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 41 0 (by decide)), ⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩, ⟨(m.pairC 32 0 35 0 (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 38 0 (by decide)), ⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩, ⟨(m.pairC 35 0 38 0 (by decide)), ⟨(m.pairC 35 0 41 0 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 1 (by decide)), ⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 41 0 (by decide))⟩, ⟨(m.pairC 38 0 44 0 (by decide)), ⟨(m.pairC 38 0 44 1 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩, ⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩, ⟨(m.pairC 41 0 52 0 (by decide)), ⟨(m.pairC 41 0 52 1 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 0 (by decide)), ⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), ⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| pos 60 ||| pos 66 ||| neg 78 ||| neg 96 ||| neg 107 ||| neg 124)) (b38 : f 38 = true) (b60 : f 60 = false) (b66 : f 66 = false) (b78 : f 78 = true) (b96 : f 96 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 120, 132, 157, 193, 215, 249] := by
    by_contra hno
    have : (neg 38 ||| pos 60 ||| pos 66 ||| neg 78 ||| neg 96 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 157/2=78 by decide, show 157%2=1 by decide] at ek; simp [b78] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b78 : assign p 78 = true := by
    rw [show (78 : Nat) = CertH5.slot 13 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (13, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 13 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b38 b60 b66 b78 b96 b107 b124
